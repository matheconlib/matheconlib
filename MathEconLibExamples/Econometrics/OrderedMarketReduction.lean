/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Data.List.Perm.Basic

/-!
# Canonical collection for persistent market workers

Execution order can vary, but reduction order stays fixed. An arbitrary ordered
fold needs no associative or commutative law. `twoPass_eq_serial` allows a global
IV/weight calculation between two market passes and threads retained local state
into the second pass. Worker correctness and state freshness are explicit premises.
These are pure deterministic identities, not verification of Rust, floating-point
arithmetic, scheduling, convergence, or statistical accuracy.

A permutation of a duplicate-free canonical list is a complete duplicate-free
execution. The proofs need even less: correct repeated replies are harmless.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.OrderedMarketReduction

variable {I V A S G B : Type*} [DecidableEq I]

/-- Collect indexed replies; the fallback is used only for missing indices. -/
def gather (order : List I) (reply fallback : I → V) (i : I) : V :=
  match order with
  | [] => fallback i
  | j :: rest => if i = j then reply j else gather rest reply fallback i

/-- Correct replies recover the serial value at every executed index. -/
theorem gather_eq_of_mem (order : List I) (reply fallback expected : I → V)
    (correct : ∀ i ∈ order, reply i = expected i) (i : I) (hi : i ∈ order) :
    gather order reply fallback i = expected i := by
  induction order with
  | nil => simp at hi
  | cons j rest ih =>
    by_cases hij : i = j
    · subst i
      simpa [gather] using correct j (by simp)
    · simp only [gather, ite_eq_right hij]
      exact ih (fun k hk => correct k (by simp [hk])) (by simpa [hij] using hi)

/-- Gathering a permutation recovers the entire indexed serial family. -/
theorem gather_eq (canonical order : List I) (complete : ∀ i, i ∈ canonical)
    (perm : order.Perm canonical) (reply fallback expected : I → V)
    (correct : ∀ i ∈ order, reply i = expected i) :
    gather order reply fallback = expected := by
  funext i
  exact gather_eq_of_mem order reply fallback expected correct i
    (perm.mem_iff.mpr (complete i))

/-- Canonical reduction preserves even a noncommutative, nonassociative fold. -/
theorem ordered_fold_eq (canonical order : List I) (perm : order.Perm canonical)
    (reply fallback expected : I → V) (correct : ∀ i ∈ order, reply i = expected i)
    (step : A → V → A) (initial : A) :
    (canonical.map (gather order reply fallback)).foldl step initial =
      (canonical.map expected).foldl step initial := by
  have h : canonical.map (gather order reply fallback) = canonical.map expected := by
    apply List.map_congr_left
    intro i hi
    exact gather_eq_of_mem order reply fallback expected correct i (perm.mem_iff.mpr hi)
  rw [h]

/-- The first pass retains local states while the coordinator computes a global quantity. -/
def twoPass (canonical firstOrder secondOrder : List I)
    (firstReply firstFallback : I → V × S) (firstStep : A → V → A) (a : A)
    (global : A → G) (secondReply : G → I → S → B) (secondFallback : I → B)
    (secondStep : B → B → B) (b : B) : B :=
  let retained := gather firstOrder firstReply firstFallback
  let g := global ((canonical.map (fun i => (retained i).1)).foldl firstStep a)
  (canonical.map (gather secondOrder (fun i => secondReply g i (retained i).2)
    secondFallback)).foldl secondStep b

/-- Two passes match the serial client, conditional on correct current replies. -/
theorem twoPass_eq_serial (canonical firstOrder secondOrder : List I)
    (complete : ∀ i, i ∈ canonical)
    (firstPerm : firstOrder.Perm canonical) (secondPerm : secondOrder.Perm canonical)
    (firstReply firstFallback firstSerial : I → V × S)
    (firstCorrect : ∀ i ∈ firstOrder, firstReply i = firstSerial i)
    (firstStep : A → V → A) (a : A) (global : A → G)
    (secondReply secondSerial : G → I → S → B)
    (secondCorrect : ∀ g i s, secondReply g i s = secondSerial g i s)
    (secondFallback : I → B) (secondStep : B → B → B) (b : B) :
    twoPass canonical firstOrder secondOrder firstReply firstFallback firstStep a
      global secondReply secondFallback secondStep b =
    let g := global ((canonical.map (fun i => (firstSerial i).1)).foldl firstStep a)
    (canonical.map (fun i => secondSerial g i (firstSerial i).2)).foldl secondStep b := by
  unfold twoPass
  rw [gather_eq canonical firstOrder complete firstPerm firstReply firstFallback
    firstSerial firstCorrect]
  exact ordered_fold_eq canonical secondOrder secondPerm _ secondFallback _
    (fun i _ => secondCorrect _ i _) secondStep b

end MathEconLib.Examples.Econometrics.OrderedMarketReduction
