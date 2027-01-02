/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Identifying an assignment by individual ownership checks

Three agents each receive one of three indivisible units. An auditor can verify whether
a named agent holds a named unit. The target is the entire assignment. Each answer is
truthful and costs one check. The auditor wants point identification at every feasible
report, with a bound on the worst-case number of checks.

* Four checks chosen in advance suffice. Every fixed triple leaves some feasible report
  compatible with two different assignments.
* Choosing the next check after observing the preceding answers reduces the worst-case
  cost to three. Even an arbitrary two-bit report cannot identify all six assignments.

This example uses the permutation-matrix observation behind the signed permutation
construction in [Proof Atlas #658](https://github.com/Svyable/500/pull/658). The model
here has no auxiliary moment data. No priority claim is made.
-/

@[expose] public section

open MathEconLib.Identification

namespace MathEconLib.Examples.Econometrics.AssignmentAudit

/-- Each agent receives one unit and each unit is assigned exactly once. -/
def feasible : Set (Fin 3 → Fin 3) := {σ | Function.Bijective σ}

/-- The auditor asks whether the agent in the first coordinate holds the unit in
the second coordinate. -/
def checkOwnership (q : Fin 3 × Fin 3) (σ : Fin 3 → Fin 3) : Bool :=
  decide (σ q.1 = q.2)

/-- The answers to any three checks chosen before seeing any responses. -/
def fixedTriple (a b c : Fin 3 × Fin 3) (σ : Fin 3 → Fin 3) : Bool × Bool × Bool :=
  (checkOwnership a σ, checkOwnership b σ, checkOwnership c σ)

/-- Check agents 0 and 1 against units 0 and 1. -/
def fixedFour (σ : Fin 3 → Fin 3) : Bool × Bool × Bool × Bool :=
  (checkOwnership (0, 0) σ, checkOwnership (0, 1) σ,
    checkOwnership (1, 0) σ, checkOwnership (1, 1) σ)

/-- First ask whether agent 0 holds unit 0. On a yes, checking agent 1 against unit 1
settles the remaining swap and the last bit is padding. On a no, check agent 0 against
unit 1 and agent 1 against unit 0. -/
def adaptiveThree (σ : Fin 3 → Fin 3) : Bool × Bool × Bool :=
  if checkOwnership (0, 0) σ then (true, checkOwnership (1, 1) σ, false)
  else (false, checkOwnership (0, 1) σ, checkOwnership (1, 0) σ)

-- Rotations and reflections enumerate the admissible assignments.
private def allocation (p : Fin 6) (i : Fin 3) : Fin 3 :=
  let k : Fin 3 := ⟨p.val % 3, Nat.mod_lt _ (by decide)⟩
  if p.val < 3 then k + i else k - i

private theorem allocation_mem (p : Fin 6) : allocation p ∈ feasible := by
  have hi : ∀ q : Fin 6, ∀ i j : Fin 3, allocation q i = allocation q j → i = j := by
    decide +kernel
  have hs : ∀ q : Fin 6, ∀ j : Fin 3, ∃ i, allocation q i = j := by decide +kernel
  exact ⟨fun {_ _} h => hi p _ _ h, hs p⟩

private theorem allocation_injective : Function.Injective allocation := by
  have h : ∀ p q : Fin 6, allocation p 0 = allocation q 0 →
      allocation p 1 = allocation q 1 → p = q := by decide +kernel
  exact fun {_ _} e => h _ _ (congrFun e 0) (congrFun e 1)

private theorem exists_allocation {σ : Fin 3 → Fin 3} (hσ : σ ∈ feasible) :
    ∃ p, allocation p = σ := by
  have all : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ p, allocation p 0 = a ∧ allocation p 1 = b ∧ allocation p 2 = c := by
    decide +kernel
  have hi : Function.Injective σ := hσ.1
  obtain ⟨p, h0, h1, h2⟩ := all (σ 0) (σ 1) (σ 2)
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  refine ⟨p, ?_⟩
  funext i
  have cases3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> assumption

private theorem identifies {Obs : Type} (O : (Fin 3 → Fin 3) → Obs)
    (sep : ∀ p q, O (allocation p) = O (allocation q) → p = q)
    {σ : Fin 3 → Fin 3} (hσ : σ ∈ feasible) :
    IsPointIdentified feasible O id (O σ) := by
  refine isPointIdentified_iff.mpr ⟨σ, hσ, rfl, ?_⟩
  intro τ hτ he
  obtain ⟨p, rfl⟩ := exists_allocation hσ
  obtain ⟨q, rfl⟩ := exists_allocation hτ
  exact congrArg allocation (sep q p he)

private theorem ambiguous {Obs : Type} (O : (Fin 3 → Fin 3) → Obs)
    (h : ¬ Function.Injective (O ∘ allocation)) :
    ∃ σ ∈ feasible, ¬ IsPointIdentified feasible O id (O σ) := by
  by_contra hfail
  apply h
  intro p q he
  by_contra hne
  exact hfail ⟨_, allocation_mem q, not_isPointIdentified_of_ne
    (allocation_mem p) he (allocation_mem q) rfl (allocation_injective.ne hne)⟩

/-- A fixed two-by-two panel identifies the full assignment at every feasible report. -/
theorem isPointIdentified_fixedFour {σ : Fin 3 → Fin 3} (hσ : σ ∈ feasible) :
    IsPointIdentified feasible fixedFour id (fixedFour σ) :=
  identifies fixedFour (by decide +kernel) hσ

/-- No fixed triple works at every feasible report, even allowing repeated checks. -/
theorem exists_not_isPointIdentified_fixedTriple (a b c : Fin 3 × Fin 3) :
    ∃ σ ∈ feasible, ¬ IsPointIdentified feasible (fixedTriple a b c) id
      (fixedTriple a b c σ) := by
  apply ambiguous
  have collision : ∀ x y z : Fin 3 × Fin 3, ∃ p q : Fin 6, p ≠ q ∧
      fixedTriple x y z (allocation p) = fixedTriple x y z (allocation q) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ ⟨m, n⟩
    revert i j k l m n
    decide +kernel
  obtain ⟨p, q, hpq, e⟩ := collision a b c
  exact fun hinj => hpq (hinj e)

/-- A contingent plan using at most three checks identifies every feasible assignment. -/
theorem isPointIdentified_adaptiveThree {σ : Fin 3 → Fin 3} (hσ : σ ∈ feasible) :
    IsPointIdentified feasible adaptiveThree id (adaptiveThree σ) :=
  identifies adaptiveThree (by decide +kernel) hσ

/-- Every two-bit observation fails somewhere. This includes the transcript of any
deterministic two-check plan, since the first answer determines the second question. -/
theorem exists_not_isPointIdentified_twoBits (O : (Fin 3 → Fin 3) → Bool × Bool) :
    ∃ σ ∈ feasible, ¬ IsPointIdentified feasible O id (O σ) := by
  apply ambiguous
  intro hinj
  have bad := Fintype.card_le_of_injective _ hinj
  exact (by decide : ¬ Fintype.card (Fin 6) ≤ Fintype.card (Bool × Bool)) bad

end MathEconLib.Examples.Econometrics.AssignmentAudit
