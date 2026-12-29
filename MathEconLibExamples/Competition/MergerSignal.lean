/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.AdaptiveMerger
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint signal design under a capital constraint

A reliable public message is sent after observing the joint state. One
encoder serves all transactions. Fees, if any, depend on the encoder.
The rotating rescue example has no fees and uses unit mass per state,
so its welfare numbers are sums. Divide by the state count for averages.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest.Signal

open Adaptive Shared

variable {S J M : Type} [DecidableEq M] (C : J → Cell S)

/-- Zero out both mass and harm off-message. Zero mass alone would leave
a spurious ex post protection constraint. -/
def cell (e : S → M) (m : M) (j : J) : Cell S where
  joint := (C j).joint
  damage s := if e s = m then (C j).damage s else 0
  mass s := if e s = m then (C j).mass s else 0
  nonneg s := by
    split
    · exact (C j).nonneg s
    · exact le_rfl

variable (F : Finance)

theorem allowed_iff (e : S → M) (m : M) (j : J) (d t : ℝ) :
    Allowed (cell C e m j) F d t ↔ 0 ≤ d ∧ -F.budget ≤ t ∧
      ∀ s, e s = m → d + t ≤ (C j).joint s → (C j).damage s ≤ d := by
  constructor
  · rintro ⟨hd, ht, h⟩
    exact ⟨hd, ht, fun s hs hp ↦ by simpa [cell, hs] using h s hp⟩
  · rintro ⟨hd, ht, h⟩
    refine ⟨hd, ht, fun s hp ↦ ?_⟩
    by_cases hs : e s = m
    · simpa [cell, hs] using h s hs hp
    · simpa [cell, hs] using hd

variable [Fintype S] [Fintype M]

/-- Encoding does not change welfare when posted terms ignore the signal. -/
theorem score_sum (e : S → M) (j : J) (c t : ℝ) :
    (∑ m, score (cell C e m j) F c t) = score (C j) F c t := by
  unfold score
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (e s)]
  · simp [cell]
  · intro m _ h
    simp [cell, Ne.symm h]
  · simp

variable [Nonempty M] [Fintype J] (fee : (S → M) → ℝ)

/-- Optimize over all deterministic encoders and all continuous posted terms. -/
theorem optimal_signal {B w : ℝ} (h : reaches F (cell C) fee true B w) :
    ∃ q, cost (cell C) fee true q ≤ B ∧
      optimum F (cell C) fee true B (netGain F (cell C) fee q) :=
  maximize _ _ _ h

theorem least_capital {B w : ℝ} (h : reaches F (cell C) fee true B w) :
    ∃ q, w ≤ netGain F (cell C) fee q ∧
      minimum F (cell C) fee true w (cost (cell C) fee true q) :=
  minimize _ _ _ h

section Rotation

variable {n k : ℕ}

/-- The underlying state identifies which rescue generates one unit of
net surplus. Every other rescue breaks even. Each draws one public unit. -/
def economy (j : Fin n) : Cell (Fin n) where
  joint _ := -1
  damage s := if s = j then -3 else -2
  mass _ := 1
  nonneg _ := zero_le_one

abbrev Table (n k : ℕ) := Plan (Fin n → Fin k) (Fin k) (Fin n) (Fin n)

private theorem terms (e : Fin n → Fin k) (m : Fin k) (j : Fin n) :
    draw (cell economy e m j) (-1) = 1 ∧
    levy (cell economy e m j) unitFund (-1) = -1 := by
  have hp : protection (cell economy e m j) (-1) = 0 := by
    refine le_antisymm ((protection_iff _ _ _).mpr ⟨le_rfl, ?_⟩)
      (((protection_iff _ _ _).mp le_rfl).1)
    intro s _
    by_cases h : e s = m <;> by_cases g : s = j <;> norm_num [cell, economy, h, g]
  rw [draw_eq, levy, ceiling, hp]
  norm_num [unitFund, min_def]

private theorem payoff (e : Fin n → Fin k) (m : Fin k) (j : Fin n)
    (i : Option (Fin n)) :
    gain (cell economy e m j) unitFund i =
      if e j = m then cash (cell economy e m j) i else 0 := by
  cases i with
  | none => simp [gain, cash]
  | some i =>
    change candidate (cell economy e m j) unitFund (-1) =
      if e j = m then draw (cell economy e m j) (-1) else 0
    rw [candidate, (terms e m j).2, (terms e m j).1, score, Finset.sum_eq_single j]
    · by_cases h : e j = m <;> norm_num [cell, economy, fiscal, unitFund, h]
    · intro s _ hs
      by_cases h : e s = m <;> norm_num [cell, economy, fiscal, unitFund, h, hs]
    · simp

def served (q : Table n k) :=
  Finset.univ.filter fun j ↦ (q.2 (q.1 j) j).isSome

theorem welfare_count (q : Table n k) :
    netGain unitFund (cell economy) (fun _ ↦ 0) q = (served q).card := by
  unfold netGain served
  rw [sub_zero, Finset.sum_comm, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [payoff]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  cases q.2 (q.1 j) j with
  | none => simp [cash]
  | some i => exact (terms q.1 (q.1 j) j).1

def funded (q : Table n k) (m : Fin k) :=
  Finset.univ.filter fun j ↦ (q.2 m j).isSome

variable [NeZero k]

theorem budget_iff (q : Table n k) (b : ℕ) :
    cost (cell economy) (fun _ ↦ 0) true q ≤ b ↔ ∀ m, (funded q m).card ≤ b := by
  rw [cost, zero_add]
  change pooledNeed (draws (cell economy) q) ≤ _ ↔ _
  rw [pooled_iff]
  refine forall_congr' fun m ↦ ?_
  have he : (∑ j, draws (cell economy) q m j) = ((funded q m).card : ℝ) := by
    unfold funded
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold draws
    cases q.2 m j with
    | none => simp [cash]
    | some i => exact (terms q.1 m j).1
  rw [he]
  exact Nat.cast_le

end Rotation

end MathEconLibExamples.SupplierOwnership.SecondBest.Signal
