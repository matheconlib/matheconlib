/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted finite interval relaxation

A fixed candidate effect leaves residual observations d_i. A common nuisance
intercept c is admissible when |d_i - c| ≤ r_i + λ s_i, for base error radii
r_i, positive relaxation scales s_i and a nonnegative relaxation λ.

The exact smallest relaxation is the maximum of zero and the finitely many
normalized pair discrepancies (|d_i-d_j|-r_i-r_j)/(s_i+s_j).
These are signed two-row dual certificates: the difference of two rows
eliminates the common intercept. An extremizing pair rules out every smaller
nonnegative radius. At the optimum a common intercept exists, and for a
nonempty family a largest lower endpoint is an explicit witness.

The interval-intersection argument is classical. This weighted optimization
extends the uniform-radius argument in Svyable/WaveLib Calibration.lean at
8d07faf12bd3df26b2c20293d97cbebd2f178d92 and is conceptually related to the
uniform and heterogeneous feasibility bands in Victor H. Aguiar's MEL #1327
SensitivityBand.lean at 09b747ac55575c3f34bb4e3f15762df741ef209b. It uses native
finite extrema, not either pending library branch. General linear nuisance
elimination (Tetsuya Kaji's MEL #1747) and sampled-data inference (#1718) are
different results and are not claimed here.
-/

@[expose] public noncomputable section

namespace MathEconLib.ForMathlib.WeightedIntervalRelaxation

variable {I : Type*}

/-- A largest lower endpoint witnesses a feasible common intercept. -/
private theorem lower_endpoint_witness [Finite I] [Nonempty I] (d R : I → ℝ)
    (h : ∀ i j, |d i - d j| ≤ R i + R j) :
    ∃ k : I, (∀ i, d i - R i ≤ d k - R k) ∧
      ∀ i, |d i - (d k - R k)| ≤ R i := by
  let := Fintype.ofFinite I
  obtain ⟨k, _, hk⟩ := (Finset.univ : Finset I).exists_max_image
    (fun i => d i - R i) Finset.univ_nonempty
  refine ⟨k, fun i => hk i (Finset.mem_univ i), ?_⟩
  intro i
  have hi := hk i (Finset.mem_univ i)
  have hp := abs_le.mp (h i k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite interval feasibility is exactly pairwise compatibility.
Self-pairs enforce nonnegative effective radii, and empty data need no check. -/
private theorem exists_intercept_iff_pairs [Finite I] (d R : I → ℝ) :
    (∃ c : ℝ, ∀ i, |d i - c| ≤ R i) ↔
      ∀ i j, |d i - d j| ≤ R i + R j := by
  constructor
  · rintro ⟨c, hc⟩ i j
    have hi := abs_le.mp (hc i)
    have hj := abs_le.mp (hc j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    by_cases hn : Nonempty I
    · let _ : Nonempty I := hn
      obtain ⟨k, _, hk⟩ := lower_endpoint_witness d R h
      exact ⟨d k - R k, hk⟩
    · exact ⟨0, fun i => (hn ⟨i⟩).elim⟩

/-- The normalized signed two-row discrepancy, before the nonnegative truncation. -/
def pairGap (d r s : I → ℝ) (i j : I) : ℝ :=
  (|d i - d j| - r i - r j) / (s i + s j)

/-- Option indexes include the zero score even if there are no observations. -/
def radiusScore (d r s : I → ℝ) : Option (I × I) → ℝ
  | none => 0
  | some (i, j) => pairGap d r s i j

/-- Exact candidate-specific least nonnegative radius, including the empty case. -/
def requiredRadius [Fintype I] (d r s : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (radiusScore d r s)

/-- Its finite half-space description is zero and every pair discrepancy. -/
theorem requiredRadius_le_iff [Fintype I] (d r s : I → ℝ) (ρ : ℝ) :
    requiredRadius d r s ≤ ρ ↔ 0 ≤ ρ ∧ ∀ i j, pairGap d r s i j ≤ ρ := by
  rw [requiredRadius, Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact h none (Finset.mem_univ _)
    · intro i j
      exact h (some (i, j)) (Finset.mem_univ _)
  · rintro ⟨h0, h⟩ p _
    cases p with
    | none => exact h0
    | some p => exact h p.1 p.2

theorem requiredRadius_nonneg [Fintype I] (d r s : I → ℝ) :
    0 ≤ requiredRadius d r s :=
  ((requiredRadius_le_iff d r s _).mp le_rfl).1

theorem pairGap_le_requiredRadius [Fintype I] (d r s : I → ℝ) (i j : I) :
    pairGap d r s i j ≤ requiredRadius d r s :=
  ((requiredRadius_le_iff d r s _).mp le_rfl).2 i j

/-- Positive relaxation scales convert the dual ratio into the pair constraint. -/
theorem pairGap_le_iff (d r s : I → ℝ) (hs : ∀ i, 0 < s i)
    (ρ : ℝ) (i j : I) :
    pairGap d r s i j ≤ ρ ↔
      |d i - d j| ≤ (r i + ρ * s i) + (r j + ρ * s j) := by
  unfold pairGap
  rw [div_le_iff₀ (add_pos (hs i) (hs j)), mul_add]
  constructor <;> intro h <;> linarith

/-- A nonnegative relaxation with a common nuisance intercept. -/
def Feasible (d r s : I → ℝ) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∃ c : ℝ, ∀ i, |d i - c| ≤ r i + ρ * s i

/-- Exact pairwise certificate in the weighted relaxation model. -/
theorem feasible_iff_pairs [Finite I] (d r s : I → ℝ) (ρ : ℝ) :
    Feasible d r s ρ ↔ 0 ≤ ρ ∧
      ∀ i j, |d i - d j| ≤ (r i + ρ * s i) + (r j + ρ * s j) := by
  unfold Feasible
  rw [exists_intercept_iff_pairs]

/-- An exact feasibility test and not merely a necessary dual bound. -/
theorem feasible_iff_requiredRadius_le [Fintype I] (d r s : I → ℝ)
    (hs : ∀ i, 0 < s i) (ρ : ℝ) :
    Feasible d r s ρ ↔ requiredRadius d r s ≤ ρ := by
  rw [feasible_iff_pairs, requiredRadius_le_iff]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun i j => (pairGap_le_iff d r s hs ρ i j).mpr (h i j)⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun i j => (pairGap_le_iff d r s hs ρ i j).mp (h i j)⟩

/-- The minimum is attained, even when the candidate effect is not identified. -/
theorem requiredRadius_isLeast [Fintype I] (d r s : I → ℝ) (hs : ∀ i, 0 < s i) :
    IsLeast {ρ : ℝ | Feasible d r s ρ} (requiredRadius d r s) := by
  refine ⟨(feasible_iff_requiredRadius_le d r s hs _).mpr le_rfl, ?_⟩
  intro ρ hρ
  exact (feasible_iff_requiredRadius_le d r s hs ρ).mp hρ

/-- With nonempty observations, the optimum has an explicit intercept given by
one of the finitely many lower endpoints (and no division by a first stage). -/
theorem requiredRadius_attaining_lower_endpoint [Fintype I] [Nonempty I]
    (d r s : I → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ k : I, ∀ i, |d i - (d k - (r k + requiredRadius d r s * s k))| ≤
      r i + requiredRadius d r s * s i := by
  let R : I → ℝ := fun i => r i + requiredRadius d r s * s i
  have hfit := (feasible_iff_requiredRadius_le d r s hs _).mpr le_rfl
  obtain ⟨_, c, hc⟩ := hfit
  have hp := (exists_intercept_iff_pairs d R).mp ⟨c, hc⟩
  obtain ⟨k, _, hk⟩ := lower_endpoint_witness d R hp
  exact ⟨k, hk⟩

/-- Every strictly positive optimum is attained by a genuine distinct pair
when base radii are nonnegative. -/
theorem positive_requiredRadius_pair [Fintype I] (d r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 < s i) (h : 0 < requiredRadius d r s) :
    ∃ i j : I, i ≠ j ∧ pairGap d r s i j = requiredRadius d r s := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (radiusScore d r s)
  change requiredRadius d r s = radiusScore d r s p at hp
  cases p with
  | none =>
    change requiredRadius d r s = 0 at hp
    exact (h.ne' hp).elim
  | some p =>
    have heq : requiredRadius d r s = pairGap d r s p.1 p.2 := hp
    refine ⟨p.1, p.2, ?_, heq.symm⟩
    intro hij
    have hpair : pairGap d r s p.1 p.2 ≤ 0 := by
      apply (pairGap_le_iff d r s hs 0 p.1 p.2).mpr
      rw [← hij]
      simpa using add_nonneg (hr p.1) (hr p.1)
    linarith

/-- A pair at the optimal discrepancy separates every smaller nonnegative
candidate radius, providing an explicit two-row infeasibility certificate. -/
theorem smaller_radius_pair_obstruction [Fintype I] (d r s : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 < s i)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hsmall : ρ < requiredRadius d r s) :
    ∃ i j : I, i ≠ j ∧
      (r i + ρ * s i) + (r j + ρ * s j) < |d i - d j| := by
  obtain ⟨i, j, hij, hp⟩ := positive_requiredRadius_pair d r s hr hs
    (hρ.trans_lt hsmall)
  refine ⟨i, j, hij, lt_of_not_ge ?_⟩
  intro hbad
  have hle := (pairGap_le_iff d r s hs ρ i j).mpr hbad
  rw [hp] at hle
  exact (not_le_of_gt hsmall) hle

/-- Empty and singleton systems never need relaxation with nonnegative base error. -/
theorem requiredRadius_eq_zero_of_subsingleton [Fintype I] [Subsingleton I]
    (d r s : I → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 < s i) :
    requiredRadius d r s = 0 := by
  apply le_antisymm ?_ (requiredRadius_nonneg d r s)
  apply (requiredRadius_le_iff d r s 0).mpr
  refine ⟨le_rfl, ?_⟩
  intro i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  apply (pairGap_le_iff d r s hs 0 i i).mpr
  simpa using add_nonneg (hr i) (hr i)

/-- Positive scales are load-bearing: inconsistent pairs with both scales zero
remain inconsistent at every finite relaxation. -/
theorem no_relaxation_of_zero_pair [Finite I] (d r s : I → ℝ) (i j : I)
    (hi : s i = 0) (hj : s j = 0) (h : r i + r j < |d i - d j|) :
    ∀ ρ : ℝ, ¬Feasible d r s ρ := by
  intro ρ hfit
  obtain ⟨_, c, hc⟩ := hfit
  have hp := (exists_intercept_iff_pairs d (fun k => r k + ρ * s k)).mp ⟨c, hc⟩ i j
  exact (not_le_of_gt h) (by simpa only [hi, hj, mul_zero, add_zero] using hp)

end MathEconLib.ForMathlib.WeightedIntervalRelaxation
