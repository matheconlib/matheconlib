/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Explicit dyadic grids on the unit interval -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology BigOperators

namespace MathEconLib.Statistics.EmpiricalProcess

/-- The integer index of the lower dyadic approximation. -/
def dyadicIndex (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : ℕ :=
  ⌊(2 : ℝ) ^ n * t.val⌋₊

lemma dyadicIndex_le (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    dyadicIndex n t ≤ 2 ^ n := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_right (by positivity) t.property.2

/-- The lower dyadic approximation, including the endpoint one. -/
def dyadicGrid (n : ℕ) (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(dyadicIndex n t : ℝ) / (2 : ℝ) ^ n, by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      exact_mod_cast dyadicIndex_le n t⟩

lemma dyadicGrid_finite (n : ℕ) : (Set.range (dyadicGrid n)).Finite := by
  classical
  apply Set.Finite.of_finite_image (f := fun t : Set.Icc (0 : ℝ) 1 => t.val)
    ?_ Subtype.val_injective.injOn
  apply ((Finset.range (2 ^ n + 1)).finite_toSet.image
    (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ n)).subset
  rintro y ⟨x, ⟨t, rfl⟩, rfl⟩
  exact ⟨dyadicIndex n t, Finset.mem_range.mpr (Nat.lt_succ_of_le (dyadicIndex_le n t)), rfl⟩

lemma dyadicGrid_error (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    dist (dyadicGrid n t) t ≤ (1 / 2 : ℝ) ^ n := by
  have hp : 0 < (2 : ℝ) ^ n := by positivity
  have hfloor : (dyadicIndex n t : ℝ) ≤ (2 : ℝ) ^ n * t.val :=
    Nat.floor_le (mul_nonneg hp.le t.property.1)
  have hnext : (2 : ℝ) ^ n * t.val < (dyadicIndex n t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlo : (dyadicIndex n t : ℝ) / (2 : ℝ) ^ n ≤ t.val :=
    (div_le_iff₀ hp).2 (by simpa only [mul_comm] using hfloor)
  have hmul : (dyadicIndex n t : ℝ) / (2 : ℝ) ^ n * (2 : ℝ) ^ n =
      (dyadicIndex n t : ℝ) := div_mul_cancel₀ _ hp.ne'
  have hinv : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  change |(dyadicIndex n t : ℝ) / (2 : ℝ) ^ n - t.val| ≤ (1 / 2 : ℝ) ^ n
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  nlinarith

lemma dyadicGrid_tendsto (t : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => dyadicGrid n t) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => dyadicGrid_error n t)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

lemma dyadicIndex_parent (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    dyadicIndex (n + 1) t / 2 = dyadicIndex n t := by
  simpa only [dyadicIndex, pow_succ, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm] using
    Nat.mul_cast_floor_div_cancel (R := ℝ) (n := 2) (by decide) ((2 : ℝ) ^ n * t.val)

/-- The total squared length of distinct refinement edges decays geometrically. -/
theorem dyadicGrid_energy : ∃ C : ℝ, ∀ n : ℕ,
    (∑' e : Set.range (fun t => (dyadicGrid (n + 1) t, dyadicGrid n t)),
      dist e.val.1 e.val.2 ^ 2) ≤ C * (1 / 2 : ℝ) ^ n := by
  classical
  refine ⟨12, fun n => ?_⟩
  let D := Set.range (fun t => (dyadicGrid (n + 1) t, dyadicGrid n t))
  have hfin : D.Finite :=
    ((dyadicGrid_finite (n + 1)).prod (dyadicGrid_finite n)).subset (by
      rintro _ ⟨t, rfl⟩
      exact ⟨Set.mem_range_self t, Set.mem_range_self t⟩)
  let : Fintype D := hfin.fintype
  let w (e : D) := Classical.choose e.property
  have hw (e : D) : (dyadicGrid (n + 1) (w e), dyadicGrid n (w e)) = e.val :=
    Classical.choose_spec e.property
  let code (e : D) : Fin (2 ^ (n + 1) + 1) :=
    ⟨dyadicIndex (n + 1) (w e), Nat.lt_succ_of_le (dyadicIndex_le _ _)⟩
  have hcode : Function.Injective code := by
    intro e f hef
    have hh : dyadicIndex (n + 1) (w e) = dyadicIndex (n + 1) (w f) :=
      congrArg Fin.val hef
    have hp : dyadicIndex n (w e) = dyadicIndex n (w f) := by
      rw [← dyadicIndex_parent n (w e), ← dyadicIndex_parent n (w f), hh]
    apply Subtype.ext
    rw [← hw e, ← hw f]
    apply Prod.ext
    · apply Subtype.ext
      change (dyadicIndex (n + 1) (w e) : ℝ) / (2 : ℝ) ^ (n + 1) = _
      rw [hh]
      rfl
    · apply Subtype.ext
      change (dyadicIndex n (w e) : ℝ) / (2 : ℝ) ^ n = _
      rw [hp]
      rfl
  have hc : Fintype.card D ≤ 2 ^ (n + 1) + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code hcode
  have hcr : (Fintype.card D : ℝ) ≤ 3 * (2 : ℝ) ^ n := by
    have hc' : (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (n + 1) + 1 := by exact_mod_cast hc
    have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hc'
    linarith
  have he (e : D) : dist e.val.1 e.val.2 ≤ 2 * (1 / 2 : ℝ) ^ n := by
    rw [← hw e]
    have h₁ := dyadicGrid_error (n + 1) (w e)
    have h₂ := dyadicGrid_error n (w e)
    have ht := dist_triangle (dyadicGrid (n + 1) (w e)) (w e) (dyadicGrid n (w e))
    rw [pow_succ] at h₁
    rw [dist_comm (w e) (dyadicGrid n (w e))] at ht
    have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have hsum : (∑' e : D, dist e.val.1 e.val.2 ^ 2) ≤
      (Fintype.card D : ℝ) * (2 * (1 / 2 : ℝ) ^ n) ^ 2 := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _e : D, (2 * (1 / 2 : ℝ) ^ n) ^ 2 := by
        apply Finset.sum_le_sum
        intro e _
        exact sq_le_sq₀ dist_nonneg (by positivity) |>.2 (he e)
      _ = _ := by simp
  have hinv : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hprod := mul_le_mul_of_nonneg_right hcr (sq_nonneg (2 * (1 / 2 : ℝ) ^ n))
  have hid : 3 * (2 : ℝ) ^ n * (2 * (1 / 2 : ℝ) ^ n) ^ 2 =
      12 * (1 / 2 : ℝ) ^ n := by
    calc
      _ = 12 * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by ring
      _ = _ := by rw [hinv]; ring
  exact hsum.trans (hprod.trans_eq hid)

end MathEconLib.Statistics.EmpiricalProcess
