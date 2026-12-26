/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.FairnessFrontier
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Choosing a common curtailment ceiling

A regulator minimizes least dispatch cost plus a weighted social penalty for permitting
unequal cuts. The penalty is a supplied preference over ceilings. For the dispatch
interpretation take nonnegative available outputs a, required aggregate fraction r in
[0,1], and D equal to r times total output. The feasible ceilings are [r,1].
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FairnessPolicy

open MathEconLibExamples.FairnessFrontier Set Filter Topology

private theorem signs {f : ℝ → ℝ} {r t l u : ℝ} (ht : t ∈ Icc r 1)
    (hc : ConvexOn ℝ (Icc r 1) f) (hl : HasDerivWithinAt f l (Iio t) t)
    (hu : HasDerivWithinAt f u (Ioi t) t) :
    IsMinOn f (Icc r 1) t ↔ (r < t → l ≤ 0) ∧ (t < 1 → 0 ≤ u) := by
  constructor
  · intro h
    constructor
    · intro hr
      apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hl)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)]
        with x hx hxr
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (h (show x ∈ Icc r 1 from ⟨le_of_lt hxr, le_trans (le_of_lt hx) ht.2⟩)))
        (sub_nonpos.mpr (le_of_lt hx))
    · intro h1
      apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hu)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1)]
        with x hx hx1
      rw [slope_def_field]
      exact div_nonneg
        (sub_nonneg.mpr (h (show x ∈ Icc r 1 from ⟨ht.1.trans (le_of_lt hx), le_of_lt hx1⟩)))
        (sub_nonneg.mpr (le_of_lt hx))
  · rintro ⟨left, right⟩ x hx
    change f t ≤ f x
    rcases lt_trichotomy x t with h | h | h
    · have hs := (hc.slope_le_of_hasDerivWithinAt_Iio hx ht h hl).trans
        (left (hx.1.trans_lt h))
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hs
      exact sub_nonpos.mp hs
    · exact le_of_eq (congrArg f h.symm)
    · have hs := (right (h.trans_le hx.2)).trans
        (hc.le_slope_of_hasDerivWithinAt_Ioi ht hx h hu)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hs
      exact sub_nonneg.mp hs

variable {I : Type*} [Fintype I] [Nonempty I] (a c : I → ℝ) (D : ℝ)

/-- Monetary dispatch loss plus the regulator's weighted penalty. -/
def objective (φ : ℝ → ℝ) (w t : ℝ) : ℝ := cost a c D t + w * φ t

variable {φ : ℝ → ℝ} {r t w m : ℝ}

/-- Continuous preferences admit a minimizing ceiling, even when the interval collapses. -/
theorem exists_policy (hr : r ≤ 1) (hφ : ContinuousOn φ (Icc r 1)) (w : ℝ) :
    ∃ t ∈ Icc r 1, IsMinOn (objective a c D φ w) (Icc r 1) t :=
  isCompact_Icc.exists_isMinOn ⟨r, le_rfl, hr⟩
    ((continuous_cost a c D).continuousOn.add (continuousOn_const.mul hφ))

/-- Two active price witnesses certify a global optimum. The tightening test uses
the higher savings rate and the relaxation test the lower. At a boundary only
the inward test is needed. When r = 1 both implications are vacuous. -/
theorem optimal_iff (ht : t ∈ Icc r 1) (hw : 0 ≤ w) (hφ : ConvexOn ℝ (Icc r 1) φ)
    (hm : HasDerivAt φ m t) :
    IsMinOn (objective a c D φ w) (Icc r 1) t ↔
      ∃ i j, cost a c D t = line a c D i t ∧ cost a c D t = line a c D j t ∧
        (r < t → w * m ≤ saving a c j) ∧ (t < 1 → saving a c i ≤ w * m) := by
  obtain ⟨i, j, hi, hj, he, hu, hl⟩ := marginal a c D t
  have hc : ConvexOn ℝ (Icc r 1) (objective a c D φ w) :=
    ((convex_cost a c D).subset (subset_univ _) (convex_Icc _ _)).add (hφ.smul hw)
  have hd := hm.const_mul w
  rw [signs ht hc (hl.Iio_of_Iic.add hd.hasDerivWithinAt)
    (hu.Ioi_of_Ici.add hd.hasDerivWithinAt)]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨i, j, hi, hj, fun h ↦ by linarith [h₁ h], fun h ↦ by linarith [h₂ h]⟩
  · rintro ⟨k, b, hk, hb, h₁, h₂⟩
    constructor
    · intro h
      linarith only [h₁ h, (he b hb).2]
    · intro h
      linarith only [h₂ h, (he k hk).1]

variable {a c D} {v x y : ℝ}

/-- A larger weight weakly lowers the chosen penalty for any pair of optimizers.
Neither convexity nor differentiability is needed here. -/
theorem penalty_le (hw : w < v) (hx : x ∈ Icc r 1) (hy : y ∈ Icc r 1)
    (h : IsMinOn (objective a c D φ w) (Icc r 1) x)
    (g : IsMinOn (objective a c D φ v) (Icc r 1) y) : φ y ≤ φ x := by
  have h₁ : objective a c D φ w x ≤ objective a c D φ w y := h hy
  have h₂ : objective a c D φ v y ≤ objective a c D φ v x := g hx
  unfold objective at h₁ h₂
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hw)
  linarith only [h₁, h₂]

/-- Strictly increasing penalties translate that comparison to the ceilings themselves. -/
theorem ceiling_le (hp : StrictMonoOn φ (Icc r 1)) (hw : w < v)
    (hx : x ∈ Icc r 1) (hy : y ∈ Icc r 1)
    (h : IsMinOn (objective a c D φ w) (Icc r 1) x)
    (g : IsMinOn (objective a c D φ v) (Icc r 1) y) : y ≤ x :=
  (hp.le_iff_le hy hx).mp (penalty_le hw hx hy h g)

/-- The extra dispatch cost lies between the two valuations of the penalty reduction. -/
theorem cost_bracket (hx : x ∈ Icc r 1) (hy : y ∈ Icc r 1)
    (h : IsMinOn (objective a c D φ w) (Icc r 1) x)
    (g : IsMinOn (objective a c D φ v) (Icc r 1) y) :
    cost a c D y - cost a c D x ∈ Icc (w * (φ x - φ y)) (v * (φ x - φ y)) := by
  have h₁ : objective a c D φ w x ≤ objective a c D φ w y := h hy
  have h₂ : objective a c D φ v y ≤ objective a c D φ v x := g hx
  unfold objective at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

/-- With two 50 MWh plants at losses 10 and 50 and a 25 MWh target, a linear
penalty supports the 50 percent corner up to and including weight 2000. -/
theorem half_iff (hw : 0 ≤ w) :
    IsMinOn (objective (fun _ : Bool ↦ 50) (fun i ↦ if i then 10 else 50) 25 id w)
      (Icc (1 / 4) 1) (1 / 2) ↔ w ≤ 2000 := by
  let a := fun _ : Bool ↦ (50 : ℝ)
  let c := fun i : Bool ↦ if i then (10 : ℝ) else 50
  have ht : (1 / 2 : ℝ) ∈ Icc (1 / 4) 1 := by norm_num
  have hs (i : Bool) : saving a c i = if i then 0 else 2000 := by
    cases i <;> norm_num [saving, a, c,
      show (Finset.univ : Finset Bool) = {true, false} by decide]
  have he (i : Bool) : line a c 25 i (1 / 2) = 250 := by
    rw [line, hs]
    cases i <;> norm_num [c]
  have ha (i : Bool) : cost a c 25 (1 / 2) = line a c 25 i (1 / 2) := by
    obtain ⟨j, hj⟩ := active a c 25 (1 / 2)
    rw [hj, he, he]
  change IsMinOn (objective a c 25 id w) _ _ ↔ _
  rw [optimal_iff a c 25 ht hw (convexOn_id (convex_Icc _ _)) (hasDerivAt_id _)]
  constructor
  · rintro ⟨_, j, _, _, h, _⟩
    have hj := h (by norm_num)
    rw [hs, mul_one] at hj
    cases j <;> norm_num at hj <;> linarith
  · intro h
    exact ⟨true, false, ha _, ha _, fun _ ↦ by simpa [hs] using h,
      fun _ ↦ by simpa [hs] using hw⟩

end MathEconLibExamples.FairnessPolicy
