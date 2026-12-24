/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# First-order conditions for concave and quasiconcave functions

Let `f` be a real function on a convex set `s` of a real vector space, and let `f'` be a linear
functional giving its within-domain line derivatives (`HasLineDerivWithinAt`) at `x ∈ s` in the
directions `w - x` for `w ∈ s`.

If `f` is concave, then `f y - f x ≤ f' (y - x)` for `y ∈ s`, so `f' (y - x) ≤ 0` implies
`f y ≤ f x`. If `f` is only quasiconcave, that implication can fail: `f t = t ^ 3` at `x = 0`.
It holds again when `f` is lower semicontinuous along segments from `y` and some `z ∈ s`
satisfies `f' (z - x) < 0`. If `s` is a neighborhood of `x`, such a `z` exists exactly when
`f' ≠ 0`.

Neither implication needs a topology on the vector space: only one-variable restrictions of `f` to
segments are differentiated.

## Main statements

* `ConcaveOn.sub_le_of_hasLineDerivWithinAt`: the tangent inequality for concave functions.
* `QuasiconcaveOn.nonneg_of_hasLineDerivWithinAt`: if `f x ≤ f y` then `0 ≤ f' (y - x)`.
* `QuasiconcaveOn.le_of_hasLineDerivWithinAt_nonpos`: if `f' (y - x) ≤ 0` then `f y ≤ f x`, given a
  point `z ∈ s` with `f' (z - x) < 0`.
* `QuasiconcaveOn.le_of_hasFDerivWithinAt_nonpos`: the same for Fréchet derivatives and functions
  continuous on `s`.
* `QuasilinearOn.quasiconcaveOn_const_mul`: every real multiple of a quasilinear function is
  quasiconcave; `AffineMap.quasilinearOn` supplies the affine case.
* `exists_mem_apply_sub_neg_of_mem_nhds`: a nonzero continuous linear functional is negative at
  `z - x` for some `z` in any neighborhood of `x`.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 11.
-/

@[expose] public section

open Set Filter Topology

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f : E → ℝ} {x y z : E}

/-- If `f` grows at least at rate `c` along the segment from `x` to `y`, then its derivative at `x`
in the direction `y - x` is at least `c`. -/
theorem Convex.le_of_hasLineDerivWithinAt (hs : Convex ℝ s) (hx : x ∈ s) (hy : y ∈ s) {c m : ℝ}
    (hf : HasLineDerivWithinAt ℝ f m s x (y - x))
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, f x + t * c ≤ f (x + t • (y - x))) : c ≤ m := by
  have hsub : Ioo (0 : ℝ) 1 ⊆ (fun t : ℝ ↦ x + t • (y - x)) ⁻¹' s := fun t ht ↦
    hs.add_smul_sub_mem hx hy (Ioo_subset_Icc_self ht)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    (HasDerivWithinAt.mono hf hsub)
  rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hslope
  refine ge_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
  have := hc t ht
  simp only [zero_smul, add_zero]
  linarith

/-- A concave function lies below its tangent: `f y - f x ≤ f' (y - x)`. -/
theorem ConcaveOn.sub_le_of_hasLineDerivWithinAt (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {m : ℝ} (hd : HasLineDerivWithinAt ℝ f m s x (y - x)) : f y - f x ≤ m := by
  refine hf.1.le_of_hasLineDerivWithinAt hx hy hd fun t ht ↦ ?_
  have h := hf.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
  rw [hpt, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- If `f` is quasiconcave and `f x ≤ f y`, then the derivative of `f` at `x` in the direction
`y - x` is nonnegative. -/
theorem QuasiconcaveOn.nonneg_of_hasLineDerivWithinAt (hf : QuasiconcaveOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) {m : ℝ} (hd : HasLineDerivWithinAt ℝ f m s x (y - x)) (hxy : f x ≤ f y) :
    0 ≤ m := by
  refine hf.convex.le_of_hasLineDerivWithinAt hx hy hd fun t ht ↦ ?_
  have h := (hf (f x)).add_smul_sub_mem ⟨hx, le_rfl⟩ ⟨hy, hxy⟩ (Ioo_subset_Icc_self ht)
  simpa using h.2

/-- First-order sufficiency for a quasiconcave function. If the derivative `f'` at `x` satisfies
`f' (y - x) ≤ 0`, then `f y ≤ f x`, provided that `f' (z - x) < 0` for some `z ∈ s` and that `f` is
lower semicontinuous at `y` along the segment from `y` to `z`.

The point `z` rules out `f t = t ^ 3` at `x = 0`. -/
theorem QuasiconcaveOn.le_of_hasLineDerivWithinAt_nonpos (hf : QuasiconcaveOn ℝ s f) (hx : x ∈ s)
    (hy : y ∈ s) (hz : z ∈ s) {f' : E →ₗ[ℝ] ℝ}
    (hd : ∀ w ∈ s, HasLineDerivWithinAt ℝ f (f' (w - x)) s x (w - x))
    (hlsc : LowerSemicontinuousWithinAt (fun t : ℝ ↦ f (y + t • (z - y))) (Ioi 0) 0)
    (hfz : f' (z - x) < 0) (hfy : f' (y - x) ≤ 0) : f y ≤ f x := by
  by_contra! hlt
  -- Move slightly from `y` towards `z`: the value stays above `f x`, but `f'` becomes negative.
  obtain ⟨t, ht, ht01⟩ := ((hlsc (f x) (by simpa using hlt)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hw : y + t • (z - y) ∈ s :=
    hf.convex.add_smul_sub_mem hy hz (Ioo_subset_Icc_self ht01)
  have hnonneg := hf.nonneg_of_hasLineDerivWithinAt hx hw (hd _ hw) ht.le
  have hpt : y + t • (z - y) - x = (1 - t) • (y - x) + t • (z - x) := by module
  rw [hpt, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hnonneg
  nlinarith [mul_neg_of_pos_of_neg ht01.1 hfz,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht01.2.le) hfy]

/-- Every real multiple of a quasilinear function is quasiconcave, whatever its sign. -/
theorem QuasilinearOn.quasiconcaveOn_const_mul (hf : QuasilinearOn ℝ s f) (c : ℝ) :
    QuasiconcaveOn ℝ s fun y ↦ c * f y := by
  rcases le_total 0 c with hc | hc
  · exact hf.2.monotone_comp (g := fun r ↦ c * r) fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
  · exact hf.1.antitone_comp (g := fun r ↦ c * r) fun _ _ h ↦ mul_le_mul_of_nonpos_left h hc

/-- A real affine function is quasilinear on every convex set. -/
theorem AffineMap.quasilinearOn (φ : E →ᵃ[ℝ] ℝ) (hs : Convex ℝ s) : QuasilinearOn ℝ s φ :=
  ⟨fun r ↦ hs.inter ((convex_Iic r).affine_preimage φ),
    fun r ↦ hs.inter ((convex_Ici r).affine_preimage φ)⟩

end Module

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {x y z : E}
  {f' : StrongDual ℝ E}

/-- First-order sufficiency for a quasiconcave function continuous on `s` and Fréchet
differentiable at `x` within `s`. -/
theorem QuasiconcaveOn.le_of_hasFDerivWithinAt_nonpos (hf : QuasiconcaveOn ℝ s f)
    (hcont : ContinuousOn f s) (hd : HasFDerivWithinAt f f' s x) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) (hfz : f' (z - x) < 0) (hfy : f' (y - x) ≤ 0) : f y ≤ f x := by
  refine hf.le_of_hasLineDerivWithinAt_nonpos (f' := (f' : E →ₗ[ℝ] ℝ)) hx hy hz
    (fun w _ ↦ hd.hasLineDerivWithinAt (w - x)) ?_ hfz hfy
  have hline : ContinuousWithinAt (fun t : ℝ ↦ f (y + t • (z - y))) (Icc 0 1) 0 := by
    refine ContinuousWithinAt.comp (t := s) (by simpa using hcont y hy) (by fun_prop) fun t ht ↦ ?_
    exact hf.convex.add_smul_sub_mem hy hz ht
  intro c hc
  have hIoo := (hline.mono Ioo_subset_Icc_self).lowerSemicontinuousWithinAt c hc
  rwa [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hIoo

/-- A nonzero continuous linear functional is negative at `z - x` for some `z` in any given
neighborhood of `x`. -/
theorem exists_mem_apply_sub_neg_of_mem_nhds (hs : s ∈ 𝓝 x) (hf' : f' ≠ 0) :
    ∃ z ∈ s, f' (z - x) < 0 := by
  obtain ⟨v, hv⟩ : ∃ v, f' v < 0 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf'
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨v, h⟩
    · exact ⟨-v, by simpa using h⟩
  have hlim : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hts, ht⟩ := ((hlim.eventually_mem hs).and self_mem_nhdsWithin).exists
  exact ⟨_, hts, by simpa using mul_neg_of_pos_of_neg ht hv⟩

end Normed
