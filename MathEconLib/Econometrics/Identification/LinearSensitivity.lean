/-
Copyright (c) 2026 Tetsuya Kaji, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Bo Cowgill
-/
module

public import MathEconLib.Econometrics.Identification.Linear
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Data.Matrix.Mul
import MathEconLib.ForMathlib.Analysis.Convex.DotProduct
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sharp sensitivity sets for linear targets

The observation is `p = A b + e`. The coefficient `b` is unrestricted, and the error `e` lies in a
known set `E`. The error can come from a direct effect of an instrument, a departure from parallel
trends, or any other violation of the moment equation `A b = p`. The identified set of a target `L`
collects the values `L b` over all coefficients and admissible errors that reproduce `p`.

When a continuous linear functional `q` satisfies `q ∘ₗ A = L`, the target is `q p - q e`, so `q`
alone gives the valid set `q p - q '' E`. When the target has several representations, their valid
sets can differ. Suppose that the observation space is Hausdorff and locally convex, `A` has a
finite-dimensional range, `E` is compact and convex, and some coefficient fits the observation with
an admissible error. The identified set of a scalar target is then exactly the intersection of the
valid sets. No single `q` need give it, or even attain one of its endpoints. If no `q` represents
the target, the intersection is the whole line.

## Main results

* `mem_identifiedSet_add_error_iff`: the intersection formula for a scalar target.
* `mem_identifiedSet_add_error_iff_forall_dual`: the joint identified set of finitely many targets.
  It is in general smaller than the product of the sets of the individual targets.
* `exists_sub_mem_iff_forall_dual`: the observation is compatible with the error set exactly when
  every overidentifying restriction is.
* `mem_identifiedSet_add_error_iff_and`: both formulas together, for a scalar target and an
  observation that need not be compatible with the error set.
* `exists_identifiedSet_add_error_eq_Icc` and `identifiedSet_add_error_eq_univ`: when some
  coefficient fits with an admissible error, the identified set of a scalar target is a nonempty
  compact interval if and only if `A.ker ≤ L.ker`, and it is the whole line otherwise. No
  coefficient need fit with zero error.
* `exists_sub_mem_Icc_iff_forall_dotProduct` and `mem_identifiedSet_Icc_iff_and`: test fit and
  scalar target membership for separate lower and upper bounds on the moment errors.
* `mem_identifiedSet_box_iff`: a separate bound `r i` on each moment error, when some coefficient
  fits within the bounds. A bound may be zero, which keeps that moment exact.
* `exists_abs_sub_le_iff_forall_dotProduct`: for nonnegative bounds, whether some coefficient fits
  within them.
* `mem_identifiedSet_norm_iff`: a bound on a norm of the whole error vector, in a finite-dimensional
  observation space, when some coefficient fits within the bound.

The error set is symmetric in the last three results only. For the general ones, it can be
asymmetric, for example when a bounded direct effect is known to be nonnegative.

## Scope

`A`, `L`, `p`, and `E` are population objects. The results are neither confidence intervals nor
statements about local misspecification. The coefficient is unrestricted; sign or shape restrictions
on `b` are not covered. Compactness of `E` is sufficient for the formulas, and closedness and
convexity alone are not. Unbounded polyhedral error sets, such as those of one-sided moment
inequalities, are not covered.

## References

* Christian Bontemps, Thierry Magnac, and Eric Maurin (2012), *Set Identified Linear Models*,
  *Econometrica* **80**(3), 1129–1155. [DOI: 10.3982/ECTA7637](https://doi.org/10.3982/ECTA7637).
  The closest antecedent. They characterize the coefficient set under incomplete linear moment
  restrictions, including overidentifying ones, through its support function. The statements here
  are for a linear target and a general compact convex error set, and allow an unidentified
  coefficient.
* Timothy G. Conley, Christian B. Hansen, and Peter E. Rossi (2012), *Plausibly Exogenous*,
  *Review of Economics and Statistics* **94**(1), 260–272.
  [DOI: 10.1162/REST_a_00139](https://doi.org/10.1162/REST_a_00139). Support restrictions on the
  direct effects of instruments motivate the error set.
* Matthew A. Masten and Alexandre Poirier (2021), *Salvaging Falsified Instrumental Variable
  Models*, *Econometrica* **89**(3), 1449–1469.
  [DOI: 10.3982/ECTA17969](https://doi.org/10.3982/ECTA17969). For linear IV with a separate bound
  on each direct effect, their Theorem 1 writes the coefficient set as linear inequalities, and
  their Corollary 1 writes it as an intersection of intervals when the coefficient is a scalar.
* Timothy B. Armstrong and Michal Kolesár (2021), *Sensitivity Analysis Using Approximate Moment
  Condition Models*, *Quantitative Economics* **12**(1), 77–108.
  [DOI: 10.3982/QE1609](https://doi.org/10.3982/QE1609). They study inference when moment
  conditions hold up to an error in a known convex set. The population statements here do not
  formalize their results.
-/

public section

namespace MathEconLib.Identification

open Set Matrix
open scoped Pointwise

section General

variable {B Y V : Type*} [AddCommGroup B] [Module ℝ B]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup V] [Module ℝ V]
  {A : B →ₗ[ℝ] Y} {E : Set Y} {p : Y}

/-- A target value is attained exactly when some coefficient gives it and leaves an admissible
error. -/
theorem mem_identifiedSet_add_error {L : B →ₗ[ℝ] V} {t : V} :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p ↔
      ∃ b, p - A b ∈ E ∧ L b = t := by
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨⟨b, e⟩, ⟨-, he⟩, rfl, rfl⟩
    exact ⟨b, by simpa using he, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(b, p - A b), ⟨mem_univ _, hb⟩, add_sub_cancel _ _, rfl⟩

/-- If the target does not vanish on the kernel of `A`, bounding the errors does not help: once some
coefficient fits with an admissible error, every value of the target is attained. -/
theorem identifiedSet_add_error_eq_univ {L : B →ₗ[ℝ] ℝ} (hs : ∃ b, p - A b ∈ E)
    (hL : ¬ A.ker ≤ L.ker) :
    identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p = univ := by
  obtain ⟨b, hb⟩ := hs
  obtain ⟨k, hk, hkL⟩ := IsConcreteLE.not_le_iff_exists.mp hL
  rw [LinearMap.mem_ker] at hk hkL
  refine eq_univ_of_forall fun t => mem_identifiedSet_add_error.mpr
    ⟨b + ((t - L b) / L k) • k, by simpa [hk] using hb, ?_⟩
  rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hkL, add_sub_cancel]

variable [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
  [LocallyConvexSpace ℝ Y] [T2Space Y] [FiniteDimensional ℝ A.range]

/-- The joint identified set of a target with values in a finite-dimensional space. The condition
runs over the functions `q` of the observation that represent some linear combination `g` of the
target. The case `g = 0` says that the observation is compatible with the error set, so neither
compatibility nor identification is assumed. -/
theorem mem_identifiedSet_add_error_iff_forall_dual [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {L : B →ₗ[ℝ] V} (hE : IsCompact E) (hc : Convex ℝ E) {t : V} :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p ↔
      ∀ (q : StrongDual ℝ Y) (g : StrongDual ℝ V), (∀ b, q (A b) = g (L b)) →
        q p - g t ∈ q '' E := by
  rw [mem_identifiedSet_add_error]
  constructor
  · rintro ⟨b, hb, rfl⟩ q g hq
    exact ⟨_, hb, by rw [map_sub, hq]⟩
  intro h
  by_contra hn
  let W := ((-A).prod L).range
  have : FiniteDimensional ℝ W := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := ((-A.range.subtype).prodMap (.id : V →ₗ[ℝ] V)).range) ?_
    rintro _ ⟨b, rfl⟩
    exact ⟨(⟨A b, b, rfl⟩, L b), rfl⟩
  have hd : Disjoint (E ×ˢ {t}) ((p, (0 : V)) +ᵥ (W : Set (Y × V))) := by
    rw [disjoint_left]
    rintro ⟨e, _⟩ ⟨he, rfl⟩ ⟨_, ⟨b, rfl⟩, hb⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hb
    refine hn ⟨b, ?_, by simpa using h₂⟩
    rw [sub_eq_add_neg]
    exact (show p + -A b = e from h₁) ▸ he
  obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed
    (hc.prod (convex_singleton t)) (hE.prod isCompact_singleton) (W.convex.vadd _)
    (W.isClosed_of_finiteDimensional.vadd _) hd
  have hf (y : Y) (w : V) : f (y, w) = f (y, 0) + f (0, w) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hv' (b : B) : v < f (p, 0) + f (-A b, L b) := by
    have h₁ := hv _ (vadd_mem_vadd_set (LinearMap.mem_range_self ((-A).prod L) b))
    rwa [vadd_eq_add, map_add] at h₁
  -- A linear function bounded below on a subspace vanishes there.
  have h0 (b : B) : f (-A b, L b) = 0 := by
    by_contra hne
    have h₁ := hv' (((v - f (p, 0)) / f (-A b, L b)) • b)
    rw [map_smul, map_smul, ← smul_neg, ← Prod.smul_mk, map_smul, smul_eq_mul,
      div_mul_cancel₀ _ hne, add_sub_cancel] at h₁
    exact lt_irrefl _ h₁
  obtain ⟨e, he, heq⟩ := h (f.comp (.inl ℝ Y V)) (f.comp (.inr ℝ Y V)) fun b => by
    have h₁ := h0 b
    have h₂ : f (-A b, 0) = -f (A b, 0) := by rw [← map_neg f, Prod.neg_mk, neg_zero]
    rw [hf, h₂] at h₁
    exact neg_add_eq_zero.mp h₁
  have h₁ := hu (e, t) ⟨he, rfl⟩
  have h₂ := hv' 0
  rw [hf] at h₁
  simp only [map_zero, neg_zero, Prod.mk_zero_zero, add_zero] at h₂
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at heq
  linarith

/-- Some coefficient reproduces the observation with an admissible error exactly when every
overidentifying restriction `q ∘ A = 0` can be met by an admissible error. -/
theorem exists_sub_mem_iff_forall_dual (hE : IsCompact E) (hc : Convex ℝ E) :
    (∃ b, p - A b ∈ E) ↔
      ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = 0) → q p ∈ q '' E := by
  have h := mem_identifiedSet_add_error_iff_forall_dual (A := A) (L := (0 : B →ₗ[ℝ] ℝ))
    (p := p) (t := 0) hE hc
  rw [mem_identifiedSet_add_error] at h
  simpa using h

/-- The sharp identified set of a scalar target under a compact convex set of errors is the
intersection of the sets `q p - q '' E` over all `q` that represent the target.

The hypothesis `hs` says that the observation is compatible with the error set, which
`exists_sub_mem_iff_forall_dual` characterizes. Without it, the identified set is empty, but no `q`
may be available to show this. If no `q` represents the target, the condition holds for every `t`,
in agreement with `identifiedSet_add_error_eq_univ`. -/
theorem mem_identifiedSet_add_error_iff {L : B →ₗ[ℝ] ℝ} (hE : IsCompact E) (hc : Convex ℝ E)
    (hs : ∃ b, p - A b ∈ E) {t : ℝ} :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p ↔
      ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = L b) → q p - t ∈ q '' E := by
  rw [mem_identifiedSet_add_error_iff_forall_dual hE hc]
  constructor
  · exact fun h q hq => h q (.id ℝ ℝ) hq
  · intro h q g hq
    have hg (x : ℝ) : g x = g 1 * x := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rcases eq_or_ne (g 1) 0 with h0 | h0
    · obtain ⟨b, hb⟩ := hs
      exact ⟨_, hb, by rw [map_sub, hq, hg, hg t, h0, zero_mul, zero_mul]⟩
    · obtain ⟨e, he, heq⟩ := h ((g 1)⁻¹ • q) fun b => by
        rw [_root_.smul_apply, hq, hg (L b), smul_eq_mul, inv_mul_cancel_left₀ h0]
      refine ⟨e, he, ?_⟩
      rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, eq_sub_iff_add_eq] at heq
      rw [hg t, eq_sub_iff_add_eq, ← mul_right_inj' (inv_ne_zero h0), mul_add,
        inv_mul_cancel_left₀ h0, heq]

/-- Without assuming that the observation is compatible with the error set, a target value is
attained exactly when every overidentifying restriction can be met by an admissible error and every
`q` that represents the target admits the value. -/
theorem mem_identifiedSet_add_error_iff_and {L : B →ₗ[ℝ] ℝ} (hE : IsCompact E)
    (hc : Convex ℝ E) {t : ℝ} :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p ↔
      (∀ q : StrongDual ℝ Y, (∀ b, q (A b) = 0) → q p ∈ q '' E) ∧
        ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = L b) → q p - t ∈ q '' E := by
  rw [← exists_sub_mem_iff_forall_dual hE hc]
  constructor
  · intro ht
    obtain ⟨b, hb, -⟩ := mem_identifiedSet_add_error.mp ht
    exact ⟨⟨b, hb⟩, (mem_identifiedSet_add_error_iff hE hc ⟨b, hb⟩).mp ht⟩
  · exact fun ⟨hs, h⟩ => (mem_identifiedSet_add_error_iff hE hc hs).mpr h

omit [LocallyConvexSpace ℝ Y] in
/-- If the target vanishes on the kernel of `A` and some coefficient fits with an admissible error,
the identified set is a nonempty compact interval. In particular, both endpoints are attained. -/
theorem exists_identifiedSet_add_error_eq_Icc {L : B →ₗ[ℝ] ℝ} (hE : IsCompact E)
    (hc : Convex ℝ E) (hs : ∃ b, p - A b ∈ E) (hL : A.ker ≤ L.ker) :
    ∃ l u, l ≤ u ∧ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2)
      (fun m => L m.1) p = Icc l u := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A.range →ₗ[ℝ] ℝ, ∀ b, ψ (A.rangeRestrict b) = L b := by
    have hk : A.rangeRestrict.ker ≤ L.ker := by rwa [LinearMap.ker_rangeRestrict]
    exact ⟨A.rangeRestrict.liftOfSurjective A.surjective_rangeRestrict ⟨L, hk⟩,
      fun _ => LinearMap.equivOfSurjective_apply A.surjective_rangeRestrict hk⟩
  let F : Set A.range := {y | p - (y : Y) ∈ E}
  have hF : IsCompact F :=
    ((Homeomorph.subLeft p).isClosedEmbedding.comp
      A.range.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal).isCompact_preimage hE
  have hFc : Convex ℝ F :=
    hc.affine_preimage (AffineMap.const ℝ A.range p - A.range.subtype.toAffineMap)
  have hS : identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p =
      ψ '' F := by
    ext t
    rw [mem_identifiedSet_add_error]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨A.rangeRestrict b, hb, hψ b⟩
    · rintro ⟨⟨_, b, rfl⟩, hb, rfl⟩
      exact ⟨b, hb, (hψ b).symm⟩
  obtain ⟨b, hb⟩ := hs
  have hne : (ψ '' F).Nonempty := ⟨_, A.rangeRestrict b, hb, rfl⟩
  have hK := hF.image ψ.continuous_of_finiteDimensional
  have hI := eq_Icc_of_connected_compact
    ⟨hne, (hFc.linear_image ψ).isPreconnected⟩ hK
  exact ⟨_, _, nonempty_Icc.mp (hI ▸ hne), hS.trans hI⟩

end General

/-- The values of a linear function on a symmetric convex set fill the interval between any
attained value and its negative. -/
private theorem mem_image_of_abs_le {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {E : Set Y}
    (hc : Convex ℝ E) (hn : ∀ e ∈ E, -e ∈ E) (q : Y →ₗ[ℝ] ℝ) {e : Y} (he : e ∈ E) {x : ℝ}
    (hx : |x| ≤ |q e|) : x ∈ q '' E := by
  have h₁ : |q e| ∈ q '' E := by
    rcases abs_choice (q e) with h | h
    · exact ⟨e, he, h.symm⟩
    · exact ⟨-e, hn e he, by rw [map_neg, h]⟩
  have h₂ : -|q e| ∈ q '' E := by
    obtain ⟨y, hy, h⟩ := h₁
    exact ⟨-y, hn y hy, by rw [map_neg, h]⟩
  exact (hc.linear_image q).ordConnected.out h₂ h₁ (abs_le.mp hx)

/-- The sharp identified set when a norm of the error vector is at most `r`, and some coefficient
fits within this bound. Each representation `q` gives an interval around `q p` with radius
`‖q‖ * r`, where `‖q‖` is the dual norm. If there is no representation, the set is the whole
line. -/
theorem mem_identifiedSet_norm_iff {B Y : Type*} [AddCommGroup B] [Module ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {A : B →ₗ[ℝ] Y}
    {L : B →ₗ[ℝ] ℝ} {p : Y} {r t : ℝ} (hs : ∃ b, ‖p - A b‖ ≤ r) :
    t ∈ identifiedSet {m : B × Y | ‖m.2‖ ≤ r} (fun m => A m.1 + m.2) (fun m => L m.1) p ↔
      ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = L b) → |q p - t| ≤ ‖q‖ * r := by
  have : ProperSpace Y := FiniteDimensional.proper ℝ Y
  have hM : {m : B × Y | ‖m.2‖ ≤ r} = univ ×ˢ Metric.closedBall 0 r := by ext; simp
  have hr : 0 ≤ r := hs.elim fun _ h => (norm_nonneg _).trans h
  rw [hM, mem_identifiedSet_add_error_iff (isCompact_closedBall 0 r) (convex_closedBall 0 r)
    (by simpa using hs)]
  refine forall₂_congr fun q _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨e, he, heq⟩
    rw [← heq]
    exact q.le_opNorm_of_le (by simpa using he)
  · obtain ⟨e, he, heq⟩ := ((isCompact_closedBall (0 : Y) 1).image q.continuous.norm).sSup_mem
      ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
    rw [q.sSup_unitClosedBall_eq_norm] at heq
    refine mem_image_of_abs_le (convex_closedBall 0 r) (by simp) q.toLinearMap (e := r • e)
      ?_ (h.trans_eq ?_)
    · rw [mem_closedBall_zero_iff] at he ⊢
      rw [norm_smul, Real.norm_of_nonneg hr]
      exact mul_le_of_le_one_right hr he
    · change _ = |q (r • e)|
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr, ← Real.norm_eq_abs, ← heq, mul_comm]

section Box

variable {ι B : Type*} [Fintype ι] [AddCommGroup B] [Module ℝ B] {A : B →ₗ[ℝ] ι → ℝ}
  {L : B →ₗ[ℝ] ℝ} {p r w : ι → ℝ} {t : ℝ}

/-- Any weights that represent the target give a valid bound when each moment `i` has an error of at
most `r i`. -/
theorem abs_dotProduct_sub_le_of_mem_identifiedSet (hw : ∀ b, w ⬝ᵥ A b = L b)
    (ht : t ∈ identifiedSet {m : B × (ι → ℝ) | ∀ i, |m.2 i| ≤ r i} (fun m => A m.1 + m.2)
      (fun m => L m.1) p) :
    |w ⬝ᵥ p - t| ≤ ∑ i, |w i| * r i := by
  obtain ⟨⟨b, e⟩, he, rfl, rfl⟩ := mem_identifiedSet.mp ht
  simp only [dotProduct_add, hw, add_sub_cancel_left]
  have hr : 0 ≤ r := fun i ↦ (abs_nonneg _).trans (he i)
  have hmem : w ⬝ᵥ e ∈ (fun y : ι → ℝ ↦ w ⬝ᵥ y) '' Icc (-r) r :=
    ⟨e, ⟨fun i ↦ (abs_le.mp (he i)).1, fun i ↦ (abs_le.mp (he i)).2⟩, rfl⟩
  rwa [image_dotProduct_Icc w r hr, mem_Icc, ← abs_le] at hmem

/-- On a finite observation space, linear tests can be written with explicit weights.
Taking the zero target and offset also gives the feasibility test. -/
private theorem forall_dual_error_iff (A : B →ₗ[ℝ] ι → ℝ) (p : ι → ℝ) (g : B → ℝ) (t : ℝ)
    (E : Set (ι → ℝ)) :
    (∀ q : StrongDual ℝ (ι → ℝ), (∀ b, q (A b) = g b) → q p - t ∈ q '' E) ↔
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = g b) → w ⬝ᵥ p - t ∈ (fun e ↦ w ⬝ᵥ e) '' E := by
  classical
  constructor
  · exact fun h w hw ↦ h (LinearMap.toContinuousLinearMap (dotProductEquiv ℝ ι w)) hw
  · intro h q hq
    obtain ⟨w, hw⟩ := (dotProductEquiv ℝ ι).surjective q.toLinearMap
    have hqw : (q : (ι → ℝ) → ℝ) = (fun e ↦ w ⬝ᵥ e) :=
      funext fun e ↦ (LinearMap.congr_fun hw e).symm
    rw [hqw]
    exact h w fun b ↦ (congrFun hqw (A b)).symm.trans (hq b)

variable {l u : ι → ℝ}

/-- An unrestricted coefficient fits the observation with errors between `l` and `u` iff
every weighted combination eliminating the coefficient lies in its attainable interval. -/
theorem exists_sub_mem_Icc_iff_forall_dotProduct (hlu : l ≤ u) :
    (∃ b, p - A b ∈ Icc l u) ↔
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = 0) →
        w ⬝ᵥ p ∈ Icc (∑ i, min (w i * l i) (w i * u i))
          (∑ i, max (w i * l i) (w i * u i)) := by
  rw [exists_sub_mem_iff_forall_dual isCompact_Icc (convex_Icc l u)]
  simpa only [sub_zero, image_dotProduct_Icc_of_le _ l u hlu] using
    forall_dual_error_iff A p (fun _ ↦ 0) 0 (Icc l u)

/-- For coordinate-specific error intervals, check feasibility and all weights representing
the scalar target. The first condition still tests fit when there are no representing weights. -/
theorem mem_identifiedSet_Icc_iff_and (hlu : l ≤ u) :
    t ∈ identifiedSet (univ ×ˢ Icc l u) (fun m : B × (ι → ℝ) ↦ A m.1 + m.2)
        (fun m ↦ L m.1) p ↔
      (∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = 0) →
        w ⬝ᵥ p ∈ Icc (∑ i, min (w i * l i) (w i * u i))
          (∑ i, max (w i * l i) (w i * u i))) ∧
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = L b) →
        w ⬝ᵥ p - t ∈ Icc (∑ i, min (w i * l i) (w i * u i))
          (∑ i, max (w i * l i) (w i * u i)) := by
  rw [mem_identifiedSet_add_error_iff_and isCompact_Icc (convex_Icc l u),
    ← exists_sub_mem_iff_forall_dual isCompact_Icc (convex_Icc l u),
    exists_sub_mem_Icc_iff_forall_dotProduct hlu]
  exact and_congr Iff.rfl (by
    simpa only [image_dotProduct_Icc_of_le _ l u hlu] using
      forall_dual_error_iff A p L t (Icc l u))

/-- The sharp identified set when each moment `i` has an error of at most `r i`, and some
coefficient fits within these bounds. Each `w` that represents the target gives an interval around
`w ⬝ᵥ p` with radius `∑ i, |w i| * r i`, and the identified set is the intersection of these
intervals. If no `w` represents the target, the set is the whole line.

For asymmetric errors, use `mem_identifiedSet_Icc_iff_and`. -/
theorem mem_identifiedSet_box_iff (hs : ∃ b, ∀ i, |p i - A b i| ≤ r i) :
    t ∈ identifiedSet {m : B × (ι → ℝ) | ∀ i, |m.2 i| ≤ r i} (fun m => A m.1 + m.2)
        (fun m => L m.1) p ↔
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = L b) → |w ⬝ᵥ p - t| ≤ ∑ i, |w i| * r i := by
  have hr (i : ι) : 0 ≤ r i := hs.elim fun _ h => (abs_nonneg _).trans (h i)
  have hM : {m : B × (ι → ℝ) | ∀ i, |m.2 i| ≤ r i} = univ ×ˢ Icc (-r) r := by
    ext m; simp [abs_le, Pi.le_def, forall_and]
  rw [hM, mem_identifiedSet_add_error_iff isCompact_Icc (convex_Icc _ _)
    (by simpa [abs_le, Pi.le_def, forall_and] using hs)]
  simpa only [image_dotProduct_Icc _ r hr, mem_Icc, ← abs_le] using
    forall_dual_error_iff A p L t (Icc (-r) r)

/-- Some coefficient fits the observation with an error of at most `r i` in each moment `i` exactly
when every weighted combination of the moments that eliminates the coefficient is within its bound.
This characterizes the hypothesis of `mem_identifiedSet_box_iff`. Sven Benson suggested this
criterion. -/
theorem exists_abs_sub_le_iff_forall_dotProduct (hr : 0 ≤ r) :
    (∃ b, ∀ i, |p i - A b i| ≤ r i) ↔
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = 0) → |w ⬝ᵥ p| ≤ ∑ i, |w i| * r i := by
  classical
  have h := exists_sub_mem_iff_forall_dual (A := A) (p := p) (isCompact_Icc (a := -r) (b := r))
    (convex_Icc _ _)
  simp only [mem_Icc, Pi.le_def, Pi.neg_apply, Pi.sub_apply, ← forall_and, ← abs_le] at h
  rw [h]
  simpa only [sub_zero, image_dotProduct_Icc _ r hr, mem_Icc, ← abs_le] using
    forall_dual_error_iff A p (fun _ ↦ 0) 0 (Icc (-r) r)

/-- When `A` is surjective, any weight representing the target is unique and its interval is sharp.
This is the case without overidentifying restrictions. The coefficient itself may still not be
unique, and a target that does not vanish on the kernel of `A` has no representing weight. -/
theorem identifiedSet_box_eq_Icc_of_surjective (hA : Function.Surjective A) (hr : 0 ≤ r)
    (hw : ∀ b, w ⬝ᵥ A b = L b) :
    identifiedSet {m : B × (ι → ℝ) | ∀ i, |m.2 i| ≤ r i} (fun m => A m.1 + m.2)
        (fun m => L m.1) p =
      Icc (w ⬝ᵥ p - ∑ i, |w i| * r i) (w ⬝ᵥ p + ∑ i, |w i| * r i) := by
  obtain ⟨b, hb⟩ := hA p
  ext t
  rw [mem_identifiedSet_box_iff ⟨b, fun i => by simpa [hb] using hr i⟩, ← mem_Icc_iff_abs_le]
  constructor
  · exact fun h => h w hw
  · intro h w' hw'
    have : w' = w := dotProduct_eq _ _ fun y => by
      obtain ⟨b, rfl⟩ := hA y
      rw [hw', hw]
    rw [this]
    exact h

end Box

end MathEconLib.Identification
