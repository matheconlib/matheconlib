/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Order.Lattice

/-!
# Sparse domination by a convex combination

For a nonempty finite family of rows in a positive number of coordinates, every
nonnegative linear test has some row scoring at most the candidate iff the candidate
belongs to the convex hull plus the nonnegative orthant. One mixture works for
all tests, with at most as many positive coefficients as coordinates.

This is the real converse and sharp support refinement of the sufficient integer
certificate in `TokenLib.WeightedPooling.weighted_deletion_exact` (Svyable/TokenLib,
`TokenLib/Semantics/WeightedPooling.lean`, e3dbb2c1bd10eeaaefdfaca4f6aa6b82669cd63a).
The proof uses only Mathlib.
-/

@[expose] public section

namespace MathEconLib.SparseReserve

open Set
open scoped Pointwise

variable {I J : Type*} [Finite I] [Nonempty I]

private lemma box_interior [Finite J] (x b : J → ℝ) :
    x ∈ interior (Iic b) ↔ ∀ j, x j < b j := by
  have h : Iic b = Set.univ.pi (fun j ↦ Iic (b j)) := by
    ext z
    simp [Pi.le_def]
  rw [h, interior_pi_set Set.finite_univ]
  simp

/-- Push the candidate down along the diagonal until its lower box touches the hull.
The shift may be negative before imposing the linear tests. -/
private theorem contact [Finite J] [Nonempty J] (a : I → J → ℝ) (d : J → ℝ) :
    ∃ (y : J → ℝ) (t : ℝ) (f : StrongDual ℝ (J → ℝ)),
      y ∈ convexHull ℝ (range a) ∧ y ≤ d - t • (1 : J → ℝ) ∧
      f ≠ 0 ∧ (∀ z ≤ d - t • (1 : J → ℝ), f z ≤ f y) ∧ ∀ i, f y ≤ f (a i) := by
  let := Fintype.ofFinite J
  let K := convexHull ℝ (range a)
  have hne : K.Nonempty := (range_nonempty a).mono (subset_convexHull ℝ _)
  let gap (x : J → ℝ) := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ d j - x j)
  have hgap : Continuous gap :=
    Continuous.finset_inf'_apply _ (fun j _ ↦ continuous_const.sub (continuous_apply j))
  obtain ⟨y, hy, hmax⟩ :=
    ((finite_range a).isCompact_convexHull ℝ).exists_isMaxOn hne hgap.continuousOn
  let b := d - gap y • (1 : J → ℝ)
  have hyb : y ≤ b := by
    intro j
    have hj : gap y ≤ d j - y j := Finset.inf'_le _ (Finset.mem_univ j)
    simpa [b] using (le_sub_comm.mp hj)
  have hd : Disjoint (interior (Iic b)) K := by
    refine Set.disjoint_left.mpr fun x hx hxK ↦ (hmax hxK).not_gt ?_
    apply (Finset.lt_inf'_iff _).mpr
    intro j _
    have hj := (box_interior x b).mp hx j
    exact lt_sub_comm.mp (show x j < d j - gap y by simpa [b] using hj)
  have hi : (interior (Iic b)).Nonempty :=
    ⟨b - 1, (box_interior _ _).mpr fun j ↦ by simp⟩
  obtain ⟨f, u, hf, hlo, hhi⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_Iic b) (convex_convexHull ℝ _) hd hi hne
  exact ⟨y, gap y, f, hy, hyb, hf, fun z hz ↦ (hlo z hz).trans (hhi y hy),
    fun i ↦ (hlo y hyb).trans (hhi _ (subset_convexHull ℝ _ (mem_range_self i)))⟩

variable [Fintype J] [Nonempty J]

omit [Nonempty J] in
/-- A supporting functional of the lower box has nonnegative coordinates.
Its value on the all-ones vector is therefore strictly positive. -/
private lemma positive_normal {b y : J → ℝ} {f : StrongDual ℝ (J → ℝ)}
    (hy : y ≤ b) (hne : f ≠ 0) (h : ∀ z ≤ b, f z ≤ f y) :
    ∃ w : J → ℝ, 0 ≤ w ∧ (∀ x, w ⬝ᵥ x = f x) ∧ 0 < f 1 := by
  classical
  let w (j : J) := f (Pi.single j 1)
  have hw : 0 ≤ w := by
    intro j
    have hj : 0 ≤ (Pi.single j 1 : J → ℝ) := by
      intro k
      by_cases hk : k = j <;> simp [hk]
    have hsub := h (y - Pi.single j 1) ((sub_le_self _ hj).trans hy)
    rw [map_sub] at hsub
    exact (sub_le_self_iff _).mp hsub
  have hdot (x : J → ℝ) : w ⬝ᵥ x = f x := by
    have hx : ∑ j, x j • (Pi.single j 1 : J → ℝ) = x := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      w ⬝ᵥ x = f (∑ j, x j • (Pi.single j 1 : J → ℝ)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [w, mul_comm]
      _ = _ := congrArg f hx
  refine ⟨w, hw, hdot, ?_⟩
  have wne : w ≠ 0 := by
    intro hz
    apply hne
    ext x
    rw [← hdot, hz, zero_dotProduct]
    rfl
  obtain ⟨j, hj⟩ := Function.ne_iff.mp wne
  rw [← hdot]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hw k) zero_le_one)
    ⟨j, Finset.mem_univ _, mul_pos ((hw j).lt_of_ne hj.symm) zero_lt_one⟩

omit [Nonempty J] in
/-- A strictly positive convex representation of a contact point stays in its
supporting hyperplane. Its affine directions lie in a proper kernel. -/
private lemma face_card {T : Type*} [Fintype T] {z : T → J → ℝ} {p : T → ℝ}
    {y : J → ℝ} {f : StrongDual ℝ (J → ℝ)} (hf : f ≠ 0) (hmin : ∀ i, f y ≤ f (z i))
    (hind : AffineIndependent ℝ z) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (hmix : ∑ i, p i • z i = y) :
    Fintype.card T ≤ Fintype.card J := by
  have heq : ∑ i, p i * f y = ∑ i, p i * f (z i) := by
    rw [← Finset.sum_mul, hsum, one_mul]
    simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg f hmix).symm
  have hface (i : T) : f (z i) = f y := by
    have hle (j : T) (_ : j ∈ Finset.univ) := mul_le_mul_of_nonneg_left (hmin j) (hp j).le
    exact mul_left_cancel₀ (hp i).ne'
      ((Finset.sum_eq_sum_iff_of_le hle).mp heq i (Finset.mem_univ i)).symm
  have hker : vectorSpan ℝ (range z) ≤ LinearMap.ker f.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change f (z i - z j) = 0
    rw [map_sub, hface, hface, sub_self]
  have hproper : vectorSpan ℝ (range z) ≠ ⊤ := by
    intro ht
    rw [ht, top_le_iff, LinearMap.ker_eq_top] at hker
    apply hf
    ext x
    exact DFunLike.congr_fun hker x
  have hdim := Submodule.finrank_lt hproper
  rw [Module.finrank_pi] at hdim
  exact hind.card_le_finrank_succ.trans hdim

private theorem sparse_of_tests (a : I → J → ℝ) (d : J → ℝ)
    (h : ∀ w : J → ℝ, 0 ≤ w → ∃ i, w ⬝ᵥ a i ≤ w ⬝ᵥ d) :
    ∃ s : Finset I, s.card ≤ Fintype.card J ∧ ∃ p : I → ℝ,
      (∀ i ∈ s, 0 < p i) ∧ ∑ i ∈ s, p i = 1 ∧ ∑ i ∈ s, p i • a i ≤ d := by
  classical
  obtain ⟨y, t, f, hy, hyb, hf, hlo, hhi⟩ := contact a d
  obtain ⟨w, hw, hdot, hpos⟩ := positive_normal hyb hf hlo
  obtain ⟨i, hi⟩ := h w hw
  rw [hdot, hdot] at hi
  have ht : 0 ≤ t := by
    have hb := (hlo _ le_rfl).trans ((hhi i).trans hi)
    rw [map_sub, map_smul, smul_eq_mul] at hb
    exact nonneg_of_mul_nonneg_left ((sub_le_self_iff _).mp hb) hpos
  have hyd : y ≤ d := hyb.trans (sub_le_self _ (smul_nonneg ht zero_le_one))
  obtain ⟨T, inst, z, p, hz, hind, hp, hsum, hmix⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hex (k : T) : ∃ i, a i = z k := hz (mem_range_self k)
  choose r hr using hex
  have hinj : Function.Injective r := by
    intro k l hkl
    apply hind.injective
    rw [← hr k, ← hr l, hkl]
  have hmin (k : T) : f y ≤ f (z k) := by rw [← hr k]; exact hhi _
  have hcount := face_card hf hmin hind hp hsum hmix
  refine ⟨Finset.univ.image r, ?_, Function.extend r p 0, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact hcount
  · intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    rw [hinj.extend_apply]
    exact hp k
  · rw [Finset.sum_image hinj.injOn]
    simpa only [hinj.extend_apply] using hsum
  · rw [Finset.sum_image hinj.injOn]
    simpa only [hinj.extend_apply, hr, hmix] using hyd

omit [Finite I] [Nonempty I] [Nonempty J] in
private lemma upper_of_sparse (a : I → J → ℝ) (d : J → ℝ)
    (h : ∃ s : Finset I, s.card ≤ Fintype.card J ∧ ∃ p : I → ℝ,
      (∀ i ∈ s, 0 < p i) ∧ ∑ i ∈ s, p i = 1 ∧ ∑ i ∈ s, p i • a i ≤ d) :
    d ∈ convexHull ℝ (range a) + Ici (0 : J → ℝ) := by
  obtain ⟨s, _, p, hp, hsum, hle⟩ := h
  have hm : ∑ i ∈ s, p i • a i ∈ convexHull ℝ (range a) :=
    (convex_convexHull ℝ _).sum_mem (fun i hi ↦ (hp i hi).le) hsum
      (fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i))
  exact ⟨_, hm, d - ∑ i ∈ s, p i • a i, sub_nonneg.mpr hle, add_sub_cancel _ _⟩

omit [Finite I] [Nonempty I] [Nonempty J] in
private lemma tests_of_upper (a : I → J → ℝ) (d : J → ℝ)
    (h : d ∈ convexHull ℝ (range a) + Ici (0 : J → ℝ)) :
    ∀ w : J → ℝ, 0 ≤ w → ∃ i, w ⬝ᵥ a i ≤ w ⬝ᵥ d := by
  rintro w hw
  obtain ⟨y, hy, z, hz, rfl⟩ := h
  by_contra! hbad
  have hlin : IsLinearMap ℝ (dotProduct w) :=
    ⟨dotProduct_add w, fun c ↦ dotProduct_smul c w⟩
  have hgt : w ⬝ᵥ (y + z) < w ⬝ᵥ y := by
    refine convexHull_min ?_ (convex_halfSpace_gt hlin (w ⬝ᵥ (y + z))) hy
    rintro _ ⟨i, rfl⟩
    exact hbad i
  exact hgt.not_ge (dotProduct_le_dotProduct_of_nonneg_left (le_add_of_nonneg_right hz) hw)

/-- A row is redundant for every nonnegative linear test exactly when it belongs to
the upper convex hull of the retained rows. -/
theorem redundant_iff_mem (a : I → J → ℝ) (d : J → ℝ) :
    (∀ w : J → ℝ, 0 ≤ w → ∃ i, w ⬝ᵥ a i ≤ w ⬝ᵥ d) ↔
      d ∈ convexHull ℝ (range a) + Ici (0 : J → ℝ) :=
  ⟨fun h ↦ upper_of_sparse a d (sparse_of_tests a d h), tests_of_upper a d⟩

/-- A single mixture of at most as many rows as coordinates suffices for every
nonnegative test. The finite set indexes actual retained rows, even with duplicates. -/
theorem redundant_iff_sparse (a : I → J → ℝ) (d : J → ℝ) :
    (∀ w : J → ℝ, 0 ≤ w → ∃ i, w ⬝ᵥ a i ≤ w ⬝ᵥ d) ↔
      ∃ s : Finset I, s.card ≤ Fintype.card J ∧ ∃ p : I → ℝ,
        (∀ i ∈ s, 0 < p i) ∧ ∑ i ∈ s, p i = 1 ∧ ∑ i ∈ s, p i • a i ≤ d :=
  ⟨sparse_of_tests a d, fun h ↦ tests_of_upper a d (upper_of_sparse a d h)⟩

end MathEconLib.SparseReserve

namespace MathEconLib.SparseReserve

section Sharpness

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The retained deficits in the sharp example are the coordinate vectors scaled by the
number of projects. For at least two projects every column contains a zero, so these
are also actual deficits for calls obtained by subtracting each row from the constant
vector of column peaks. In one dimension even the singleton zero row needs one atom. -/
noncomputable def spike (i j : J) : ℝ := if i = j then (Fintype.card J : ℝ) else 0

variable [Nonempty J]

/-- Equal weights on every spike reproduce the omitted all-ones row. -/
theorem spike_uniform :
    (∀ _i : J, 0 < 1 / (Fintype.card J : ℝ)) ∧
      (∑ _i : J, 1 / (Fintype.card J : ℝ)) = 1 ∧
      (∑ i : J, (1 / (Fintype.card J : ℝ)) • spike i) = (1 : J → ℝ) := by
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ one_div_pos.mpr hm, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hm.ne']
  · funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spike, mul_ite, mul_zero,
      Fintype.sum_ite_eq', div_mul_cancel₀ _ hm.ne', Pi.one_apply]

/-- Every certificate for the all-ones row uses all projects with equal weights.
The conclusion holds even without assuming the coefficients are nonnegative. -/
theorem spike_forces_uniform (s : Finset J) (w : J → ℝ) (hsum : ∑ i ∈ s, w i = 1)
    (hle : ∑ i ∈ s, w i • spike i ≤ (1 : J → ℝ)) :
    s = Finset.univ ∧ ∀ i, w i = 1 / (Fintype.card J : ℝ) := by
  have hmass : ∑ j, (∑ i ∈ s, w i • spike i) j = ∑ _j : J, (1 : ℝ) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spike, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq, ← Finset.sum_mul, hsum, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have sat (j : J) : (if j ∈ s then w j * (Fintype.card J : ℝ) else 0) = 1 := by
    have hj := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hmass j (Finset.mem_univ j)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spike, mul_ite, mul_zero,
      Finset.sum_ite_eq', Pi.one_apply] using hj
  have hmem (j : J) : j ∈ s := by
    by_contra h
    simpa only [ite_eq_right h, zero_ne_one] using sat j
  refine ⟨Finset.eq_univ_of_forall hmem, fun i ↦ ?_⟩
  have hm : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (eq_div_iff hm.ne').mpr ((ite_eq_left (hmem i)).symm.trans (sat i))

end Sharpness

end MathEconLib.SparseReserve
