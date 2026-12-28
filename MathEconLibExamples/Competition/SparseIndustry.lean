/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sparse industries on compact production menus

Normalize the positive output target to one. Each recipe records its cost
at index none and its use of labor type i at some i, per unit delivered.
Mixing weights are output shares, not firm counts. The menu may be infinite.

Motivated by Imas, Koh and Legg, *Organizing Intelligence* (2026),
Appendix A.1, https://arxiv.org/abs/2611.05417. A boundary argument saves
one recipe over direct Carathéodory in the space of labor and cost.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SparseIndustry

open Set Filter MeasureTheory
open scoped Topology

section Geometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {x : E}

private def weights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem compact_weights (n : ℕ) : IsCompact (weights n) := by
  have he : weights n = Icc 0 1 ∩ {w : Fin n → ℝ | ∑ i, w i = 1} := by
    ext w
    constructor
    · rintro ⟨h, hw⟩
      refine ⟨⟨h, fun i ↦ ?_⟩, hw⟩
      exact (Finset.single_le_sum (f := w) (fun j _ ↦ h j) (Finset.mem_univ i)).trans_eq hw
    · exact fun h ↦ ⟨h.1.1, h.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)

omit [FiniteDimensional ℝ E] in
/-- Compactness of all mixes of a fixed number of recipes. -/
private theorem compact_mixes (hS : IsCompact S) (n : ℕ) :
    IsCompact {y | ∃ (z : Fin n → E) (w : Fin n → ℝ), range z ⊆ S ∧
      w ∈ weights n ∧ ∑ i, w i • z i = y} := by
  let f : (Fin n → E) × (Fin n → ℝ) → E := fun p ↦ ∑ i, p.2 i • p.1 i
  have hf : Continuous f := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  have hz : IsCompact {z : Fin n → E | range z ⊆ S} := by
    simpa [Set.pi, range_subset_iff] using
      (isCompact_univ_pi (s := fun _ : Fin n ↦ S) fun _ ↦ hS)
  convert (hz.prod (compact_weights n)).image hf using 1
  ext y
  exact ⟨fun ⟨z, w, h, hw, he⟩ ↦ ⟨(z, w), ⟨h, hw⟩, he⟩,
    fun ⟨p, h, he⟩ ↦ ⟨p.1, p.2, h.1, h.2, he⟩⟩

private theorem card_bound {J : Type} [Fintype J] {z : J → E}
    (hz : AffineIndependent ℝ z) : Fintype.card J ≤ Module.finrank ℝ E + 1 :=
  hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

/-- A finite union of compact simplex images suffices for the full convex hull. -/
theorem compact_hull (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  let C (n : ℕ) := {y | ∃ (z : Fin n → E) (w : Fin n → ℝ), range z ⊆ S ∧
    w ∈ weights n ∧ ∑ i, w i • z i = y}
  have he : convexHull ℝ S = ⋃ n ∈ Iic (Module.finrank ℝ E + 1), C n := by
    ext y
    simp only [mem_iUnion, mem_Iic]
    constructor
    · intro hy
      obtain ⟨J, inst, z, w, hz, hi, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hy
      let e := (Fintype.equivFin J).symm
      refine ⟨Fintype.card J, card_bound hi, z ∘ e, w ∘ e,
        (range_comp_subset_range _ _).trans hz, ⟨fun i ↦ (hp (e i)).le,
        (e.sum_comp w).trans hw⟩, ?_⟩
      exact (e.sum_comp fun j ↦ w j • z j).trans hm
    · rintro ⟨n, _, z, w, hz, hw, rfl⟩
      exact (convex_convexHull ℝ S).sum_mem (fun i _ ↦ hw.1 i) hw.2
        fun i _ ↦ subset_convexHull ℝ S (hz (mem_range_self i))
  rw [he]
  exact (finite_Iic _).isCompact_biUnion fun n _ ↦ compact_mixes hS n

/-- On the boundary we can save one point. Otherwise positive barycentric
coordinates in a full affine basis would give an interior point. -/
theorem boundary_mix (hx : x ∈ convexHull ℝ S) (hout : x ∉ interior (convexHull ℝ S)) :
    ∃ (J : Type) (_ : Fintype J) (z : J → E) (w : J → ℝ),
      Fintype.card J ≤ Module.finrank ℝ E ∧ range z ⊆ S ∧ Function.Injective z ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • z j = x := by
  obtain ⟨J, inst, z, w, hz, hi, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hx
  refine ⟨J, inst, z, w, ?_, hz, hi.injective, hp, hw, hm⟩
  by_contra h
  have he := le_antisymm (card_bound hi) (Nat.succ_le_of_lt (lt_of_not_ge h))
  let b : AffineBasis J ℝ E := ⟨z, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr he⟩
  apply hout
  apply interior_mono (convexHull_mono (show range b ⊆ S from hz))
  rw [b.interior_convexHull]
  intro i
  have hcoord := b.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hcoord
  change b.coord i (∑ j, w j • z j) = w i at hcoord
  rw [hm] at hcoord
  exact hcoord.symm ▸ hp i

end Geometry

abbrev Profile (I : Type) := Option I → ℝ

variable {I : Type} [Fintype I] {S : Set (Profile I)} {b : I → ℝ} {x : Profile I}

/-- Labor ceilings on the average recipe. -/
def feasible (S : Set (Profile I)) (b : I → ℝ) : Set (Profile I) :=
  {y ∈ convexHull ℝ S | ∀ i, y (some i) ≤ b i}

def Optimal (S : Set (Profile I)) (b : I → ℝ) (x : Profile I) : Prop :=
  x ∈ feasible S b ∧ ∀ y ∈ feasible S b, x none ≤ y none

/-- Preserve the entire optimal profile, including use of slack inputs. -/
theorem sparse (hx : Optimal S b x) :
    ∃ (J : Type) (_ : Fintype J) (z : J → Profile I) (w : J → ℝ),
      Fintype.card J ≤ Fintype.card I + 1 ∧ range z ⊆ S ∧ Function.Injective z ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • z j = x := by
  have hout : x ∉ interior (convexHull ℝ S) := by
    intro h
    let f (t : ℝ) : Profile I := fun j ↦ x j - t * (if j.isSome then 0 else 1)
    have hc : Continuous f := continuous_pi fun _ ↦
      continuous_const.sub (continuous_id.mul continuous_const)
    have hf : f 0 = x := by ext; simp [f]
    have ht : Tendsto f (𝓝[>] 0) (𝓝 x) := hf ▸ hc.continuousWithinAt
    obtain ⟨t, ht, hy⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp h))).exists
    have he := hx.2 (f t) ⟨hy, fun i ↦ by simpa [f] using hx.1.2 i⟩
    simp only [f, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_one] at he
    exact (sub_lt_self _ (show 0 < t from ht)).not_ge he
  simpa only [Profile, Module.finrank_pi, Fintype.card_option] using boundary_mix hx.1.1 hout

omit [Fintype I] in
theorem attain [Finite I] (hS : IsCompact S) (hf : (feasible S b).Nonempty) :
    ∃ x, Optimal S b x := by
  let := Fintype.ofFinite I
  have hclosed : IsClosed {y : Profile I | ∀ i, y (some i) ≤ b i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply _) continuous_const
  exact ((compact_hull hS).inter_right hclosed).exists_isMinOn hf
    (continuous_apply none).continuousOn

/-- Probability distributions, including nonatomic ones, give no further
feasible profiles. Compactness ensures the hull is already closed. -/
theorem integral_feasible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → Profile I} (hS : IsCompact S)
    (hf : Integrable f μ) (hs : ∀ᵐ j ∂μ, f j ∈ S)
    (hc : ∀ i, (∫ j, f j ∂μ) (some i) ≤ b i) :
    (∫ j, f j ∂μ) ∈ feasible S b :=
  ⟨(convex_convexHull ℝ S).integral_mem (compact_hull hS).isClosed
    (hs.mono fun _ h ↦ subset_convexHull ℝ S h) hf, hc⟩

/-- A feasible compact menu admits a least-cost industry with at most
one more active recipe than there are labor types. -/
theorem optimal_mix (hS : IsCompact S) (hf : (feasible S b).Nonempty) :
    ∃ (J : Type) (_ : Fintype J) (z : J → Profile I) (w : J → ℝ),
      Fintype.card J ≤ Fintype.card I + 1 ∧ range z ⊆ S ∧ Function.Injective z ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ Optimal S b (∑ j, w j • z j) := by
  obtain ⟨x, hx⟩ := attain hS hf
  obtain ⟨J, t, z, w, hn, hs, hi, hp, hw, he⟩ := sparse hx
  exact ⟨J, t, z, w, hn, hs, hi, hp, hw, he.symm ▸ hx⟩

section Sharp

variable [DecidableEq I]

/-- Each recipe uses one labor type for free or incurs cost without labor. -/
def axis (j : Option I) (t : ℝ) : Profile I := fun i ↦ if i = j then t else 0

def axes (I : Type) [DecidableEq I] : Set (Profile I) :=
  ⋃ j : Option I, axis j '' Icc (1 : ℝ) 2

theorem axes_compact (I : Type) [Finite I] [DecidableEq I] : IsCompact (axes I) := by
  apply isCompact_iUnion
  intro j
  apply isCompact_Icc.image
  apply continuous_pi
  intro i
  by_cases h : i = j
  · simp only [axis, ite_eq_left h]
    exact continuous_id
  · simp only [axis, ite_eq_right h]
    exact continuous_const

theorem axes_infinite (I : Type) [DecidableEq I] : (axes I).Infinite := by
  intro hf
  have hsub : Icc (1 : ℝ) 2 ⊆ (fun x : Profile I ↦ x none) '' axes I := by
    intro t ht
    exact ⟨axis none t, mem_iUnion.mpr ⟨none, t, ht, rfl⟩, by simp [axis]⟩
  exact (Icc_infinite (by norm_num : (1 : ℝ) < 2)) ((hf.image _).subset hsub)

def quota (I : Type) [Fintype I] : ℝ := (Fintype.card (Option I) : ℝ)⁻¹

private theorem quota_pos (I : Type) [Fintype I] : 0 < quota I := by
  unfold quota
  positivity

private theorem quota_sum (I : Type) [Fintype I] : ∑ _ : Option I, quota I = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, quota, mul_inv_cancel₀ (by positivity)]

private theorem mass_ge_one (hx : x ∈ convexHull ℝ (axes I)) : 1 ≤ ∑ i, x i := by
  obtain ⟨J, inst, z, w, hz, _, hp, hw, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  calc
    1 = ∑ j, w j := hw.symm
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
      rw [← Finset.mul_sum]
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hz (mem_range_self j))
      obtain ⟨r, hr, he⟩ := hi
      rw [← he]
      simpa [axis] using mul_le_mul_of_nonneg_left hr.1 (hp j).le

private theorem forced (hy : x ∈ feasible (axes I) (fun _ ↦ quota I))
    (hc : x none ≤ quota I) : x = fun _ ↦ quota I := by
  have h : ∀ i, x i ≤ quota I := by
    rintro (_ | i)
    · exact hc
    · exact hy.2 i
  funext i
  apply le_antisymm (h i)
  apply le_of_not_gt
  intro hl
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ h j) ⟨i, Finset.mem_univ i, hl⟩
  exact (mass_ge_one hy.1).not_gt (hh.trans_eq (quota_sum I))

/-- Equal shares of the cheapest endpoints attain all ceilings and minimize cost. -/
theorem uniform_optimal (I : Type) [Fintype I] [DecidableEq I] :
    Optimal (axes I) (fun _ ↦ quota I) (fun _ ↦ quota I) := by
  refine ⟨⟨?_, fun _ ↦ le_rfl⟩, ?_⟩
  · have he : ∑ j : Option I, quota I • axis j 1 = (fun _ ↦ quota I : Profile I) := by
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, axis]
    rw [← he]
    exact (convex_convexHull ℝ (axes I)).sum_mem (fun _ _ ↦ (quota_pos I).le)
      (quota_sum I) fun j _ ↦ subset_convexHull ℝ _ (mem_iUnion.mpr ⟨j, 1, ⟨le_rfl,
        by norm_num⟩, rfl⟩)
  · intro y hy
    apply le_of_not_gt
    intro h
    exact h.ne (congrFun (forced hy h.le) none)

/-- Sharp for every number of labor types, even on infinite compact menus.
Omitting one axis would leave a zero coordinate in the optimal profile. -/
theorem support_lower {J : Type} [Fintype J] {z : J → Profile I} {w : J → ℝ}
    (hz : range z ⊆ axes I)
    (ho : Optimal (axes I) (fun _ ↦ quota I) (∑ j, w j • z j)) :
    Fintype.card I + 1 ≤ Fintype.card J := by
  have he := forced ho.1 (ho.2 _ (uniform_optimal I).1)
  have htag : ∀ j, ∃ i : Option I, z j ∈ axis i '' Icc (1 : ℝ) 2 :=
    fun j ↦ mem_iUnion.mp (hz (mem_range_self j))
  choose tag ht using htag
  have hsurj : Function.Surjective tag := by
    intro i
    by_contra h
    have hzero : (∑ j, w j • z j) i = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      obtain ⟨r, _, hr⟩ := ht j
      have hn : i ≠ tag j := fun hh ↦ h ⟨j, hh.symm⟩
      rw [← hr]
      simp [axis, hn]
    rw [he] at hzero
    exact (quota_pos I).ne' hzero
  simpa using Fintype.card_le_of_surjective tag hsurj

end Sharp

end MathEconLibExamples.SparseIndustry
