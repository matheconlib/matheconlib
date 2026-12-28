/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith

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

/-- Compactness of all mixes of a fixed number of recipes. -/
private theorem compact_mixes (hS : IsCompact S) (n : ℕ) :
    IsCompact {y | ∃ (z : Fin n → E) (w : Fin n → ℝ), range z ⊆ S ∧
      w ∈ stdSimplex ℝ (Fin n) ∧ ∑ i, w i • z i = y} := by
  let f : (Fin n → E) × (Fin n → ℝ) → E := fun p ↦ ∑ i, p.2 i • p.1 i
  have hf : Continuous f := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  have hz : IsCompact {z : Fin n → E | range z ⊆ S} := by
    simpa [Set.pi, range_subset_iff] using
      (isCompact_univ_pi (s := fun _ : Fin n ↦ S) fun _ ↦ hS)
  convert (hz.prod (isCompact_stdSimplex ℝ (Fin n))).image hf using 1
  ext y
  exact ⟨fun ⟨z, w, h, hw, he⟩ ↦ ⟨(z, w), ⟨h, hw⟩, he⟩,
    fun ⟨p, h, he⟩ ↦ ⟨p.1, p.2, h.1, h.2, he⟩⟩

private theorem card_bound {J : Type} [Fintype J] {z : J → E}
    (hz : AffineIndependent ℝ z) : Fintype.card J ≤ Module.finrank ℝ E + 1 :=
  hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)

/-- A finite union of compact simplex images suffices for the full convex hull. -/
theorem compact_hull (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  let C (n : ℕ) := {y | ∃ (z : Fin n → E) (w : Fin n → ℝ), range z ⊆ S ∧
    w ∈ stdSimplex ℝ (Fin n) ∧ ∑ i, w i • z i = y}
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

theorem attain (hS : IsCompact S) (hf : (feasible S b).Nonempty) :
    ∃ x, Optimal S b x := by
  have hclosed : IsClosed {y : Profile I | ∀ i, y (some i) ≤ b i} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply _) continuous_const
  exact ((compact_hull hS).inter_right hclosed).exists_isMinOn hf
    (continuous_apply none).continuousOn

end MathEconLibExamples.SparseIndustry
