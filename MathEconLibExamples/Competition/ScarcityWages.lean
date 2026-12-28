/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SparseIndustry
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Scarcity wages and binding labor ceilings

Select an extreme optimal industry. A perturbation preserving its binding
inputs works in both directions for sufficiently small changes in shares.
Hence the active recipes are affinely independent on those inputs alone.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SparseIndustry

open Set Filter
open scoped Topology

variable {I J : Type} [Fintype I] [Fintype J] {S : Set (Profile I)}
  {b : I → ℝ} {x : Profile I} {z : J → Profile I} {w : J → ℝ}

abbrev Binding (x : Profile I) (b : I → ℝ) := {i : I // x (some i) = b i}

private theorem extreme_direction
    (hx : Optimal S b x)
    (he : x ∈ ({y ∈ feasible S b | y none = x none}).extremePoints ℝ)
    (d : Profile I) (hd : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ feasible S b) : d = 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • d ∈ feasible S b :=
    (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ)))).eventually hd
  obtain ⟨t, ht, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and
    ((hd.and hn).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  have h₃ := hx.2 _ h₁
  have h₄ := hx.2 _ h₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at h₃ h₄
  have h₅ : x + t • d = x := he.2
    (x₁ := x + t • d) (x₂ := x + (-t) • d)
    ⟨h₁, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
    ⟨h₂, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]; linarith⟩
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
  exact (smul_eq_zero.mp (add_eq_left.mp h₅)).resolve_left (ne_of_gt (show 0 < t from ht))

private theorem independent_binding
    (hx : Optimal S b x)
    (he : x ∈ ({y ∈ feasible S b | y none = x none}).extremePoints ℝ)
    (hz : range z ⊆ S) (hi : AffineIndependent ℝ z)
    (hp : ∀ j, 0 < w j) (hw : ∑ j, w j = 1) (hm : ∑ j, w j • z j = x) :
    AffineIndependent ℝ (fun j (i : Binding x b) ↦ z j (some i.val)) := by
  rw [affineIndependent_iff_of_fintype]
  intro v hv hd
  rw [Finset.weightedVSub_eq_linear_combination _ hv] at hd
  let d := ∑ j, v j • z j
  have hbind (i : Binding x b) : d (some i.val) = 0 := by
    simpa [d, Finset.sum_apply] using congrFun hd i
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < w j + t * v j := by
    refine eventually_all.mpr fun j ↦ ?_
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using hp j))
  have hcap : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (x + t • d) (some i) ≤ b i := by
    refine eventually_all.mpr fun i ↦ ?_
    rcases (hx.1.2 i).eq_or_lt with h | h
    · exact Eventually.of_forall fun t ↦ by
        have hz' : d (some i) = 0 := hbind ⟨i, h⟩
        simp [hz', h]
    · have hc : Continuous (fun t : ℝ ↦ x (some i) + t * d (some i)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using h))).mono
        fun _ ht ↦ le_of_lt ht
  have hzero : d = 0 := by
    apply extreme_direction hx he
    filter_upwards [hpos, hcap] with t ht hc
    refine ⟨?_, hc⟩
    have hsum : ∑ j, (w j + t * v j) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hv, mul_zero, add_zero]
    have hy := (convex_convexHull ℝ S).sum_mem (z := z) (fun j _ ↦ (ht j).le)
      hsum fun j _ ↦ subset_convexHull ℝ _ (hz (mem_range_self j))
    simpa only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hm, d] using hy
  exact (affineIndependent_iff_of_fintype ℝ z).mp hi v hv
    (by rw [Finset.weightedVSub_eq_linear_combination _ hv]; exact hzero)

/-- There is an optimum using at most one more recipe than the number
of ceilings binding at that same optimum. No strict feasibility is needed. -/
theorem binding_mix (hS : IsCompact S) (hf : (feasible S b).Nonempty) :
    ∃ x, Optimal S b x ∧ ∃ (J : Type) (_ : Fintype J) (z : J → Profile I) (w : J → ℝ),
      Fintype.card J ≤ Nat.card (Binding x b) + 1 ∧ range z ⊆ S ∧ Function.Injective z ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • z j = x := by
  classical
  obtain ⟨a, ha⟩ := attain hS hf
  have hc : IsCompact (feasible S b) := by
    have hclosed : IsClosed {y : Profile I | ∀ i, y (some i) ≤ b i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply _) continuous_const
    exact (compact_hull hS).inter_right hclosed
  have hk : IsCompact {y ∈ feasible S b | y none = a none} :=
    hc.inter_right (isClosed_eq (continuous_apply none) continuous_const)
  obtain ⟨x, he⟩ := hk.extremePoints_nonempty ⟨a, ha.1, rfl⟩
  have hcost : x none = a none := he.1.2
  have hx : Optimal S b x := ⟨he.1.1, fun y hy ↦ hcost.trans_le (ha.2 y hy)⟩
  obtain ⟨J, inst, z, w, hz, hi, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hx.1.1
  refine ⟨x, hx, J, inst, z, w, ?_, hz, hi.injective, hp, hw, hm⟩
  have h := independent_binding hx (by rw [hcost]; exact he) hz hi hp hw hm
  have hle := h.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using hle

end MathEconLibExamples.SparseIndustry
