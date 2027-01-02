/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted orthogonal trial certificates

A matroid is the native independence model for a finite menu of trials. In descending
weight order, each rejected trial has an earlier selected subset whose extension by that
trial is dependent. A supplied trace of these rejections certifies maximality in each
weight threshold, hence optimality of the additive objective among bases. The theorem
uses the native rank of a restriction; it does not introduce another matroid.

Weights are represented by a common offset and nonnegative layer increments. The
offset cancels between equal-sized bases; the layers may be arbitrary finite sets,
with the rejection condition required in each. For a descending-weight greedy scan
the layers are upper weight thresholds, so every earlier selected trial in a rejection
witness lies in its layer. This is a certificate for a supplied scan, not an implementation
of a greedy search algorithm.

For orthogonal measurements with strictly positive Gram diagonal, log determinant is
the sum of log diagonal scores. Thus the certificate is valid for determinant selection
when both compared Gram matrices are diagonal and the log-diagonals have the given layer
representation. Nonorthogonal measurements do not in general satisfy this identity.

Classical background: Edmonds, *Matroids and the greedy algorithm*, Mathematical
Programming 1 (1971), 127–136, doi:10.1007/BF01584082. No novelty claim for matroid
greedy optimality or diagonal determinant identities.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathEconLib.ForMathlib.TrialSelection

variable {α κ : Type*} [DecidableEq α]

/-- Earlier rejection witnesses in a layer certify that the chosen intersection is a
native basis of that layer. Each witness may be smaller than the final intersection. -/
theorem intersection_isBasis_of_rejections (M : Matroid α) (B L : Finset α)
    (hB : M.Indep (B : Set α)) (hL : (L : Set α) ⊆ M.E)
    (hreject : ∀ a ∈ L, a ∉ B → ∃ S : Finset α,
      S ⊆ B ∩ L ∧ ¬M.Indep ((insert a S : Finset α) : Set α)) :
    M.IsBasis ((B ∩ L : Finset α) : Set α) (L : Set α) := by
  classical
  have hI : M.Indep ((B ∩ L : Finset α) : Set α) :=
    hB.subset (fun x hx => (Finset.mem_inter.mp hx).1)
  refine hI.isBasis_of_forall_insert (fun x hx => (Finset.mem_inter.mp hx).2) ?_
  intro a ha
  have haL : a ∈ L := ha.1
  have haB : a ∉ B := fun h => ha.2 (Finset.mem_inter.mpr ⟨h, haL⟩)
  obtain ⟨S, hS, hn⟩ := hreject a haL haB
  refine M.dep_of_not_indep ?_ ?_
  · intro h
    apply hn
    apply h.subset
    intro x hx
    change x ∈ insert a S at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hS hx)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hL haL
    · exact hL (Finset.mem_inter.mp hx).2

/-- The layer basis has at least as many elements as any independent competitor
restricted to the layer. This is exactly the native matroid rank comparison. -/
theorem layer_card_le (M : Matroid α) (B C L : Finset α)
    (hB : M.IsBasis ((B ∩ L : Finset α) : Set α) (L : Set α))
    (hC : M.Indep (C : Set α)) : (C ∩ L).card ≤ (B ∩ L).card := by
  have hI : M.Indep ((C ∩ L : Finset α) : Set α) :=
    hC.subset (fun x hx => (Finset.mem_inter.mp hx).1)
  have h : ((C ∩ L : Finset α) : Set α).encard ≤ M.eRk (L : Set α) :=
    hI.encard_le_eRk_of_subset (fun x hx => (Finset.mem_inter.mp hx).2)
  rw [hB.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
    Set.encard_coe_eq_coe_finsetCard] at h
  exact ENat.natCast_le_natCast.mp h

/-- A common offset and a sum of nonnegative threshold increments give modular weights. -/
def layerWeight (K : Finset κ) (L : κ → Finset α) (δ : κ → ℝ) (c : ℝ) (a : α) : ℝ :=
  c + ∑ k ∈ K, if a ∈ L k then δ k else 0

/-- Exact layer-cake identity for the total marginal score of any chosen finite set. -/
theorem sum_layerWeight (K : Finset κ) (L : κ → Finset α) (δ : κ → ℝ)
    (c : ℝ) (B : Finset α) :
    ∑ a ∈ B, layerWeight K L δ c a =
      (B.card : ℝ) * c + ∑ k ∈ K, (δ k) * ((B ∩ L k).card : ℝ) := by
  classical
  unfold layerWeight
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hfilter : B.filter (fun a => a ∈ L k) = B ∩ L k := by
    ext a
    simp
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- A supplied greedy trace certifies maximum additive weight among all competing bases.
The common offset need not be nonnegative because all bases have equal size. -/
theorem layerWeight_optimal_of_rejections (M : Matroid α)
    (K : Finset κ) (L : κ → Finset α) (δ : κ → ℝ) (c : ℝ) (B C : Finset α)
    (hB : M.IsBase (B : Set α)) (hC : M.IsBase (C : Set α))
    (hL : ∀ k ∈ K, (L k : Set α) ⊆ M.E)
    (hδ : ∀ k ∈ K, 0 ≤ δ k)
    (hreject : ∀ k ∈ K, ∀ a ∈ L k, a ∉ B → ∃ S : Finset α,
      S ⊆ B ∩ L k ∧ ¬M.Indep ((insert a S : Finset α) : Set α)) :
    (∑ a ∈ C, layerWeight K L δ c a) ≤ ∑ a ∈ B, layerWeight K L δ c a := by
  classical
  rw [sum_layerWeight, sum_layerWeight]
  have hc := hC.ncard_eq_ncard_of_isBase hB
  simp only [Set.ncard_coe_finset] at hc
  rw [hc]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro k hk
  have hbasis := intersection_isBasis_of_rejections M B (L k) hB.indep (hL k hk)
    (hreject k hk)
  have hcard : (C ∩ L k).card ≤ (B ∩ L k).card :=
    layer_card_le M B C (L k) hbasis hC.indep
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (hδ k hk)

/-- Diagonal Gram matrices have determinant equal to the product of their trial
variances. The diagonal is over the chosen trial subtype, not the entire menu. -/
theorem orthogonal_det_eq_product (B : Finset α) (G : Matrix B B ℝ) (d : α → ℝ)
    (hdiag : ∀ i : B, G i i = d i)
    (hoff : ∀ i j : B, i ≠ j → G i j = 0) :
    G.det = ∏ a ∈ B, d a := by
  classical
  have hG : G = Matrix.diagonal (fun i : B => d i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simpa using hdiag i
    · rw [hoff i j hij, Matrix.diagonal_apply_ne _ hij]
  rw [hG, Matrix.det_diagonal, Finset.prod_coe_sort]

/-- The exact replacement of log determinant by additive marginal log variances is
valid for positive diagonal Gram matrices. -/
theorem orthogonal_logdet_eq_sum (B : Finset α) (G : Matrix B B ℝ) (d : α → ℝ)
    (hd : ∀ a ∈ B, 0 < d a) (hdiag : ∀ i : B, G i i = d i)
    (hoff : ∀ i j : B, i ≠ j → G i j = 0) :
    Real.log G.det = ∑ a ∈ B, Real.log (d a) := by
  rw [orthogonal_det_eq_product B G d hdiag hoff]
  exact Real.log_prod (fun a ha => (hd a ha).ne')

/-- Actual determinant optimality for two orthogonal feasible measurement bases,
provided the log variances have the exact modular threshold representation. -/
theorem orthogonal_det_optimal_of_rejections (M : Matroid α)
    (K : Finset κ) (L : κ → Finset α) (δ : κ → ℝ) (c : ℝ) (B C : Finset α)
    (d : α → ℝ) (GB : Matrix B B ℝ) (GC : Matrix C C ℝ)
    (hB : M.IsBase (B : Set α)) (hC : M.IsBase (C : Set α))
    (hL : ∀ k ∈ K, (L k : Set α) ⊆ M.E) (hδ : ∀ k ∈ K, 0 ≤ δ k)
    (hreject : ∀ k ∈ K, ∀ a ∈ L k, a ∉ B → ∃ S : Finset α,
      S ⊆ B ∩ L k ∧ ¬M.Indep ((insert a S : Finset α) : Set α))
    (hd : ∀ a, 0 < d a) (hw : ∀ a, Real.log (d a) = layerWeight K L δ c a)
    (hdiagB : ∀ i : B, GB i i = d i) (hoffB : ∀ i j : B, i ≠ j → GB i j = 0)
    (hdiagC : ∀ i : C, GC i i = d i) (hoffC : ∀ i j : C, i ≠ j → GC i j = 0) :
    GC.det ≤ GB.det := by
  have hpB : 0 < GB.det := by
    rw [orthogonal_det_eq_product B GB d hdiagB hoffB]
    exact Finset.prod_pos (fun a _ => hd a)
  have hpC : 0 < GC.det := by
    rw [orthogonal_det_eq_product C GC d hdiagC hoffC]
    exact Finset.prod_pos (fun a _ => hd a)
  apply (Real.log_le_log_iff hpC hpB).mp
  rw [orthogonal_logdet_eq_sum C GC d (fun a _ => hd a) hdiagC hoffC,
    orthogonal_logdet_eq_sum B GB d (fun a _ => hd a) hdiagB hoffB]
  simp_rw [hw]
  exact layerWeight_optimal_of_rejections M K L δ c B C hB hC hL hδ hreject

/-- Two trial Gram determinant: the penalty is the square of the cross inner product. -/
theorem two_trial_gram_det (a b x : ℝ) :
    (Matrix.det !![a, x; x, b]) = a * b - x ^ 2 := by
  rw [Matrix.det_fin_two_of]
  ring

/-- In dimension two orthogonality is exactly the condition for no determinant coupling. -/
theorem two_trial_factor_iff (a b x : ℝ) :
    (Matrix.det !![a, x; x, b]) = a * b ↔ x = 0 := by
  rw [two_trial_gram_det]
  constructor
  · intro h
    by_contra hn
    have hp : 0 < x ^ 2 := sq_pos_of_ne_zero hn
    linarith
  · intro h
    rw [h]
    ring

end MathEconLib.ForMathlib.TrialSelection
