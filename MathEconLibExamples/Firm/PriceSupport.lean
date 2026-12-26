/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Firm.Aggregation
public import MathEconLib.Firm.PriceSupport
public import MathEconLib.Competition.PriceSupportAlternative
import Mathlib.Tactic.NormNum

/-!
# Common prices for infinitely many firms with a nonconvex technology

Each firm in `ℕ` can remain inactive or transform one unit of the first good into
one unit of the second. The zero profile has a supporting price normalized on the
first good, and a nonzero common price. Normalization on the transformation itself
is impossible: that bundle is already a feasible deviation.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Firm.PriceSupport

open MathEconLib MathEconLib.Firm

/-- A two-point transformation technology, shared by countably many firms. -/
def technology (_ : ℕ) : Set (ℝ × ℝ) := {0, (-1, 1)}

/-- Every firm chooses inaction. -/
def inaction (_ : ℕ) : ℝ × ℝ := 0

theorem inaction_feasible (i : ℕ) : inaction i ∈ technology i := by
  simp [inaction, technology]

/-- The midpoint of the two available bundles is unavailable. -/
theorem technology_not_convex (i : ℕ) : ¬ Convex ℝ (technology i) := by
  intro h
  have hm := h (by simp [technology] : (0 : ℝ × ℝ) ∈ technology i)
    (by simp [technology] : ((-1, 1) : ℝ × ℝ) ∈ technology i)
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num [technology, Prod.ext_iff] at hm

/-- The first coordinate separates the numeraire from all feasible deviations. -/
theorem numeraire_notMem_closedCone :
    ((1, 0) : ℝ × ℝ) ∉
      (PointedCone.hull ℝ (feasibleDeviations technology inaction)).closure := by
  apply (MathEconLib.exists_normalized_support_iff_notMem_closedCone _ _).1
  refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, rfl, ?_⟩
  rintro _ ⟨i, z, hz, rfl⟩
  simp only [technology, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> norm_num [inaction]

/-- A checked application of the normalized common-price alternative. -/
theorem exists_normalized_common_price :
    ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q (1, 0) = 1 ∧
      ∀ i, inaction i ∈ profitMaximizers q.toLinearMap (technology i) :=
  (exists_common_price_iff_numeraire_notMem_closedCone technology inaction
    inaction_feasible (1, 0)).2 numeraire_notMem_closedCone

open scoped Pointwise in
/-- The same normalized price supports aggregate inaction for every finite subindustry. -/
theorem finite_industry_inaction (n : ℕ) :
    ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q (1, 0) = 1 ∧
      0 ∈ profitMaximizers q.toLinearMap (∑ i : Fin n, technology i.val) := by
  obtain ⟨q, hq, hs⟩ := exists_normalized_common_price
  refine ⟨q, hq, ?_⟩
  have h := (sum_mem_profitMaximizers_iff (q := q.toLinearMap)
    (Y := fun i : Fin n ↦ technology i.val) (y := fun i ↦ inaction i.val)
    (fun i ↦ inaction_feasible i.val)).2 (fun i ↦ hs i.val)
  simpa only [inaction, Finset.sum_const_zero] using h

/-- A checked application of the nonzero common-price alternative. -/
theorem exists_nonzero_common_price :
    ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q ≠ 0 ∧
      ∀ i, inaction i ∈ profitMaximizers q.toLinearMap (technology i) := by
  apply (exists_nonzero_common_price_iff_closedCone_ne_top technology inaction
    inaction_feasible).2
  intro htop
  exact numeraire_notMem_closedCone (htop ▸ Submodule.mem_top)

/-- The transformation itself belongs to the closed cone as an actual deviation. -/
theorem transformation_mem_closedCone :
    ((-1, 1) : ℝ × ℝ) ∈
      (PointedCone.hull ℝ (feasibleDeviations technology inaction)).closure := by
  apply subset_closure
  apply PointedCone.subset_hull
  exact ⟨0, (-1, 1), by simp [technology], by simp [inaction]⟩

/-- A feasible profitable deviation obstructs this alternative normalization. -/
theorem not_exists_transformation_normalized_price :
    ¬ ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q (-1, 1) = 1 ∧
      ∀ i, inaction i ∈ profitMaximizers q.toLinearMap (technology i) := by
  intro h
  exact ((exists_common_price_iff_numeraire_notMem_closedCone technology inaction
    inaction_feasible (-1, 1)).1 h) transformation_mem_closedCone

/-- One firm chooses either zero or one unit of a harmful activity, with no benefit. -/
def damageProblem : Competition.SupportingPrice.Problem Unit (fun _ ↦ ℝ) ℝ where
  feasible _ := {0, 1}
  benefit _ _ := 0
  contribution _ x := x
  damage z := z

/-- With zero charge, both feasible choices are private maximizers. -/
theorem damageProblem_response {x : ℝ} (hx : x = 0 ∨ x = 1) :
    damageProblem.IsPriceResponse 0 (fun _ ↦ x) := by
  apply Competition.SupportingPrice.Problem.isPriceResponse_iff.2
  intro i
  refine ⟨by simpa [damageProblem] using hx, ?_⟩
  intro z hz
  simp [damageProblem]

/-- Full coverage of feasible comparison aggregates makes the cone criterion sufficient
for welfare optimality. -/
theorem damageProblem_zero_optimal :
    (fun _ : Unit ↦ (0 : ℝ)) ∈ damageProblem.welfareMaximizers := by
  have hresponse := damageProblem_response (x := 0) (Or.inl rfl)
  apply damageProblem.mem_welfareMaximizers_of_no_pure_money_gain
    (S := Set.Ici 0) hresponse.mem_feasible
  · intro a ha
    have h := ha ()
    simp only [damageProblem, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have ha0 : 0 ≤ a () := by
      rcases h with h | h <;> simp [h]
    simpa [Competition.SupportingPrice.Problem.aggregate, damageProblem] using ha0
  · apply (damageProblem.exists_price_iff_no_pure_money_gain hresponse.mem_feasible
      (Set.Ici 0)).1
    refine ⟨0, hresponse, ?_⟩
    intro z hz
    simpa [Competition.SupportingPrice.Problem.aggregate, damageProblem] using hz

/-- The criterion on an empty support domain can hold at an inefficient profile. -/
theorem damageProblem_empty_domain_criterion :
    ((0, 1) : ℝ × ℝ) ∉ (PointedCone.hull ℝ
      (damageProblem.priceComparisons (fun _ ↦ 1) ∅)).closure := by
  have hresponse := damageProblem_response (x := 1) (Or.inr rfl)
  apply (damageProblem.exists_price_iff_no_pure_money_gain hresponse.mem_feasible ∅).1
  exact ⟨0, hresponse, fun _ hz ↦ False.elim hz⟩

/-- The empty-domain certificate does not establish welfare optimality. -/
theorem damageProblem_one_not_optimal :
    (fun _ : Unit ↦ (1 : ℝ)) ∉ damageProblem.welfareMaximizers := by
  intro h
  have hm := (Competition.SupportingPrice.Problem.mem_welfareMaximizers_iff.1 h).2
    (damageProblem_response (x := 0) (Or.inl rfl)).mem_feasible
  norm_num [Competition.SupportingPrice.Problem.welfare,
    Competition.SupportingPrice.Problem.totalBenefit,
    Competition.SupportingPrice.Problem.aggregate, damageProblem] at hm

end MathEconLibExamples.Firm.PriceSupport
