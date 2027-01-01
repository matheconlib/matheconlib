/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples

/-! Regression pins for the canonical worked clients through the examples umbrella. -/

set_option linter.privateModule false

-- These named checks are private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Firm.PriceSupportExamples

open MathEconLib.Firm MathEconLibExamples.Firm.PriceSupport

theorem nonconvex_menu (i : ℕ) : ¬ Convex ℝ (technology i) := technology_not_convex i

theorem normalized_price :
    ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q (1, 0) = 1 ∧
      ∀ i, inaction i ∈ profitMaximizers q.toLinearMap (technology i) :=
  exists_normalized_common_price

open scoped Pointwise in
theorem finite_aggregation (n : ℕ) :
    ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q (1, 0) = 1 ∧
      0 ∈ profitMaximizers q.toLinearMap (∑ i : Fin n, technology i.val) :=
  finite_industry_inaction n

theorem nonzero_price :
    ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q ≠ 0 ∧
      ∀ i, inaction i ∈ profitMaximizers q.toLinearMap (technology i) :=
  exists_nonzero_common_price

theorem normalized_obstruction :
    ¬ ∃ q : (ℝ × ℝ) →L[ℝ] ℝ, q (-1, 1) = 1 ∧
      ∀ i, inaction i ∈ profitMaximizers q.toLinearMap (technology i) :=
  not_exists_transformation_normalized_price

theorem covered_welfare :
    (fun _ : Unit ↦ (0 : ℝ)) ∈ damageProblem.welfareMaximizers :=
  damageProblem_zero_optimal

theorem empty_domain_certificate :
    ((0, 1) : ℝ × ℝ) ∉ (PointedCone.hull ℝ
      (damageProblem.priceComparisons (fun _ ↦ 1) ∅)).closure :=
  damageProblem_empty_domain_criterion

theorem empty_domain_inefficiency :
    (fun _ : Unit ↦ (1 : ℝ)) ∉ damageProblem.welfareMaximizers :=
  damageProblem_one_not_optimal

end MathEconLibTest.Firm.PriceSupportExamples
