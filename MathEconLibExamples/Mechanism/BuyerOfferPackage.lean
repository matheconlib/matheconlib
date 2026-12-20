/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib.ForMathlib.Uniform
public import MathEconLib.Mechanism.BilateralTrade.GainsFromTrade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A fixed package and a buyer's choice of two-good trades

A buyer values each of two goods at 2. The seller's cost vector is equally likely to be
`(0, 3)` or `(4, 0)`. Selling both units as one package gives a scalar value of 4 and two
possible total costs. The first-best gain for this package is 1/2.

With quantities in the unit square, full information allows the parties to trade only the
zero-cost good in each state. This gives expected gains of 2. A buyer who chooses one
quantity vector and one price before observing costs can attain at most 1 in expectation.
The seller accepts the entire offer when the price covers its cost, including equality.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open MathEconLib.BilateralTrade

namespace MathEconLib.Examples.Mechanism.BuyerOfferPackage

/-- The seller privately observes one of two equally likely states. -/
def stateLaw : ProbabilityMeasure Bool :=
  (PMF.uniformFintype Bool).toMeasure.toProbabilityMeasure

private theorem integral_stateLaw (f : Bool → ℝ) :
    (∫ s, f s ∂(stateLaw : Measure Bool)) = (f true + f false) / 2 := by
  rw [stateLaw, Measure.coe_toProbabilityMeasure, PMF.integral_uniformFintype,
    Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num

/-- Total cost of the proposed quantities at unit costs `(0, 3)` or `(4, 0)`. -/
def cost (s : Bool) (q : ℝ × ℝ) : ℝ := if s then 3 * q.2 else 4 * q.1

/-- The cost law for the package containing one unit of each good. -/
def packageCostLaw : ValueDistribution :=
  ValueDistribution.ofRandomVariable stateLaw
    (fun s ↦ cost s (1, 1)) (measurable_of_finite _).aemeasurable

/-- Trading the whole package when profitable earns one unit of gains in the low-cost state. -/
theorem firstBestGains_package : firstBestGains packageCostLaw 4 = 1 / 2 := by
  rw [firstBestGains, packageCostLaw, ValueDistribution.toMeasure_ofRandomVariable]
  have hm : Measurable (fun c : ℝ ↦ max (4 - c) 0) :=
    (measurable_const.sub measurable_id).max measurable_const
  rw [integral_map (measurable_of_finite _).aemeasurable hm.aestronglyMeasurable,
    integral_stateLaw]
  norm_num [cost]

/-- The area under the package cost CDF up to the buyer's value equals the first-best gain. -/
theorem integral_packageCostLaw_cdf :
    (∫ t in (3 : ℝ)..4, cdf (packageCostLaw : Measure ℝ) t) = 1 / 2 := by
  have hlower : ∀ᵐ c ∂(packageCostLaw : Measure ℝ), 3 ≤ c := by
    rw [packageCostLaw, ValueDistribution.toMeasure_ofRandomVariable]
    apply (ae_map_iff (measurable_of_finite _).aemeasurable measurableSet_Ici).2
    apply ae_of_all
    intro s
    cases s <;> norm_num [cost]
  rw [← firstBestGains_eq_integral_cdf hlower (by norm_num : (3 : ℝ) ≤ 4),
    firstBestGains_package]

/-- Gains from trade at a given state and quantity vector. -/
def gains (s : Bool) (q : ℝ × ℝ) : ℝ := 2 * q.1 + 2 * q.2 - cost s q

/-- Trade the good with zero cost after observing the state. -/
def efficient (s : Bool) : ℝ × ℝ := if s then (1, 0) else (0, 1)

/-- The state-dependent trade maximizes gains over the whole unit square. -/
theorem isGreatest_gains (s : Bool) :
    IsGreatest (gains s '' Icc (0, 0) (1, 1)) (gains s (efficient s)) := by
  constructor
  · refine ⟨efficient s, ?_, rfl⟩
    cases s <;> norm_num [efficient, mem_Icc, Prod.le_def]
  · rintro _ ⟨⟨x, y⟩, h, rfl⟩
    simp only [mem_Icc, Prod.le_def] at h
    cases s <;> simp [gains, cost, efficient] <;> linarith

/-- Trading the zero-cost good yields two units of expected gains. -/
theorem integral_efficient_gains :
    (∫ s, gains s (efficient s) ∂(stateLaw : Measure Bool)) = 2 := by
  rw [integral_stateLaw]
  norm_num [gains, cost, efficient]

/-- Expected gains when the buyer names one quantity vector and one price before seeing costs. -/
def offerGains (q : ℝ × ℝ) (p : ℝ) : ℝ :=
  ∫ s, (if cost s q ≤ p then gains s q else 0) ∂(stateLaw : Measure Bool)

/-- A price of 3 for the entire package attains the fixed-package benchmark. -/
theorem offerGains_package : offerGains (1, 1) 3 = firstBestGains packageCostLaw 4 := by
  rw [firstBestGains_package, offerGains, integral_stateLaw]
  norm_num [gains, cost]

/-- Every such offer achieves at most half the expected gains of the efficient trade. -/
theorem offerGains_le_half (q : ℝ × ℝ) (hq : q ∈ Icc (0, 0) (1, 1)) (p : ℝ) :
    offerGains q p ≤ (∫ s, gains s (efficient s) ∂(stateLaw : Measure Bool)) / 2 := by
  rw [integral_efficient_gains, offerGains, integral_stateLaw]
  simp only [mem_Icc, Prod.le_def] at hq
  simp [gains, cost]
  split_ifs <;> linarith

/-- The bound is attained by offering zero for the first good alone. -/
theorem offerGains_firstGood : offerGains (1, 0) 0 = 1 := by
  rw [offerGains, integral_stateLaw]
  norm_num [gains, cost]

end MathEconLib.Examples.Mechanism.BuyerOfferPackage
