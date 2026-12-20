/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLibExamples

/-! Regression checks of the three-bracket example, imported through the examples umbrella. -/

public section

namespace MathEconLibTest.Taxation.BracketsExamples

open MathEconLib.Taxation MathEconLibExamples.Taxation.Brackets

theorem threeBrackets_tax_zero_pin : threeBrackets.tax 0 = 0 :=
  threeBrackets_tax_zero

theorem threeBrackets_tax_sub_tax_middle_pin {x y : ℝ} (h1 : 1 ≤ x) (hxy : x ≤ y)
    (h3 : y ≤ 3) : threeBrackets.tax y - threeBrackets.tax x = 1 / 5 * (y - x) :=
  threeBrackets_tax_sub_tax_middle h1 hxy h3

theorem threeBrackets_threshold_pin :
    threeBrackets.tax 3 - threeBrackets.tax 2 = 1 / 5 ∧
      threeBrackets.tax 4 - threeBrackets.tax 3 = 2 / 5 :=
  threeBrackets_threshold_increments

theorem threeBrackets_hasDerivAt_two_pin : HasDerivAt threeBrackets.tax (1 / 5) 2 :=
  threeBrackets_hasDerivAt_two

theorem threeBrackets_hasDerivWithinAt_Iic_three_pin :
    HasDerivWithinAt threeBrackets.tax (1 / 5) (Set.Iic 3) 3 :=
  threeBrackets_hasDerivWithinAt_Iic_three

theorem threeBrackets_hasDerivWithinAt_Ici_three_pin :
    HasDerivWithinAt threeBrackets.tax (2 / 5) (Set.Ici 3) 3 :=
  threeBrackets_hasDerivWithinAt_Ici_three

theorem equalRateBrackets_hasDerivAt_three_pin :
    HasDerivAt equalRateBrackets.tax (1 / 5) 3 :=
  equalRateBrackets_hasDerivAt_three

theorem threeBrackets_averageRate_three_le_pin : averageRate threeBrackets.tax 3 ≤ 2 / 5 :=
  threeBrackets_averageRate_three_le

theorem threeBrackets_equal_split_pin :
    2 * threeBrackets.tax ((1 / 2 + 7 / 2) / 2) <
      threeBrackets.tax (1 / 2) + threeBrackets.tax (7 / 2) :=
  threeBrackets_equal_split_lt

theorem threeBrackets_joint_pin :
    threeBrackets.tax (1 / 2) + threeBrackets.tax (7 / 2) < threeBrackets.tax (1 / 2 + 7 / 2) :=
  threeBrackets_split_lt_joint

theorem threeBrackets_splitting_pin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * threeBrackets.tax ((a + b) / 2) ≤ threeBrackets.tax a + threeBrackets.tax b ∧
      threeBrackets.tax a + threeBrackets.tax b ≤ threeBrackets.tax (a + b) :=
  threeBrackets_splitting ha hb

theorem threeBrackets_netIncome_pin : StrictMono (netIncome threeBrackets.tax) :=
  strictMono_netIncome_threeBrackets

theorem flatBrackets_tax_add_pin (a b : ℝ) :
    flatBrackets.tax a + flatBrackets.tax b = flatBrackets.tax (a + b) :=
  flatBrackets_tax_add a b

#print axioms threeBrackets_splitting

end MathEconLibTest.Taxation.BracketsExamples

end
