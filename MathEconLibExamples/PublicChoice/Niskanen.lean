/-
Copyright (c) 2026 Asem Abdelfattah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asem Abdelfattah
-/
module

public import MathEconLib.PublicChoice.Niskanen

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A bureau that leaves more surplus than a monopoly

Figure 5 of Niskanen (1968, p. 302) sets `a = 200` and `b = 1`, and varies the factor supply price
so that a competitive industry would always produce `100`. This example takes the point on its axis
with `c = 25` and `d = 3 / 4`. The monopoly produces `50` and the bureau `140`.

Here `b < 2 * d`, so the comparison goes against the article's claim that substituting a bureau for
a monopoly reduces aggregate surplus (p. 298). The bureau leaves a surplus of `7350` and the
monopoly `6562.5`.

## References

William A. Niskanen (1968), *The Peculiar Economics of Bureaucracy*, *American Economic Review*
**58**(2), 293–305. <https://www.jstor.org/stable/1831817>
-/

public section

namespace MathEconLibExamples.PublicChoice.Niskanen

open MathEconLib.PublicChoice.Niskanen

/-- The monopoly produces `50`. -/
theorem figure5_mem_monopolyOutputs : (50 : ℝ) ∈ monopolyOutputs 200 1 25 (3 / 4) :=
  (mem_monopolyOutputs_iff (by norm_num) (by norm_num)).2 (by norm_num)

/-- The bureau produces `140`. -/
theorem figure5_mem_budgetMaximizers :
    (140 : ℝ) ∈ budgetMaximizers (totalValue 200 1) (outlay 25 (3 / 4)) :=
  (mem_budgetMaximizers_linear_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num)

/-- The monopoly leaves less total surplus than the bureau. The general comparison rules out both
the opposite ranking and equality, because `b < 2 * d`. -/
theorem figure5_monopoly_surplus_lt_bureau :
    surplus 200 1 25 (3 / 4) 50 < surplus 200 1 25 (3 / 4) 140 := by
  have hlt := bureau_surplus_lt_monopoly_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) figure5_mem_monopolyOutputs figure5_mem_budgetMaximizers
  have heq := bureau_surplus_eq_monopoly_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) figure5_mem_monopolyOutputs figure5_mem_budgetMaximizers
  exact lt_of_le_of_ne (not_lt.1 (mt hlt.1 (by norm_num))) (Ne.symm (mt heq.1 (by norm_num)))

/-- The two surpluses, computed directly. -/
theorem figure5_surplus_values :
    surplus 200 1 25 (3 / 4) 50 = 6562.5 ∧ surplus 200 1 25 (3 / 4) 140 = 7350 := by
  norm_num [surplus, totalValue, resourceCost]

end MathEconLibExamples.PublicChoice.Niskanen
