/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.Annuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Annuitizing half of wealth 100 at even survival odds

Wealth `100`, first-period consumption `50`, interest factor `1` and survival probability `1/2`.
Bonds give second-period consumption `50`; a fair annuity pays `2` per unit to survivors and gives
`100`. With log utility of consumption and no bequest motive, the annuity raises expected utility
by `β / 2 * log 2`. If instead consumption in the second period gives no extra utility and the
bequest is valued linearly, the bond is better by `β / 2 * 50`.
-/

@[expose] public section

namespace MathEconLib.Examples.Decision.Annuity

open MathEconLib.Decision.Annuity

theorem annuityPayout_half : annuityPayout 1 (1 / 2) = 2 := by
  norm_num [annuityPayout]

/-- Log utility, no bequest motive: the annuity gains `β / 2 * log 2`. -/
theorem annuityUtility_log (β : ℝ) :
    annuityUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 =
      bondUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 + β / 2 * Real.log 2 := by
  unfold annuityUtility bondUtility expectedUtility annuityPayout
  rw [show (1 : ℝ) / (1 / 2) * (100 - 50) = 2 * 50 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  norm_num
  ring

/-- Log utility is covered by the strict theorem via `Real.strictMonoOn_log`. -/
theorem bondUtility_lt_annuityUtility_log {β : ℝ} (hβ : 0 < β) :
    bondUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 <
      annuityUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 :=
  bondUtility_lt_annuityUtility Real.log Real.log 0 Real.strictMonoOn_log hβ
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Linear bequest value, no value of extra consumption: the bond gains `β / 2 * 50`. -/
theorem bondUtility_bequest (β : ℝ) :
    bondUtility Real.log (fun _ => 0) id β (1 / 2) 1 100 50 =
      annuityUtility Real.log (fun _ => 0) id β (1 / 2) 1 100 50 + β / 2 * 50 := by
  unfold annuityUtility bondUtility expectedUtility
  norm_num
  ring

end MathEconLib.Examples.Decision.Annuity
