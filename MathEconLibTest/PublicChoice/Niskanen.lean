/-
Copyright (c) 2026 Asem Abdelfattah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asem Abdelfattah
-/
import MathEconLib

/-! Pins of the Niskanen bureau statements through the umbrella import. -/

open Set MathEconLib MathEconLib.Preferences MathEconLib.PublicChoice.Niskanen

namespace MathEconLibTest.PublicChoice.Niskanen

/-! ## Definitions -/

example (V C : ℝ → ℝ) :
    budgetMaximizers V C =
      Choice.maximizers (Preference.ofUtility V) {q | 0 ≤ q ∧ C q ≤ V q} :=
  rfl

example (a b c d : ℝ) :
    monopolyOutputs a b c d =
      Choice.maximizers
        (Preference.ofUtility fun q ↦ (a - b * q) * q - (c * q + d * q ^ 2)) (Ici 0) :=
  rfl

example (c d q : ℝ) : resourceCost c d q = c * q + d * q ^ 2 / 2 :=
  rfl

example (a b c d q : ℝ) :
    surplus a b c d q = (a * q - b * q ^ 2 / 2) - (c * q + d * q ^ 2 / 2) :=
  rfl

/-! ## Main statements -/

example {a b c d q : ℝ} (hbd : 0 < b + d) (hca : c < a) :
    q ∈ monopolyOutputs a b c d ↔ q = (a - c) / (2 * (b + d)) :=
  mem_monopolyOutputs_iff hbd hca

example {a b c d q : ℝ} (hb : 0 < b) (hb2d : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c) :
    q ∈ budgetMaximizers (totalValue a b) (outlay c d) ↔ q = 2 * (a - c) / (b + 2 * d) :=
  mem_budgetMaximizers_linear_iff hb hb2d hca hbind

example {a b c d qm qn : ℝ} (hb : 0 < b) (hb2d : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c) (hm : qm ∈ monopolyOutputs a b c d)
    (hn : qn ∈ budgetMaximizers (totalValue a b) (outlay c d)) :
    surplus a b c d qn < surplus a b c d qm ↔ 2 * d < b :=
  bureau_surplus_lt_monopoly_iff hb hb2d hca hbind hm hn

example {a b c d qm qn : ℝ} (hb : 0 < b) (hb2d : 0 < b + 2 * d) (hca : c < a)
    (hbind : a * (b - 2 * d) ≤ 2 * b * c) (hm : qm ∈ monopolyOutputs a b c d)
    (hn : qn ∈ budgetMaximizers (totalValue a b) (outlay c d)) :
    surplus a b c d qn = surplus a b c d qm ↔ 2 * d = b :=
  bureau_surplus_eq_monopoly_iff hb hb2d hca hbind hm hn

#print axioms bureau_surplus_lt_monopoly_iff
#print axioms bureau_surplus_eq_monopoly_iff

end MathEconLibTest.PublicChoice.Niskanen
