/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential earnings and the production function

Section I, equations (1)–(3). Inputs and hours are explicit in the wage identity.

Cobb--Douglas production accounting independently of households and dynamics.
The average-product wage bill exhausts output by definition of that price; this
is not a claim about competitive marginal-product pricing or equilibrium.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

def production (α H effectiveLand : ℝ) : ℝ := H ^ α * effectiveLand ^ (1 - α)

/-- Zero land payments can be represented by paying all output to employed
labor at its average product. This is an accounting identity at that price. -/
theorem production_eq_average_wage_bill {α H R : ℝ} (hH : 0 < H) (hR : 0 < R) :
    production α H R = (R / H) ^ (1 - α) * H := by
  have hp : H ^ (1 - α) * H ^ α = H := by rw [← Real.rpow_add hH]; simp
  have hquot : H / H ^ (1 - α) = H ^ α := by
    apply (div_eq_iff (Real.rpow_pos_of_pos hH _).ne').mpr
    nlinarith [hp]
  unfold production
  rw [Real.div_rpow hR.le hH.le]
  calc
    H ^ α * R ^ (1 - α) = R ^ (1 - α) * (H / H ^ (1 - α)) := by rw [hquot]; ring
    _ = _ := by ring

/-- Positive inputs produce positive output, for any real exponent. -/
theorem production_pos {α H R : ℝ} (hH : 0 < H) (hR : 0 < R) :
    0 < production α H R :=
  mul_pos (Real.rpow_pos_of_pos hH _) (Real.rpow_pos_of_pos hR _)

/-- Simultaneous positive scaling of both inputs scales output one for one.
No restriction on the exponent is needed for this identity. -/
theorem production_homogeneous {α H R a : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (ha : 0 < a) : production α (H * a) (R * a) = a * production α H R := by
  have hp : a ^ α * a ^ (1 - α) = a := by rw [← Real.rpow_add ha]; simp
  unfold production
  rw [Real.mul_rpow hH ha.le, Real.mul_rpow hR ha.le]
  calc
    _ = (H ^ α * R ^ (1 - α)) * (a ^ α * a ^ (1 - α)) := by ring
    _ = _ := by rw [hp]; ring

/-- Scaling employed labor alone scales output by the labor factor to power α. -/
theorem production_labor_scaling {α H R ell : ℝ} (hH : 0 ≤ H) (hl : 0 ≤ ell) :
    production α (ell * H) R = ell ^ α * production α H R := by
  unfold production
  rw [Real.mul_rpow hl hH, mul_assoc]

/-- For a labor fraction strictly between zero and one and α<1, production
exceeds that fraction of potential output, the bill at a fixed potential-input
average wage. This is an accounting comparison, not an equilibrium theorem. -/
theorem production_labor_exceeds_linear {α H R ell : ℝ}
    (hH : 0 < H) (hR : 0 < R) (hl0 : 0 < ell) (hl1 : ell < 1) (hα : α < 1) :
    ell * production α H R < production α (ell * H) R := by
  have hp : ell < ell ^ α := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hl0 hl1 hα
  rw [production_labor_scaling hH.le hl0.le]
  exact mul_lt_mul_of_pos_right hp (production_pos hH hR)

end MathEconLibExamples.Macroeconomics.GalorWeil
end
