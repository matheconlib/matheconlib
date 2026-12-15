/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Threshold
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Human capital and optimal schooling

In a family of human-capital functions, changing the intercept preserves the
derivative signs but can remove the schooling threshold. At intercept one and
equal time-cost parameters, the explicit schooling policy is a global optimum.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Parent
open Set

/-- A smooth family on the nonnegative quadrant. C=2 refutes the claimed crossing;
C=1 has the threshold and strict concavity required by the repaired model. -/
def humanCapital (C e g : ℝ) : ℝ := C - (1 + g) / ((3 + g) * (1 + e))
def humanCapitalE (e g : ℝ) : ℝ := (1 + g) / ((3 + g) * (1 + e) ^ 2)
def humanCapitalEE (e g : ℝ) : ℝ := -2 * (1 + g) / ((3 + g) * (1 + e) ^ 3)
def humanCapitalG (e g : ℝ) : ℝ := -2 / ((3 + g) ^ 2 * (1 + e))
def humanCapitalGG (e g : ℝ) : ℝ := 4 / ((3 + g) ^ 3 * (1 + e))
def humanCapitalEG (e g : ℝ) : ℝ := 2 / ((3 + g) ^ 2 * (1 + e) ^ 2)

theorem humanCapital_deriv_e (C : ℝ) {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    HasDerivAt (fun x => humanCapital C x g) (humanCapitalE e g) e := by
  have h1 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + g ≠ 0 := by linarith
  convert (hasDerivAt_const e C).sub
    ((hasDerivAt_const e (1 + g)).div
      (((hasDerivAt_const e 1).add (hasDerivAt_id e)).const_mul (3 + g))
      (mul_ne_zero h3 h1)) using 1 <;>
    dsimp [humanCapital, humanCapitalE] <;> first | rfl | (field_simp; ring)

theorem humanCapital_deriv_ee {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    HasDerivAt (fun x => humanCapitalE x g) (humanCapitalEE e g) e := by
  have h1 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + g ≠ 0 := by linarith
  convert (hasDerivAt_const e (1 + g)).div
    ((((hasDerivAt_const e 1).add (hasDerivAt_id e)).pow 2).const_mul (3 + g))
    (mul_ne_zero h3 (pow_ne_zero 2 h1)) using 1 <;>
    dsimp [humanCapitalE, humanCapitalEE] <;> first | rfl | (field_simp; ring)

theorem humanCapital_deriv_g (C : ℝ) {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    HasDerivAt (humanCapital C e) (humanCapitalG e g) g := by
  have h1 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + g ≠ 0 := by linarith
  convert (hasDerivAt_const g C).sub
    (((hasDerivAt_const g 1).add (hasDerivAt_id g)).div
      (((hasDerivAt_const g 3).add (hasDerivAt_id g)).mul_const (1 + e))
      (mul_ne_zero h3 h1)) using 1 <;>
    dsimp [humanCapital, humanCapitalG] <;> first | rfl | (field_simp; ring)

theorem humanCapital_deriv_gg {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    HasDerivAt (humanCapitalG e) (humanCapitalGG e g) g := by
  have h1 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + g ≠ 0 := by linarith
  convert (hasDerivAt_const g (-2 : ℝ)).div
    ((((hasDerivAt_const g 3).add (hasDerivAt_id g)).pow 2).mul_const (1 + e))
    (mul_ne_zero (pow_ne_zero 2 h3) h1) using 1 <;>
    dsimp [humanCapitalG, humanCapitalGG] <;> first | rfl | (field_simp; ring)

theorem humanCapital_deriv_eg {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    HasDerivAt (humanCapitalE e) (humanCapitalEG e g) g := by
  have h1 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + g ≠ 0 := by linarith
  convert ((hasDerivAt_const g 1).add (hasDerivAt_id g)).div
    (((hasDerivAt_const g 3).add (hasDerivAt_id g)).mul_const ((1 + e) ^ 2))
    (mul_ne_zero h3 (pow_ne_zero 2 h1)) using 1 <;>
    dsimp [humanCapitalE, humanCapitalEG] <;> first | rfl | (field_simp; ring)

theorem humanCapital_original_signs {C e g : ℝ} (hC : 1 ≤ C) (he : 0 ≤ e) (hg : 0 ≤ g) :
    0 < humanCapital C e g ∧ 0 < humanCapitalE e g ∧ humanCapitalEE e g < 0 ∧
      humanCapitalG e g < 0 ∧ 0 < humanCapitalGG e g ∧ 0 < humanCapitalEG e g := by
  have h1 : 0 < 1 + e := by positivity
  have h3 : 0 < 3 + g := by positivity
  have ha : (1 + g) / ((3 + g) * (1 + e)) < 1 := by
    apply (div_lt_one (mul_pos h3 h1)).2
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [humanCapital]; linarith
  · unfold humanCapitalE; positivity
  · unfold humanCapitalEE
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  · unfold humanCapitalG
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · unfold humanCapitalGG; positivity
  · unfold humanCapitalEG; positivity

/-- A convenient exact expression for equation (9), with both time costs equal to one. -/
theorem humanCapital_FOC {C e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    educationFOC (humanCapital C) humanCapitalE 1 1 e g =
      2 * (1 + g) / ((3 + g) * (1 + e)) - C := by
  have h1 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + g ≠ 0 := by linarith
  unfold educationFOC humanCapital humanCapitalE
  field_simp
  ring

/-- All six derivative/level signs hold, and A1 holds, but no threshold exists. -/
theorem no_crossing_counterexample {g : ℝ} (hg : 0 ≤ g) :
    educationFOC (humanCapital 2) humanCapitalE 1 1 0 g < 0 := by
  rw [humanCapital_FOC (by norm_num) hg]
  simp only [add_zero, mul_one]
  have h3 : 0 < 3 + g := by positivity
  have : 2 * (1 + g) / (3 + g) < 2 := (div_lt_iff₀ h3).2 (by linarith)
  linarith

/-- The C=1 family's positive branch. -/
def schooling (g : ℝ) : ℝ := max 0 ((g - 1) / (g + 3))

theorem schooling_zero_iff {g : ℝ} (hg : 0 ≤ g) : schooling g = 0 ↔ g ≤ 1 := by
  have hp : 0 < g + 3 := by positivity
  simp only [schooling, max_eq_left_iff, div_le_iff₀ hp, zero_mul, sub_nonpos]

theorem schooling_positive_iff {g : ℝ} (hg : 0 ≤ g) : 0 < schooling g ↔ 1 < g := by
  have hp : 0 < g + 3 := by positivity
  simp only [schooling, lt_max_iff, lt_self_iff_false, false_or,
    div_pos_iff_of_pos_right hp, sub_pos]

theorem schooling_FOC {g : ℝ} (hg : 1 < g) :
    educationFOC (humanCapital 1) humanCapitalE 1 1 (schooling g) g = 0 := by
  have hgp : 0 ≤ g := by linarith
  have hp : 0 < g + 3 := by positivity
  have hs : schooling g = (g - 1) / (g + 3) :=
    max_eq_right ((div_pos (sub_pos.2 hg) hp).le)
  rw [humanCapital_FOC (by unfold schooling; positivity) hgp, hs]
  have h1 : 1 + (g - 1) / (g + 3) ≠ 0 := by positivity
  have h3 : 3 + g ≠ 0 := by linarith
  field_simp
  ring

theorem schooling_continuous : ContinuousOn schooling (Ici 0) := by
  apply continuousOn_const.sup
  apply (continuousOn_id.sub continuousOn_const).div
    (continuousOn_id.add continuousOn_const)
  intro x hx
  change x + 3 ≠ 0
  have : 0 ≤ x := hx
  linarith

theorem schooling_monotone : MonotoneOn schooling (Ici 0) := by
  intro x hx y hy hxy
  apply max_le_max_left
  apply (div_le_div_iff₀ (by have : 0 ≤ x := hx; linarith)
    (by have : 0 ≤ y := hy; linarith)).2
  nlinarith

/-- The positive branch has an actual positive derivative. -/
theorem schooling_branch_deriv {g : ℝ} (hg : 1 < g) :
    HasDerivAt (fun x : ℝ => (x - 1) / (x + 3)) (4 / (g + 3) ^ 2) g := by
  have h3 : g + 3 ≠ 0 := by linarith
  convert ((hasDerivAt_id g).sub_const 1).div
    ((hasDerivAt_id g).add_const 3) h3 using 1 <;> dsimp <;> first | rfl | (field_simp; ring)

theorem schooling_deriv {g : ℝ} (hg : 1 < g) :
    HasDerivAt schooling (4 / (g + 3) ^ 2) g := by
  apply (schooling_branch_deriv hg).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hg] with x hx
  exact max_eq_right (div_nonneg (by linarith) (by linarith))

/-- Strict concavity above the threshold, expressed as the derivative of the first derivative. -/
theorem schooling_branch_deriv_two {g : ℝ} (hg : 1 < g) :
    HasDerivAt (fun x : ℝ => 4 / (x + 3) ^ 2) (-8 / (g + 3) ^ 3) g := by
  have h3 : g + 3 ≠ 0 := by linarith
  convert (hasDerivAt_const g (4 : ℝ)).div
    (((hasDerivAt_id g).add_const 3).pow 2) (pow_ne_zero 2 h3) using 1 <;>
    dsimp <;> first | rfl | (field_simp; ring)

theorem schooling_deriv_two {g : ℝ} (hg : 1 < g) :
    HasDerivAt (deriv schooling) (-8 / (g + 3) ^ 3) g := by
  apply (schooling_branch_deriv_two hg).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hg] with x hx
  exact (schooling_deriv hx).deriv

theorem schooling_branch_derivative_signs {g : ℝ} (hg : 1 < g) :
    0 < 4 / (g + 3) ^ 2 ∧ -8 / (g + 3) ^ 3 < 0 := by
  have h3 : 0 < g + 3 := by linarith
  constructor
  · positivity
  · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

/-- The effective human-capital/technology product rises despite erosion.
This is the squared output factor when alpha=1/2, holding population and prior technology fixed. -/
theorem effective_capital_deriv {C e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    HasDerivAt (fun x => humanCapital C e x * (1 + x))
      (C - (g + 1) * (g + 5) / ((g + 3) ^ 2 * (1 + e))) g := by
  have h1 : 1 + e ≠ 0 := by linarith
  have h3 : 3 + g ≠ 0 := by linarith
  convert (humanCapital_deriv_g C he hg).mul
    ((hasDerivAt_const g 1).add (hasDerivAt_id g)) using 1 <;>
    dsimp [humanCapital, humanCapitalG] <;> first | rfl | (field_simp; ring)

theorem effective_capital_deriv_positive {C e g : ℝ}
    (hC : 1 ≤ C) (he : 0 ≤ e) (hg : 0 ≤ g) :
    0 < C - (g + 1) * (g + 5) / ((g + 3) ^ 2 * (1 + e)) := by
  have hden : 0 < (g + 3) ^ 2 * (1 + e) := by positivity
  have hr : (g + 1) * (g + 5) / ((g + 3) ^ 2 * (1 + e)) < 1 := by
    apply (div_lt_one hden).2
    have hs : 0 ≤ (g + 3) ^ 2 * e := mul_nonneg (sq_nonneg _) he
    nlinarith
  linarith

/-- Algebraic global certificate in the corner regime. -/
theorem ratio_corner_optimum {a e : ℝ} (he : 0 ≤ e) (ha : 2 * a ≤ 1) :
    (1 - a / (1 + e)) / (1 + e) ≤ 1 - a := by
  have hz : 1 + e ≠ 0 := by linarith
  have hid : (1 - a) - (1 - a / (1 + e)) / (1 + e) =
      e * ((1 - a) * e + 1 - 2 * a) / (1 + e) ^ 2 := by
    field_simp
    ring
  have hb : 0 ≤ (1 - a) * e + 1 - 2 * a := by
    have : 0 ≤ (1 - a) * e := mul_nonneg (by linarith) he
    linarith
  have hp : 0 ≤ e * ((1 - a) * e + 1 - 2 * a) / (1 + e) ^ 2 :=
    div_nonneg (mul_nonneg he hb) (sq_nonneg _)
  linarith

/-- A square certifies the global interior maximum. -/
theorem ratio_interior_optimum {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) :
    (1 - a / (1 + e)) / (1 + e) ≤ 1 / (4 * a) := by
  have hz : 1 + e ≠ 0 := by linarith
  have hid : 1 / (4 * a) - (1 - a / (1 + e)) / (1 + e) =
      (1 + e - 2 * a) ^ 2 / (4 * a * (1 + e) ^ 2) := by
    field_simp
    ring
  have hp : 0 ≤ (1 + e - 2 * a) ^ 2 / (4 * a * (1 + e) ^ 2) := by positivity
  linarith

/-- Global optimality, so the example is tied to the household objective rather
than merely an arbitrary solution of its first-order condition. -/
theorem schooling_global_optimum {e g : ℝ} (he : 0 ≤ e) (hg : 0 ≤ g) :
    humanCapital 1 e g / (1 + e) ≤
      humanCapital 1 (schooling g) g / (1 + schooling g) := by
  let a : ℝ := (1 + g) / (3 + g)
  have h3 : 0 < 3 + g := by positivity
  have hz : 0 < 1 + e := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hrepr : ∀ x : ℝ, humanCapital 1 x g = 1 - a / (1 + x) := by
    intro x
    dsimp [humanCapital, a]
    rw [div_div]
  rw [hrepr e, hrepr (schooling g)]
  by_cases hlow : g ≤ 1
  · have hs : schooling g = 0 := (schooling_zero_iff hg).2 hlow
    rw [hs]
    simp only [add_zero, div_one]
    apply ratio_corner_optimum he
    dsimp [a]
    have hb : (1 + g) / (3 + g) ≤ (1 : ℝ) / 2 :=
      (div_le_iff₀ h3).2 (by linarith)
    linarith
  · have hhigh : 1 < g := lt_of_not_ge hlow
    have hs : schooling g = (g - 1) / (g + 3) :=
      max_eq_right (div_nonneg (by linarith) (by linarith))
    have hopt : 1 + schooling g = 2 * a := by
      rw [hs]
      dsimp [a]
      field_simp
      ring
    rw [hopt]
    have hv : (1 - a / (2 * a)) / (2 * a) = 1 / (4 * a) := by
      field_simp
      ring
    rw [hv]
    exact ratio_interior_optimum ha he

end MathEconLibExamples.Macroeconomics.GalorWeil.Parent
