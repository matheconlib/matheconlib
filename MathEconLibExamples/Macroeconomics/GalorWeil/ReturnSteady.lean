/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Composition
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnTechnology
public import MathEconLibExamples.Macroeconomics.GalorWeil.Saturation
public import MathEconLibExamples.Macroeconomics.GalorWeil.Technology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A conditional Malthusian starting state

A historical initial condition on the exact conditional Malthusian
steady-state locus. Conditional stationarity holds population fixed in the
innovation equation. Population can change along the actual path.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical

def G (e L : ℝ) := 6 * L / (13 / 2 + L) + 42 * e / (1 + e)
def P : Model := ⟨1 / 2, 3 / 4, 1, 453 / 10000, 453 / 10000, Return.H, Return.E, G⟩
def start : State := ⟨0, 246 / 691, 80121450000000 / 42062216120521, 41 / 100⟩

theorem regular : P.Regular := by
  refine ⟨by norm_num [P], by norm_num [P],
    by norm_num [P], by norm_num [P], by norm_num [P],
    by norm_num [P], by norm_num [P],
    fun _ _ he hg => Return.hpos he hg, fun _ _ => le_max_left _ _, ?_⟩
  intro e L he hL
  change 0 ≤ G e L
  unfold G
  positivity

theorem income_sq {s : State} (he : 0 ≤ s.e) (hg : 0 ≤ s.g) (hx : 0 < s.x) :
    0 < z P s ∧ (z P s) ^ 2 = Return.H s.e s.g * s.x := by
  have hh := Return.hpos he hg
  change 0 < Return.H s.e s.g ^ (1 / 2:ℝ) * s.x ^ (1 - 1 / 2:ℝ) ∧
    (Return.H s.e s.g ^ (1 / 2:ℝ) * s.x ^ (1 - 1 / 2:ℝ)) ^ 2 = _
  rw [show (1 - 1 / 2:ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact ⟨mul_pos (Real.sqrt_pos.2 hh) (Real.sqrt_pos.2 hx),
    by rw [mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt hx.le]⟩

theorem start_income : z P start = 6910000 / 6485539 := by
  obtain ⟨hp, hs⟩ := income_sq (s:=start) (by norm_num [start])
    (by norm_num [start]) (by norm_num [start])
  have hh : Return.H start.e start.g * start.x = (6910000 / 6485539:ℝ) ^ 2 := by
    norm_num [Return.H, start]
  rw [hh] at hs
  nlinarith

/-- Exact rational certificates for the economically defined initial state. -/
theorem start_definition :
    start.e = 0 ∧ start.L = 41 / 100 ∧ start.g = G 0 start.L ∧
    z P start = 1 / (1 - P.q * (1 + start.g)) ∧
    start.x = (z P start) ^ 2 * (3 + start.g) / 2 := by
  rw [start_income]
  norm_num [start, G, P]

theorem start_properties : viable P start ∧ start.e = 0 ∧
    start.e = P.E start.g ∧ z P start < frontier P ∧
    school P start = 0 ∧ births P start = 937 / 691 := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · unfold viable
    rw [start_income]
    norm_num [start, P]
  · norm_num [start, P, Return.E]
  · rw [start_income]
    norm_num [frontier, P]
  · norm_num [school, rate, P, G, Return.E, start]
  · unfold births
    rw [start_income]
    norm_num [school, rate, cost, time, P, G, Return.E, start]

/-- The initial education, innovation and resources satisfy exact conditional
stationarity. Population remains endogenous and grows at this initial state. -/
theorem start_conditionalFixed : conditionalFixed P start := by
  unfold conditionalFixed step
  rw [start_properties.2.2.2.2.1, start_properties.2.2.2.2.2]
  norm_num [rate, P, G, start]

/-- Household fertility and schooling solve the joint global family choice
problem at every viable state, for every positive external child wage. -/
theorem optimal_family {s : State} {w : ℝ} (hv : viable P s) (hw : 0 < w) :
    P.family.IsChoice (z P s) w (fun e => P.h e (rate P s)) (births P s) (school P s) := by
  apply Model.family_choice regular hv hw
  refine ⟨le_max_left _ _, ?_⟩
  intro a ha
  have hg : 0 ≤ rate P s := regular.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hc (v e : ℝ) :
      v / Parent.childCost P.family.q P.family.u e = (10000 / 453) * (v / (1 + e)) := by
    change v / (453 / 10000 + 453 / 10000 * e) = _
    rw [show (453:ℝ) / 10000 + 453 / 10000 * e=453 * (1 + e) / 10000 by ring,
      div_div_eq_mul_div]
    rw [div_mul_eq_div_div]
    ring
  rw [hc, hc]
  exact mul_le_mul_of_nonneg_left (Parent.schooling_global_optimum ha hg) (by norm_num)

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Innovation
open Set

lemma historical_e_increasing (L : ℝ) :
    StrictMonoOn (fun e => Historical.G e L) (Ici 0) :=
  strict_increasing (6 * L / (13 / 2 + L)) (by norm_num) (by norm_num)

private lemma historical_L_eq (e : ℝ) :
    Historical.G e = sat (42 * e / (1 + e)) 6 (13 / 2) := by
  funext x
  unfold Historical.G sat
  ring

lemma historical_L_increasing (e : ℝ) : StrictMonoOn (Historical.G e) (Ici 0) := by
  rw [historical_L_eq]
  exact strict_increasing (42 * e / (1 + e)) (by norm_num) (by norm_num)

lemma historical_e_derivatives {e : ℝ} (he : 0 ≤ e) (L : ℝ) :
    HasDerivAt (fun x => Historical.G x L) (first 42 1 e) e ∧
    0 < first 42 1 e ∧ second 42 1 e < 0 := by
  exact ⟨first_derivative (6 * L / (13 / 2 + L)) 42 (by norm_num) he,
    signs (by norm_num) (by norm_num) he⟩

lemma historical_L_derivatives {L : ℝ} (hL : 0 ≤ L) (e : ℝ) :
    HasDerivAt (Historical.G e) (first 6 (13 / 2) L) L ∧
    0 < first 6 (13 / 2) L ∧ second 6 (13 / 2) L < 0 := by
  refine ⟨?_, signs (by norm_num) (by norm_num) hL⟩
  rw [historical_L_eq]
  exact first_derivative (42 * e / (1 + e)) 6 (b:=13 / 2) (by norm_num) hL

lemma historical_e_concave (L : ℝ) :
    StrictConcaveOn ℝ (Ici 0) (fun e => Historical.G e L) :=
  strict_concavity (6 * L / (13 / 2 + L)) (by norm_num) (by norm_num)

lemma historical_L_concave (e : ℝ) :
    StrictConcaveOn ℝ (Ici 0) (Historical.G e) := by
  rw [historical_L_eq]
  exact strict_concavity (42 * e / (1 + e)) (a:=6) (b:=13 / 2) (by norm_num) (by norm_num)

end MathEconLibExamples.Macroeconomics.GalorWeil.Innovation
end
