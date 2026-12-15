/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.InstabilityTheory
public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnSteady
public import MathEconLibExamples.Macroeconomics.GalorWeil.Stability
import Mathlib.Tactic.NormNum

/-!
# Conditional stability at the historical starting state

Lyapunov instability of the frozen conditional resource branch through the
historical initial state. Education, innovation and population are held at their
initial values whenever the scalar map is applied. This theorem does not assert
Lyapunov instability of the full four-dimensional system with endogenous scale.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Historical

def frozenState (x : ℝ) : State := {start with x := x}
def frozenK : ℝ := (P.h start.e start.g) ^ P.α
def frozenNeed : ℝ := P.q * (1 + start.g)
def frozenResources : ℝ → ℝ :=
  resource frozenK (1 - P.α) P.c P.γ frozenNeed

/-- The required child time and critical stability cutoff are exact rationals. -/
theorem frozen_need_value : frozenNeed = 424461 / 6910000 := by
  norm_num [frozenNeed, P, start]

theorem frozen_need_bounds : 0 < frozenNeed ∧ frozenNeed < 1 / 5 ∧ frozenNeed < P.γ := by
  rw [frozen_need_value]
  norm_num [P]

theorem frozen_income (x : ℝ) :
    z P (frozenState x) = frozenK * x ^ (1 - P.α) := rfl

theorem frozen_need (x : ℝ) : need P (frozenState x) = frozenNeed := by
  norm_num [need, cost, school, rate, frozenState, frozenNeed, P, Return.E, G, start]

/-- One actual economic transition from the frozen branch has the stated
scalar resource component. Subsequent scalar iterations reset the other
coordinates; they are not iterations of the joint economic transition. -/
theorem frozen_resource_dynamics {x : ℝ} (hv : viable P (frozenState x)) :
    (step P (frozenState x)).x = frozenResources x := by
  rw [resource_eq regular hv, frozen_need]
  rfl

private lemma frozenK_pos : 0 < frozenK :=
  Real.rpow_pos_of_pos (regular.2.2.2.2.2.2.2.1 _ _
    start_properties.1.1 start_properties.1.2.1) _

private lemma frozen_slack :
    1 - P.c / (frozenK * start.x ^ (1 - P.α)) = frozenNeed := by
  have hz : frozenK * start.x ^ (1 - P.α) = z P start := rfl
  rw [hz, start_income, frozen_need_value]
  norm_num [P]

/-- The conditional resource multiplier is strictly below minus one. -/
theorem frozen_multiplier :
    multiplier (1 - P.α) frozenNeed = -5636617 / 848922 ∧
    multiplier (1 - P.α) frozenNeed < -1 := by
  rw [frozen_need_value]
  norm_num [multiplier, P]

/-- A fixed point and its actual scalar derivative, rather than just a
formal inequality for a candidate multiplier. -/
theorem frozen_fixed_derivative :
    frozenResources start.x = start.x ∧
    HasDerivAt frozenResources (-5636617 / 848922) start.x := by
  have hd := resource_derivative frozenK_pos start_properties.1.2.2.1
    frozen_need_bounds.1 frozen_need_bounds.2.2 frozen_slack
  rw [frozen_multiplier.1] at hd
  exact hd

/-- Arbitrarily small nonzero perturbations of initial resources eventually
leave one fixed neighborhood under the frozen scalar branch. -/
theorem frozen_lyapunov_unstable :
    ∃ ε > 0, ∀ δ > 0, ∃ y,
      0 < |y - start.x| ∧ |y - start.x| < δ ∧
      ∃ n : ℕ, ε ≤ |frozenResources^[n] y - start.x| := by
  apply resource_lyapunov_unstable frozenK_pos start_properties.1.2.2.1
    (by norm_num [P]) frozen_need_bounds.1 (by norm_num [P])
    frozen_need_bounds.2.2 frozen_slack
  simpa only [P] using
    (show frozenNeed < ((1 - (1 / 2:ℝ)) / (2 + (1 - 1 / 2))) by
      norm_num at ⊢
      exact frozen_need_bounds.2.1)

end MathEconLibExamples.Macroeconomics.GalorWeil.Historical
end
