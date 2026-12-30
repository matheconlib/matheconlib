/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.SingleParameter.BeckerCrime
public import MathEconLib.Choice.Maximizers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enforcement choice with wrongful convictions

Extend Bo Cowgill's `BeckerCrime` example (Becker 1968, *Crime and Punishment*,
§II.B.3, https://doi.org/10.1086/259394) by allowing lawful people to be fined.
The same monetary fine applies to both actions. Conditional conviction rates are
exogenous. Subtracting the lawful payoff preserves the choice, including ties.
The difference in probabilities is a signed incentive coefficient.

The planner counts constant net harm per offense, additional harm per wrongful
conviction and resource cost, all per capita. Fines transfer. Private gains
affect behavior but are not separately added to welfare. This is a reduced-form
loss specification. Interpret the weights as nonnegative, though the comparison
identities and revealed preference argument work for any real weights.
-/

@[expose] public section

open MathEconLib MathEconLib.Preferences Set

namespace MathEconLibExamples.SingleParameter

/-- A policy with conditional conviction rates and per-capita resource cost. -/
structure ConvictionPolicy where
  /-- Probability of conviction given an offense. -/
  guilty : ℝ
  /-- Probability of conviction given abstention. -/
  error : ℝ
  /-- Monetary fine on conviction. -/
  fine : ℝ
  /-- Resource cost of enforcement. -/
  cost : ℝ
  guilty_mem : guilty ∈ Icc (0 : ℝ) 1
  error_mem : error ∈ Icc (0 : ℝ) 1
  fine_nonneg : 0 ≤ fine
  cost_nonneg : 0 ≤ cost

namespace ConvictionPolicy

variable (D : ValueDistribution) (h w : ℝ) (P Q : ConvictionPolicy)

/-- Offending is weakly preferred exactly when the normalized Becker rule commits. -/
theorem commit_iff (l u v : ℝ) :
    (crimeProblem l u (P.guilty - P.error) P.fine).strategy v = .commit ↔
      -(P.error * P.fine) ≤ v - P.guilty * P.fine := by
  rw [crimeProblem_strategy_commit_iff, sub_mul]
  constructor <;> intro he <;> linarith

/-- Fraction offending, including types indifferent between the actions. -/
noncomputable def offenses : ℝ := D.probAtLeast ((P.guilty - P.error) * P.fine)

/-- The normalized single-parameter example implements the population response. -/
theorem expectedAllocation_eq (l u : ℝ) :
    D.expectedAllocation (crimeProblem l u (P.guilty - P.error) P.fine) =
      offenses D P :=
  crimeProblem_expectedAllocation_eq_probAtLeast _ _ _ _ _

/-- With no wrongful convictions the original Becker offense rate is recovered. -/
theorem offenses_of_error_eq_zero (he : P.error = 0) (l u : ℝ) :
    offenses D P = D.expectedAllocation (crimeProblem l u P.guilty P.fine) := by
  rw [crimeProblem_expectedAllocation_eq_probAtLeast, offenses, he, sub_zero]

/-- Wrongful convictions per capita account for the endogenous lawful share. -/
noncomputable def wrongful : ℝ := P.error * (1 - offenses D P)

/-- Negative total social loss per capita. -/
noncomputable def welfare : ℝ := -(h * offenses D P + w * wrongful D P + P.cost)

/-- The exact compensation test for moving from P to Q. -/
theorem welfare_le_iff :
    welfare D h w P ≤ welfare D h w Q ↔
      w * (wrongful D Q - wrongful D P) + (Q.cost - P.cost) ≤
        h * (offenses D P - offenses D Q) := by
  unfold welfare
  constructor <;> intro he <;> linarith

/-- Holding the conditional error rate fixed, each deterred offense exposes
one additional lawful person to the risk of wrongful conviction. -/
theorem welfare_change_of_equal_error (he : Q.error = P.error) :
    welfare D h w Q - welfare D h w P =
      (h - w * P.error) * (offenses D P - offenses D Q) - (Q.cost - P.cost) := by
  unfold welfare wrongful
  rw [he]
  ring

/-- With equal resource costs and error probabilities, a strict reduction
in offenses improves welfare exactly below the error-harm threshold. -/
theorem welfare_lt_iff_of_fewer_offenses (he : Q.error = P.error) (hc : Q.cost = P.cost)
    (hr : offenses D Q < offenses D P) :
    welfare D h w P < welfare D h w Q ↔ w * P.error < h := by
  rw [← sub_pos, welfare_change_of_equal_error D h w P Q he, hc, sub_self, sub_zero,
    mul_pos_iff_of_pos_right (sub_pos.mpr hr), sub_pos]

variable {D h w P Q} {S : Set ConvictionPolicy}

/-- Finite nonempty policy menus admit welfare maximizers, including ties. -/
theorem exists_optimal (D : ValueDistribution) (h w : ℝ) (hs : S.Finite) (hne : S.Nonempty) :
    (Choice.maximizers (Preference.ofUtility (welfare D h w)) S).Nonempty :=
  Choice.maximizers_nonempty_of_finite (CompletePreference.ofUtility (welfare D h w)) hs hne

/-- A policy is optimal exactly when no feasible switch saves more offense
harm than its incremental wrongful harm and resource cost. -/
theorem optimal_iff :
    P ∈ Choice.maximizers (Preference.ofUtility (welfare D h w)) S ↔
      P ∈ S ∧ ∀ Q ∈ S, w * (wrongful D P - wrongful D Q) + (P.cost - Q.cost) ≤
        h * (offenses D Q - offenses D P) := by
  change (P ∈ S ∧ ∀ Q ∈ S, welfare D h w Q ≤ welfare D h w P) ↔ _
  simp only [welfare_le_iff]

/-- Increasing the penalty on wrongful convictions weakly lowers their actual
incidence across any two optima on the same menu, even if the optima are tied. -/
theorem wrongful_le_of_optimal {w' : ℝ} (hw : w < w')
    (hp : P ∈ Choice.maximizers (Preference.ofUtility (welfare D h w)) S)
    (hq : Q ∈ Choice.maximizers (Preference.ofUtility (welfare D h w')) S) :
    wrongful D Q ≤ wrongful D P := by
  have a := (optimal_iff.mp hp).2 Q hq.1
  have b := (optimal_iff.mp hq).2 P hp.1
  by_contra! hlt
  linarith [mul_pos (sub_pos.mpr hw) (sub_pos.mpr hlt)]

/-- A switch that increases wrongful convictions is justified up to and
including this break-even harm per wrongful conviction. -/
theorem welfare_le_iff_weight_le (hw : wrongful D P < wrongful D Q) :
    welfare D h w P ≤ welfare D h w Q ↔
      w ≤ (h * (offenses D P - offenses D Q) - (Q.cost - P.cost)) /
        (wrongful D Q - wrongful D P) := by
  rw [welfare_le_iff, le_div_iff₀ (sub_pos.mpr hw), le_sub_iff_add_le]

/-- A concrete reversal. With gain one and fine two, the first policy leaves
everyone indifferent. The second deters everyone at the same conditional
error rate. For unit offense harm, the policies tie at wrongful harm four. -/
example :
    let D : ValueDistribution := (MeasureTheory.Measure.dirac (1 : ℝ)).toProbabilityMeasure
    let A : ConvictionPolicy :=
      ⟨3/4, 1/4, 2, 0, by norm_num, by norm_num, by norm_num, le_rfl⟩
    let B : ConvictionPolicy :=
      ⟨1, 1/4, 2, 0, by norm_num, by norm_num, by norm_num, le_rfl⟩
    offenses D A = 1 ∧ offenses D B = 0 ∧ wrongful D A = 0 ∧ wrongful D B = 1/4 ∧
      welfare D 1 3 A < welfare D 1 3 B ∧ welfare D 1 4 A = welfare D 1 4 B ∧
      welfare D 1 5 B < welfare D 1 5 A := by
  norm_num [welfare, wrongful, offenses, ValueDistribution.probAtLeast,
    MeasureTheory.ProbabilityMeasure.coeFn_def]

end ConvictionPolicy

end MathEconLibExamples.SingleParameter
