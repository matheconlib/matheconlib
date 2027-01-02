/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Finite measure calculations for observational adjustment

The covariate laws keep the original arm masses. A candidate propensity is a conditional
expectation when it balances the mass of each covariate fiber.
-/

public section

open MeasureTheory

namespace MathEconLib.Examples.Econometrics.ObservationalATT

open MathEconLib.Probability

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
  [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]

/-- Restricting to the arm and then taking the covariate law gives the joint cell mass. -/
theorem map_restrict_real_singleton [Fintype Ω] [DecidableEq 𝒳]
    (p : FinDist Ω) (T : Set Ω) [DecidablePred (· ∈ T)] (X : Ω → 𝒳) (x : 𝒳) :
    ((p.toMeasure.restrict T).map X).real {x} = p.probEvent {ω | ω ∈ T ∧ X ω = x} := by
  rw [map_measureReal_apply (Measurable.of_discrete : Measurable X) (measurableSet_singleton x),
    measureReal_restrict_apply MeasurableSet.of_discrete, Set.inter_comm]
  change p.toMeasure.real {ω | ω ∈ T ∧ X ω = x} = _
  exact p.toMeasure_real_apply MeasurableSet.of_discrete

/-- The real-valued atom of the mapped measure is its finite covariate mass. -/
theorem map_real_singleton [Fintype Ω] [Fintype 𝒳] [DecidableEq 𝒳]
    (p : FinDist Ω) (X : Ω → 𝒳) (x : 𝒳) :
    (p.toMeasure.map X).real {x} = p.map X x := by
  rw [← p.toMeasure_map (Measurable.of_discrete : Measurable X),
    FinDist.toMeasure_real_apply _ (measurableSet_singleton x), FinDist.probEvent_eq_sum_ite]
  simp

/-- Matching treated mass on every fiber makes the finite propensity a version of the
conditional expectation of the treatment indicator. -/
theorem condExp_indicator_of_fiberMass [Finite Ω] [Finite 𝒳]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → 𝒳) (T : Set Ω) (e : 𝒳 → ℝ)
    (balance : ∀ x, ((μ.restrict T).map X).real {x} = (μ.map X).real {x} * e x) :
    μ[T.indicator (1 : Ω → ℝ) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ e (X ω) := by
  have hX : Measurable X := Measurable.of_discrete
  have hT : MeasurableSet T := MeasurableSet.of_discrete
  have he : Measurable e := Measurable.of_discrete
  have heX : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ e (X ω)) :=
    he.stronglyMeasurable.comp_measurable (comap_measurable X)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le .of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) ?_ heX.aestronglyMeasurable).symm
  intro S hS _
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  calc
    ∫ ω in X ⁻¹' U, e (X ω) ∂μ = ∫ x in U, e x ∂μ.map X :=
      (setIntegral_map hU he.aestronglyMeasurable hX.aemeasurable).symm
    _ = ∫ _ in U, (1 : ℝ) ∂(μ.restrict T).map X := by
      have hi : IntegrableOn e U (μ.map X) := Integrable.of_finite.integrableOn
      have hi' : IntegrableOn (fun _ ↦ (1 : ℝ)) U ((μ.restrict T).map X) :=
        Integrable.of_finite.integrableOn
      rw [setIntegral_countable e U.to_countable hi,
        setIntegral_countable (fun _ ↦ (1 : ℝ)) U.to_countable hi']
      exact tsum_congr fun x ↦ by simpa only [smul_eq_mul, mul_one] using (balance x).symm
    _ = ∫ ω in X ⁻¹' U, T.indicator (1 : Ω → ℝ) ω ∂μ := by
      simp only [setIntegral_indicator hT, Pi.one_apply, setIntegral_one_eq_measureReal,
        map_measureReal_apply hX hU,
        measureReal_restrict_apply (hX hU)]

end MathEconLib.Examples.Econometrics.ObservationalATT
