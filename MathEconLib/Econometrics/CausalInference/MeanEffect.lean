/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.CausalInference.PotentialResponse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Observed means, reference means, and mean effects

Each unit has a potential response under every regime. The effect of one regime assignment relative
to another is the difference of the two responses they select, unit by unit. The regimes may vary
across units, so the same definition covers a treated group against its untreated path, a policy
that changes each unit's dose, and two fixed regimes.

Let `G` be the assignment that units follow and `H` a reference assignment. Under consistency, the
integral of the observed outcome under any measure on units is the integral of the reference outcome
plus that of the effect of `G` relative to `H`. Comparing two measures splits the observed contrast
into a difference in reference outcomes, often called selection bias, and a difference in effects.

The results also apply to changes over time or to any other linear combination of schedules. For
dates `b` and `t`, the schedule of changes is `Y t - Y b`, and its effect is the change in the
effect (`effect_sub`). Only the changes then need to be integrable, not the levels.

**Integrals and means.** The identities hold for arbitrary measures and any real normed space `E`.
Two conditions are needed to read the integrals as means:

* The measure is a probability measure, such as the law of a treatment arm. Under a finite measure
  of another mass, an integral is the mean times that mass, so a comparison of groups should use
  normalized laws. In particular, conditioning on a null event gives the zero measure.
* `E` is complete, as every finite-dimensional space is. Otherwise, Mathlib defines every integral
  to be zero, and the identities read `0 = 0`.

 Integrals over `ν + κ` are used to state one
hypothesis for two measures at once.

## Main definitions

* `PotentialResponse.effect`: the effect, unit by unit, of one regime assignment relative to
  another.

## Main statements

* `PotentialResponse.effect_sub`: the effect on a change is the change in the effect.
* `PotentialResponse.integral_eq`: observed outcome as reference outcome plus effect.
* `PotentialResponse.integral_sub_integral_eq`: the same split for the contrast of two measures.
-/

@[expose] public section

open MeasureTheory

namespace MathEconLib.CausalInference.PotentialResponse

variable {Ω R E : Type*}

/-- The effect on each unit of the regime assigned by `G` relative to the one assigned by `H`. For a
fixed reference regime `r₀`, take `H` to be the constant function. -/
def effect [Sub E] (Y : PotentialResponse R Ω E) (G H : Ω → R) (i : Ω) : E :=
  Y.select G i - Y.select H i

/-- A unit with the same response under both assignments has no effect. -/
theorem effect_eq_zero [AddGroup E] (Y : PotentialResponse R Ω E) {G H : Ω → R} {i : Ω}
    (h : Y (G i) i = Y (H i) i) : Y.effect G H i = 0 := sub_eq_zero.2 h

/-- Effects add up along intermediate assignments. -/
theorem effect_add_effect [AddGroup E] (Y : PotentialResponse R Ω E) (G H K : Ω → R) (i : Ω) :
    Y.effect G H i + Y.effect H K i = Y.effect G K i := sub_add_sub_cancel _ _ _

/-- The effect on the difference of two schedules, such as the schedules at two dates, is the
difference of the effects. -/
theorem effect_sub [AddCommGroup E] (Y Z : PotentialResponse R Ω E) (G H : Ω → R) (i : Ω) :
    effect (Y - Z) G H i = Y.effect G H i - Z.effect G H i := sub_sub_sub_comm _ _ _ _

variable [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : PotentialResponse R Ω E} {G H : Ω → R} {obs : Ω → E} {ν κ : Measure Ω}

/-- Under any measure, the observed outcome integrates to the reference outcome plus the effect. -/
theorem integral_eq (consistent : obs =ᵐ[ν] Y.select G) (reference : Integrable (Y.select H) ν)
    (effect : Integrable (Y.effect G H) ν) :
    ∫ i, obs i ∂ν = ∫ i, Y.select H i ∂ν + ∫ i, Y.effect G H i ∂ν := by
  rw [← integral_add reference effect]
  exact integral_congr_ae (consistent.mono fun i hi ↦ by simp [hi, PotentialResponse.effect])

/-- The observed contrast of two measures is the contrast of reference outcomes plus the contrast of
effects. -/
theorem integral_sub_integral_eq (consistent : obs =ᵐ[ν + κ] Y.select G)
    (reference : Integrable (Y.select H) (ν + κ)) (effect : Integrable (Y.effect G H) (ν + κ)) :
    ∫ i, obs i ∂ν - ∫ i, obs i ∂κ = (∫ i, Y.select H i ∂ν - ∫ i, Y.select H i ∂κ) +
      (∫ i, Y.effect G H i ∂ν - ∫ i, Y.effect G H i ∂κ) := by
  obtain ⟨c₁, c₂⟩ := ae_add_measure_iff.1 consistent
  obtain ⟨r₁, r₂⟩ := integrable_add_measure.1 reference
  obtain ⟨e₁, e₂⟩ := integrable_add_measure.1 effect
  rw [integral_eq c₁ r₁ e₁, integral_eq c₂ r₂ e₂, add_sub_add_comm]

end MathEconLib.CausalInference.PotentialResponse
