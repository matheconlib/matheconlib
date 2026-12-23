/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Measure
public import Mathlib.Probability.Kernel.Invariance

/-!
# Finite transition rows as measurable kernels

A finite family of probability laws is a Mathlib Markov kernel when the source has measurable
singletons. Applying this kernel to the measure of a finite initial law agrees with the measure
of its finite mixture. Composing two such kernels agrees with mixing their rows.

## Main definitions

* `FinDist.toKernel`: Convert finite transition rows to a Mathlib kernel.

## Main statements

* `FinDist.toMeasure_finMixture`: Agreement with application of a kernel to a measure.
* `FinDist.toKernel_finMixture`: Agreement with composition of kernels.
* `FinDist.stationary_iff_invariant`: Finite stationarity agrees with kernel invariance.

## Tags

finite distributions, Markov kernels, composition
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace MathEconLib.Probability.FinDist

variable {α β γ : Type*} [Fintype α] [Fintype β]
  [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]

/-- A finite family of transition rows, regarded as a measurable kernel. -/
def toKernel (P : α → FinDist β) : Kernel α β :=
  Kernel.ofFunOfCountable (fun a ↦ (P a).toMeasure)

/-- The measure of a converted row is its existing finite-distribution measure. -/
@[simp] lemma toKernel_apply (P : α → FinDist β) (a : α) :
    toKernel P a = (P a).toMeasure := rfl

instance (P : α → FinDist β) : IsMarkovKernel (toKernel P) :=
  ⟨fun a ↦ by rw [toKernel_apply]; infer_instance⟩

/-- Applying a converted kernel to a finite initial law agrees with the finite mixture.
The target needs a measurable space, but its singletons need not be measurable. -/
theorem toMeasure_finMixture (μ : FinDist α) (P : α → FinDist β) :
    (FinDist.finMixture μ P).toMeasure = toKernel P ∘ₘ μ.toMeasure := by
  apply Measure.ext
  intro s hs
  rw [FinDist.toMeasure, toPMF_finMixture, PMF.toMeasure_bind_apply _ _ s hs,
    Measure.comp_eq_sum_of_countable, Measure.sum_apply _ hs]
  apply tsum_congr
  intro a
  rw [smul_apply, toKernel_apply]
  rw [FinDist.toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  rfl

/-- Mixing successive finite rows agrees with Mathlib kernel composition.
The intermediate type needs measurable singletons because it is the source of the second kernel.
The final target can carry any measurable space. -/
theorem toKernel_finMixture [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    (P : α → FinDist β) (Q : β → FinDist γ) :
    toKernel (fun a ↦ FinDist.finMixture (P a) Q) = toKernel Q ∘ₖ toKernel P := by
  ext a s hs
  rw [toKernel_apply, toMeasure_finMixture, Kernel.comp_apply, toKernel_apply]

/-- A finite law is stationary for `P` exactly when its measure is invariant under the
converted kernel. Measurable singletons let the measure determine the finite law. -/
theorem stationary_iff_invariant (μ : FinDist α) (P : α → FinDist α) :
    finMixture μ P = μ ↔ (toKernel P).Invariant μ.toMeasure := by
  change finMixture μ P = μ ↔ toKernel P ∘ₘ μ.toMeasure = μ.toMeasure
  rw [← toMeasure_finMixture]
  exact ⟨congrArg toMeasure, fun h ↦ toPMF_injective (PMF.toMeasure_injective h)⟩

end MathEconLib.Probability.FinDist
