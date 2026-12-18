/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

import MathEconLib

/-!
# Finite pushforwards through the public import

This client imports only the public `MathEconLib` umbrella. It pins the finite pushforward API,
including identity, composition, coordinate marginals, and the PMF and measure conversions.

The example sends three outcomes with masses `1/2`, `1/3` and `1/6` to `Fin 3` along a
many-to-one map. The first two outcomes share the fiber over `0`, so it gets `5/6`. The third goes
to `1`, which gets `1/6`, and `2` is outside the image, so it gets `0`. The expectation of the
image coordinate is `1/6`, computed both on the target and as an expectation of the composite.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MeasureTheory MathEconLib.Probability

universe u v w

namespace MathEconLibTest.FinDistMap

/-! ## API pins -/

example : ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq β] (d : FinDist α)
    (f : α → β), d.map f = FinDist.finMixture d (fun a ↦ FinDist.pure (f a)) :=
  @FinDist.map_eq_finMixture

example : ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq β] (d : FinDist α)
    (f : α → β) (b : β), d.map f b = ∑ a with f a = b, d a :=
  @FinDist.map_apply

example : ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq β] {V : Type*}
    [AddCommMonoid V] [Module ℝ V] (d : FinDist α) (f : α → β) (g : β → V),
    (d.map f).expect g = d.expect (g ∘ f) :=
  @FinDist.expect_map

example : ∀ {α : Type u} [Fintype α] [MeasurableSpace α] {β : Type v} [Fintype β] [DecidableEq β]
    [MeasurableSpace β] (d : FinDist α) {f : α → β}, Measurable f →
    (d.map f).toMeasure = d.toMeasure.map f :=
  @FinDist.toMeasure_map

example : ∀ {α : Type u} [Fintype α] [DecidableEq α] (d : FinDist α), d.map id = d :=
  @FinDist.map_id

example : ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq β]
    {γ : Type w} [Fintype γ] [DecidableEq γ] (d : FinDist α) (f : α → β) (g : β → γ),
    (d.map f).map g = d.map (g ∘ f) :=
  @FinDist.map_comp

example : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {β : ι → Type v}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (d : FinDist (∀ i, β i)) (i : ι) (b : β i),
    d.marginalD i b = d.map (fun θ ↦ θ i) b :=
  @FinDist.marginalD_eq_map_apply

example : ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq β]
    (d : FinDist α) (f : α → β), (d.map f).toPMF = d.toPMF.map f :=
  @FinDist.toPMF_map

/-! ## A many-to-one map -/

/-- Masses `1/2`, `1/3` and `1/6` on three outcomes. -/
noncomputable def source : FinDist (Fin 3) :=
  ⟨![1 / 2, 1 / 3, 1 / 6], fun a ↦ by fin_cases a <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- The masses of `source`, read off its defining vector. -/
lemma source_apply (a : Fin 3) : source a = ![1 / 2, 1 / 3, 1 / 6] a := rfl

/-- Outcomes `0` and `1` go to `0`, outcome `2` goes to `1`, and nothing goes to `2`. -/
def collapse : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The two positive-mass outcomes in the fiber over `0` add up. -/
example : source.map collapse 0 = 5 / 6 := by
  rw [FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_three]
  simp [collapse, source_apply]
  norm_num

/-- The single outcome over `1` keeps its mass. -/
example : source.map collapse 1 = 1 / 6 := by
  rw [FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_three]
  simp [collapse, source_apply]

/-- An outcome outside the image gets mass zero. -/
example : source.map collapse 2 = 0 := by
  rw [FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_three]
  simp [collapse]

/-- The expected image coordinate is `1/6`, computed on the source by `expect_map`. -/
example : (source.map collapse).expect (fun b ↦ (b : ℝ)) = 1 / 6 := by
  rw [FinDist.expect_map, FinDist.expect_eq_sum, Fin.sum_univ_three]
  simp [collapse, source_apply]

/-- The same expectation computed directly from the masses of the pushforward agrees. -/
example : (source.map collapse).expect (fun b ↦ (b : ℝ)) = 1 / 6 := by
  rw [FinDist.expect_eq_sum, Fin.sum_univ_three]
  simp only [FinDist.pmf_eq_coe, FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_three]
  simp [collapse, source_apply]

/-- On the discrete measurable space, the measure of the pushforward gives the fiber over `0`
mass `5/6`, read from `Measure.map`. -/
example : (source.toMeasure.map collapse) {0} = ENNReal.ofReal (5 / 6) := by
  rw [← FinDist.toMeasure_map source (measurable_of_finite collapse),
    FinDist.toMeasure_apply _ (measurableSet_singleton 0), FinDist.probEvent_eq_sum_ite,
    Fin.sum_univ_three]
  simp only [FinDist.map_apply, Finset.sum_filter, Fin.sum_univ_three]
  simp [collapse, source_apply]
  norm_num

end MathEconLibTest.FinDistMap
