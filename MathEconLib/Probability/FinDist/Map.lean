/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Probability.FinDist.Expect

/-!
# Pushforwards of finite distributions

A function `f : α → β` between finite types carries a distribution `d : FinDist α` to the law of
`f` under `d`. The pushforward `d.map f` is the finite mixture of the point masses at `f a` with
the weights of `d`. An outcome `b` gets the total mass of the fiber `f a = b`, so outcomes outside
the range of `f` get mass zero. Expectations under the pushforward are expectations of the
composite function under `d`.

No measurable spaces are involved. Agreement with `MeasureTheory.Measure.map` for measurable
functions is `FinDist.toMeasure_map` in `MathEconLib.Probability.FinDist.Measure`.

## Main definitions

* `FinDist.map`: The law of a function under a finite distribution.

## Main statements

* `FinDist.map_apply`: The mass of an outcome is the mass of its fiber.
* `FinDist.expect_map`: Expectation under the pushforward is expectation of the composite.

## Tags

probability, finite distributions, pushforward, image distribution
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability

namespace FinDist

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The law of `f` under `d`: the finite mixture of the point masses at `f a` with the weights of
`d`. -/
noncomputable def map (d : FinDist α) (f : α → β) : FinDist β :=
  FinDist.finMixture d (fun a ↦ FinDist.pure (f a))

/-- The pushforward is the finite mixture of point masses at the images. -/
lemma map_eq_finMixture (d : FinDist α) (f : α → β) :
    d.map f = FinDist.finMixture d (fun a ↦ FinDist.pure (f a)) := rfl

/-- The pushforward gives an outcome the total mass of its fiber. An outcome outside the range
gets mass zero. -/
lemma map_apply (d : FinDist α) (f : α → β) (b : β) :
    d.map f b = ∑ a with f a = b, d a := by
  rw [← pmf_eq_coe, map, finMixture_pmf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [pure_pmf, mul_ite, mul_one, mul_zero, pmf_eq_coe]

/-- Expectation under the pushforward is the expectation of the composite function. -/
lemma expect_map {V : Type*} [AddCommMonoid V] [Module ℝ V] (d : FinDist α) (f : α → β)
    (g : β → V) : (d.map f).expect g = d.expect (g ∘ f) := by
  simp only [map, expect_finMixture, expect_pure, Function.comp_def]

/-- A cell's mass is the expectation of its membership indicator. -/
lemma map_apply_eq_expect (d : FinDist α) (f : α → β) (b : β) :
    d.map f b = d.expect (fun a ↦ if f a = b then 1 else 0) := by
  simp [map_apply, expect, Finset.sum_filter]

/-- Grouping observations in two stages gives the same law as grouping them directly. -/
lemma map_map {γ : Type*} [Fintype γ] [DecidableEq γ] (d : FinDist α) (f : α → β) (g : β → γ) :
    (d.map f).map g = d.map (g ∘ f) := by
  apply FinDist.ext
  intro i
  rw [pmf_eq_coe, pmf_eq_coe, map_apply_eq_expect, map_apply_eq_expect, expect_map]
  rfl

end FinDist

end MathEconLib.Probability
