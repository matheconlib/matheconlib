/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Product PMFs transported by an equivalence

A finite family of countable discrete laws induces a PMF on any type equivalent to the
dependent product. Its coordinates have the supplied laws and are jointly independent.
-/

@[expose] public section

open MeasureTheory

namespace PMF

variable {ι : Type*} [Fintype ι] {α : ι → Type*} {β : Type*}
    [∀ i, Countable (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, DiscreteMeasurableSpace (α i)]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]

/-- The product of the coordinate laws, transported to the type represented by `e`. -/
noncomputable def productOfEquiv (e : β ≃ (∀ i, α i)) (ν : ∀ i, PMF (α i)) : PMF β :=
  (Measure.pi (fun i ↦ (ν i).toMeasure)).toPMF.map e.symm

/-- Transporting the law back along `e` recovers the product measure. -/
theorem productOfEquiv_map (e : β ≃ (∀ i, α i)) (ν : ∀ i, PMF (α i)) :
    (productOfEquiv e ν).toMeasure.map e = Measure.pi (fun i ↦ (ν i).toMeasure) := by
  rw [productOfEquiv, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.toPMF_toMeasure, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  simp

/-- A map that acts coordinatewise on the product representation sends the product law
to the product of the mapped coordinate laws. -/
theorem map_productOfEquiv {α' : ι → Type*} {β' : Type*}
    [∀ i, Countable (α' i)] [∀ i, MeasurableSpace (α' i)]
    [∀ i, DiscreteMeasurableSpace (α' i)]
    [MeasurableSpace β'] [DiscreteMeasurableSpace β']
    (e : β ≃ (∀ i, α i)) (e' : β' ≃ (∀ i, α' i)) (ν : ∀ i, PMF (α i))
    (f : β → β') (g : ∀ i, α i → α' i) (h : ∀ x i, e' (f x) i = g i (e x i)) :
    (productOfEquiv e ν).map f = productOfEquiv e' (fun i ↦ (ν i).map (g i)) := by
  apply PMF.toMeasure_injective
  refine (show Function.Injective (Measure.map (⇑e')) from
    (⟨e', Measurable.of_discrete, Measurable.of_discrete⟩ : β' ≃ᵐ
      (∀ i, α' i)).map_measurableEquiv_injective) ?_
  rw [← PMF.toMeasure_map f _ Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    show ⇑e' ∘ f = (fun (ranks : ∀ i, α i) i ↦ g i (ranks i)) ∘ e from
      funext fun x ↦ funext (h x),
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    productOfEquiv_map e, productOfEquiv_map e']
  simpa only [PMF.toMeasure_map _ _ Measurable.of_discrete] using
    (Measure.pi_map_pi (μ := fun i ↦ (ν i).toMeasure) (f := g)
      (fun _ ↦ Measurable.of_discrete.aemeasurable))

/-- The coordinate at `i` has the supplied law `ν i`. -/
theorem productOfEquiv_map_eval (e : β ≃ (∀ i, α i)) (ν : ∀ i, PMF (α i)) (i : ι) :
    (productOfEquiv e ν).toMeasure.map (fun x ↦ e x i) = (ν i).toMeasure := by
  calc
    _ = ((productOfEquiv e ν).toMeasure.map e).map (Function.eval i) :=
      (Measure.map_map (measurable_pi_apply i) Measurable.of_discrete).symm
    _ = _ := by
      rw [productOfEquiv_map]
      exact (measurePreserving_eval _ i).map_eq

/-- The coordinates under the transported product law are jointly independent. -/
theorem iIndepFun_productOfEquiv (e : β ≃ (∀ i, α i)) (ν : ∀ i, PMF (α i)) :
    ProbabilityTheory.iIndepFun (fun i x ↦ e x i) (productOfEquiv e ν).toMeasure := by
  apply (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun _ ↦ Measurable.of_discrete.aemeasurable)).mpr
  simp only [productOfEquiv_map_eval]
  exact productOfEquiv_map e ν

end PMF
