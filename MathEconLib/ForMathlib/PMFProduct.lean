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
