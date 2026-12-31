/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

import MathEconLib

/-!
# Measurable selections: API pins

The closed-family theorem gives an everywhere Borel selection; the unique-selection theorem gives
Borel measurability on the domain where the selection is unique.
-/

open MeasureTheory Set Filter Topology

example {X Y E : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [MetricSpace E] [ProperSpace E] [Nonempty E] [MeasurableSpace E]
    [BorelSpace E] (z : X → Y) (hz : Measurable z)
    (S : ℕ → Set (Y × E)) (hs : ∀ n, IsClosed (S n))
    (ex : ∀ x, ∃ n y, (z x, y) ∈ S n) :
    ∃ f : X → E, Measurable f ∧ ∀ x, ∃ n, (z x, f x) ∈ S n :=
  MeasureTheory.exists_measurable_selection_of_closed_family z hz S hs ex

example {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {R : Set (X × Y)} (hR : MeasurableSet R) {E : Set X} (hE : MeasurableSet E)
    {f : X → Y} (hf : ∀ x ∈ E, (x, f x) ∈ R) (hu : ∀ x ∈ E, ∀ y, (x, y) ∈ R → y = f x)
    {U : Set Y} (hU : MeasurableSet U) : MeasurableSet {x | x ∈ E ∧ f x ∈ U} :=
  MeasureTheory.measurableSet_of_unique_borel_selection hR hE hf hu hU
