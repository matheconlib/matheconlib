/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public statements for measurable selection

Pin the measurable first index, the measurable cluster point of a pointwise bounded sequence
and the measurable minimiser of a coercive family through `import MathEconLib`.
-/

open Filter MeasureTheory

namespace MathEconLibTest.MeasurableClusterPoint

variable {Ω : Type*} {m : MeasurableSpace Ω}

example (P : Ω → ℕ → Prop) (hP : ∀ i, MeasurableSet {ω | P ω i}) :
    ∃ f : Ω → ℕ, Measurable f ∧ ∀ ω, (∃ i, P ω i) → P ω (f ω) :=
  exists_measurable_nat_find P hP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

example (u : ℕ → Ω → E) (hu : ∀ k, Measurable (u k))
    (hb : ∀ ω, Bornology.IsBounded (Set.range fun k ↦ u k ω)) :
    ∃ v : Ω → E, Measurable v ∧ ∀ ω, MapClusterPt (v ω) atTop (fun k ↦ u k ω) :=
  exists_measurable_mapClusterPt u hu hb

example {f : Ω → E → ℝ} (hf : ∀ θ, Measurable fun ω ↦ f ω θ)
    (hc : ∀ ω, Continuous (f ω)) (hcoer : ∀ ω, Tendsto (f ω) (cocompact E) atTop) :
    ∃ θ : Ω → E, Measurable θ ∧ ∀ ω, IsMinOn (f ω) Set.univ (θ ω) :=
  exists_measurable_isMinOn hf hc hcoer

end MathEconLibTest.MeasurableClusterPoint
