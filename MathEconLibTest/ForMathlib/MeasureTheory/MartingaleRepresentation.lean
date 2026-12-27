/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public statements for the second fundamental theorem

Pin the equivalence of uniqueness and replication, the support bound, replication by bounded
positions and the converse from event indicators through `import MathEconLib`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace MathEconLibTest.MartingaleRepresentation

section General

variable {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {𝓕 : Filtration ℕ m} {P : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}

example (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    Martingale (fun n ↦ S (min n T)) 𝓕 Q) :
    (∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q) ↔
    ∀ y : Ω → ℝ, Measurable y → ∃ (a : ℝ) (h : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) ∧
      y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ :=
  existsUnique_equivalent_martingale_iff hex

example (hu : ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    Martingale (fun n ↦ S (min n T)) 𝓕 Q) {Y : Ω → ℝ} (hY : Measurable Y) :
    (P.map Y).support.encard ≤ ↑((Module.finrank ℝ F + 1) ^ T) :=
  encard_support_map_le_of_existsUnique_equivalent_martingale hu hY

-- Uniqueness gives positions bounded at each date, for a claim with no integrability assumption.
example (hu : ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
    Martingale (fun n ↦ S (min n T)) 𝓕 Q) {y : Ω → ℝ} (hy : Measurable y) :
    ∃ (a : ℝ) (h : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (h t) ∧ ∃ C : ℝ, ∀ ω, ‖h t ω‖ ≤ C) ∧
      y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ :=
  exists_replication_of_existsUnique_equivalent_martingale hu hy

end General

-- Replicating the event indicators suffices for uniqueness, also in infinite dimension.
example {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {𝓕 : Filtration ℕ m} {P : Measure Ω} {S : ℕ → Ω → F} {T : ℕ}
    (hex : ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q)
    (hr : ∀ A : Set Ω, MeasurableSet A → ∃ (a : ℝ) (h : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) ∧
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ a +
        ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) :
    ∃! Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun n ↦ S (min n T)) 𝓕 Q :=
  existsUnique_equivalent_martingale_of_indicator_replication hex hr

end MathEconLibTest.MartingaleRepresentation
