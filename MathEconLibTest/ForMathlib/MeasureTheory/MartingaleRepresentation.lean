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
positions and the converse from event indicators through `import MathEconLib`. Also check
the general results on spanning, separating moments, perturbations and valuation.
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
    Martingale (fun n ↦ S (min n T)) 𝓕 Q)
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Y : Ω → E} (hY : Measurable Y) :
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

section Spanning

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]

example {J : Type*} [Fintype J]
    (g : ι → Ω → ℝ) (A : J → Set Ω) (hp : ∀ i, 0 < P (A i))
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hs : ∀ j, ∃ a : ι → ℝ,
      (A j).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω) :
    Fintype.card J ≤ Fintype.card ι :=
  card_le_of_indicator_mem_span_ae g A hp hd hs

example
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (g : ι → Ω → ℝ) (hs : ∀ A : Set Ω, MeasurableSet A → ∃ a : ι → ℝ,
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ ∑ k, a k * g k ω)
    {Y : Ω → E} (hY : Measurable Y) :
    (P.map Y).support.encard ≤ Fintype.card ι :=
  encard_support_map_le_of_indicator_mem_span_ae g hs hY

end Spanning

section Reconstruction

variable {Ω ι : Type*} {m0 m : MeasurableSpace Ω} {μ : @Measure Ω m0}
    [Fintype ι] [IsFiniteMeasure μ]

example (hm : m ≤ m0)
    (X : ι → Ω → ℝ) (hmX : ∀ i, StronglyMeasurable[m] (X i)) (hiX : ∀ i, Integrable (X i) μ)
    (hsep : ∀ f : Ω → ℝ, StronglyMeasurable[m] f → (∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) →
      (∀ i, ∫ ω, f ω * X i ω ∂μ = 0) → f =ᵐ[μ] 0) :
    ∃ Y : ι → Ω → ℝ, (∀ i, StronglyMeasurable[m] (Y i) ∧ ∃ C : ℝ, ∀ ω, ‖Y i ω‖ ≤ C) ∧
      ∀ f : Ω → ℝ, StronglyMeasurable[m] f → (∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) →
        (f =ᵐ[μ] fun ω ↦ ∑ i, (∫ x, f x * X i x ∂μ) * Y i ω) ∧
        (f =ᵐ[μ] fun ω ↦ ∑ i, (∫ x, Y i x * f x ∂μ) * X i ω) :=
  exists_bounded_reconstruction_of_separating_integrals hm X hmX hiX hsep

end Reconstruction

section Perturbations

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {𝓕 : Filtration ℕ m}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → E}

example (hM : Martingale S 𝓕 P)
    {t : ℕ} {z : Ω → ℝ} (hz : StronglyMeasurable[𝓕 t] z)
    (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A) :
    (∫ ω in A, z ω • (S (t + 1) ω - S t ω) ∂P) = 0 :=
  Martingale.setIntegral_smul_sub_eq_zero hM hz hb hA

example
    (hM : Martingale S 𝓕 P) {T : ℕ}
    (hu : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → P ≪ Q →
      Martingale (fun n ↦ S (min n T)) 𝓕 Q → Q = P)
    {z : Ω → ℝ} (hm : StronglyMeasurable z) (hb : ∃ C : ℝ, ∀ ω, ‖z ω‖ ≤ C)
    (hz : (∫ ω, z ω ∂P) = 0)
    (horth : ∀ t < T, ∀ A : Set Ω, MeasurableSet[𝓕 t] A →
      (∫ ω in A, z ω • (S (t + 1) ω - S t ω) ∂P) = 0) :
    z =ᵐ[P] 0 :=
  Martingale.ae_eq_zero_of_unique_of_setIntegral_smul_sub_eq_zero hM hu hm hb hz horth

end Perturbations

section Valuation

variable {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {𝓕 : Filtration ℕ m} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → F}

example (hM : Martingale S 𝓕 P) {t : ℕ}
    {W : Ω → ℝ} {h : Ω → F} (hW : StronglyMeasurable[𝓕 t] W)
    (hh : StronglyMeasurable[𝓕 t] h)
    (hi : Integrable (fun ω ↦ W ω + ⟪h ω, S (t + 1) ω - S t ω⟫_ℝ) P) :
    P[fun ω ↦ W ω + ⟪h ω, S (t + 1) ω - S t ω⟫_ℝ | 𝓕 t] =ᵐ[P] W :=
  Martingale.condExp_add_inner_sub hM hW hh hi

example (hM : Martingale S 𝓕 P)
    {T : ℕ} {a : ℝ} {h : ℕ → Ω → F} (hh : ∀ t < T, StronglyMeasurable[𝓕 t] (h t))
    (hi : Integrable (fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) P) :
    (∫ ω, a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ ∂P) = a :=
  Martingale.integral_const_add_sum_inner_sub hM hh hi

example {T : ℕ}
    (hM : Martingale (fun n ↦ S (min n T)) 𝓕 P) {a : ℝ} {h : ℕ → Ω → F} {y : Ω → ℝ}
    (hh : ∀ t < T, StronglyMeasurable[𝓕 t] (h t)) (hi : Integrable y P)
    (hy : y =ᵐ[P] fun ω ↦ a + ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) :
    ∫ ω, y ω ∂P = a :=
  Martingale.integral_eq_of_replication hM hh hi hy

end Valuation

end MathEconLibTest.MartingaleRepresentation
