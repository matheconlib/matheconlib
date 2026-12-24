/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public statements for the discrete-time fundamental theorem

Pin the two strategy classes in the finite-horizon statements, no arbitrage for unbounded
predictable holdings under a martingale law, and integrability of the conditional centering
witness through `import MathEconLib`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace MathEconLibTest.EquivalentMartingale

section General

variable {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℕ m) {S : ℕ → Ω → F} {T : ℕ}

example (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) :
    (∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun t ↦ S (min t T)) 𝓕 Q) ↔
    ∀ h : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) →
      0 ≤ᵐ[P] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) →
      (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[P] 0 :=
  exists_equivalent_martingale_iff hS

example (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hna : ∀ h : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (h t)) →
      (∀ t < T, ∀ ω, ‖h t ω‖ ≤ 1) →
      0 ≤ᵐ[P] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) →
      (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[P] 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      Martingale (fun t ↦ S (min t T)) 𝓕 Q ∧ ∃ C : ENNReal, C ≠ ⊤ ∧ Q ≤ C • P :=
  exists_equivalent_martingale_le_smul hS hna

end General

example {Ω F : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {Q : Measure Ω} [IsFiniteMeasure Q] {𝓕 : Filtration ℕ m} {S : ℕ → Ω → F}
    {T : ℕ} (hM : Martingale S 𝓕 Q)
    (h : ℕ → Ω → F) (hh : ∀ t < T, StronglyMeasurable[𝓕 t] (h t))
    (hn : 0 ≤ᵐ[Q] (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ)) :
    (fun ω ↦ ∑ t ∈ Finset.range T, ⟪h t ω, S (t + 1) ω - S t ω⟫_ℝ) =ᵐ[Q] 0 :=
  hM.ae_eq_zero_of_nonneg_sum_inner_sub h hh hn

example {Ω F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {m m1 m0 : MeasurableSpace Ω}
    (hm : m ≤ m1) (hm1 : m1 ≤ m0)
    {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → F} (hX : StronglyMeasurable[m1] X)
    (hNA : ∀ θ : Ω → F, StronglyMeasurable[m] θ → 0 ≤ᵐ[ν] (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) →
      (fun ω ↦ ⟪θ ω, X ω⟫_ℝ) =ᵐ[ν] 0) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[m1] Z ∧ (∀ ω, Z ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, 0 < Z ω) ∧ Integrable (fun ω ↦ Z ω • X ω) ν ∧
      ∀ g : Ω → ℝ, StronglyMeasurable[m] g → (∃ K, ∀ ω, |g ω| ≤ K) →
        ∫ ω, g ω • (Z ω • X ω) ∂ν = 0 :=
  exists_pos_weight_integral_smul_eq_zero hm hm1 hX hNA

end MathEconLibTest.EquivalentMartingale
