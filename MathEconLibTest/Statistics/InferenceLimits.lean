/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Bo Cowgill
-/
module

import MathEconLib.Statistics.InferenceLimits

/-!
# Public interface of the limits on inference

These checks pin the signatures of the main theorems through the library import. Applications are in
`MathEconLibTest.Econometrics.InferenceLimits`.
-/

set_option linter.privateModule false

open Filter MeasureTheory Set
open scoped Topology
open MathEconLib.Statistics

variable {X T : Type*} [MeasurableSpace X]

example {P : ℕ → Measure X} {P₀ : Measure X} [∀ n, IsFiniteMeasure (P n)] [IsFiniteMeasure P₀]
    (hP : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    {C : X → Set T} {τ : ℕ → T} {α : ℝ} (hC : ∀ n, (P n).real {x | τ n ∉ C x} ≤ α) :
    P₀.real {x | ∀ᶠ n in atTop, τ n ∉ C x} ≤ α :=
  measureReal_eventually_notMem_le hP hC

example [Bornology T] {P : ℕ → Measure X} {P₀ : Measure X} [∀ n, IsFiniteMeasure (P n)]
    [IsFiniteMeasure P₀]
    (hP : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    {C : X → Set T} {τ : ℕ → T} (hτ : Tendsto τ atTop (Bornology.cobounded T)) {α : ℝ}
    (hC : ∀ n, (P n).real {x | τ n ∉ C x} ≤ α) :
    P₀.real {x | Bornology.IsBounded (C x)} ≤ α :=
  measureReal_isBounded_le hP hτ hC

example [PseudoEMetricSpace T] {P Q : Measure X} [IsFiniteMeasure P] {d α₁ α₂ : ℝ}
    (h : ∀ A, MeasurableSet A → P.real A ≤ Q.real A + d) {C : X → Set T} {t₁ t₂ : T}
    (h₁ : P.real {x | t₁ ∉ C x} ≤ α₁) (h₂ : Q.real {x | t₂ ∉ C x} ≤ α₂) :
    P.real {x | Metric.ediam (C x) < edist t₁ t₂} ≤ α₁ + α₂ + d :=
  measureReal_ediam_lt_edist_le h h₁ h₂

example [PseudoEMetricSpace T] {P : Measure X} [IsFiniteMeasure P] {S : Set T} {C : X → Set T}
    {α : ℝ} (hα : 0 ≤ α) (hC : ∀ t ∈ S, P.real {x | t ∉ C x} ≤ α) :
    P.real {x | Metric.ediam (C x) < Metric.ediam S} ≤ 2 * α :=
  measureReal_ediam_lt_ediam_le hα hC

example [PseudoMetricSpace T] {P Q : Measure X} [IsProbabilityMeasure P] {d : ℝ}
    (h : ∀ A, MeasurableSet A → P.real A ≤ Q.real A + d) (f : X → T) (t₁ t₂ : T) :
    1 ≤ P.real {x | dist t₁ t₂ / 2 ≤ dist (f x) t₁} +
      Q.real {x | dist t₁ t₂ / 2 ≤ dist (f x) t₂} + d :=
  one_le_measureReal_half_dist_le_add h f t₁ t₂

example {P : Measure X} [IsProbabilityMeasure P] {E : Set X} {α : ℝ} (hE : P.real E ≤ α) :
    ∃ F ⊆ Eᶜ, MeasurableSet F ∧ 1 - α ≤ P.real F :=
  exists_measurableSet_subset_compl hE

example {P₀ : Measure X} [IsProbabilityMeasure P₀]
    {P Q : ℕ → Measure X} [∀ n, IsFiniteMeasure (P n)] [∀ n, IsFiniteMeasure (Q n)]
    (hp : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (P n).real A) atTop (𝓝 (P₀.real A)))
    (hq : ∀ A, MeasurableSet A → Tendsto (fun n ↦ (Q n).real A) atTop (𝓝 (P₀.real A)))
    {a b α : ℝ} {τ σ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 a)) (hs : Tendsto σ atTop (𝓝 b))
    {C : X → Set ℝ} (hc : ∀ x, IsClosed (C x)) (ho : ∀ x, OrdConnected (C x))
    (ha : ∀ n, (P n).real {x | τ n ∉ C x} ≤ α)
    (hb : ∀ n, (Q n).real {x | σ n ∉ C x} ≤ α) :
    ∃ F ⊆ {x | Icc a b ⊆ C x}, MeasurableSet F ∧ 1 - 2 * α ≤ P₀.real F :=
  exists_measurableSet_Icc_subset_of_tendsto hp hq ht hs hc ho ha hb
