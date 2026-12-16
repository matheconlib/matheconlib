/-
Copyright (c) 2026 Siyang Liu, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu, Bo Cowgill
-/
module

import MathEconLib

/-!
# Compatibility pins for risk aversion and certainty equivalents over finite lotteries

Compile-time checks of the public statements of `MathEconLib.Decision.RiskAversion`,
`MathEconLib.Decision.CertaintyEquivalent` and `MathEconLib.Decision.LawCertaintyEquivalent`, with
the finite bridge `MathEconLib.Probability.FinDist.OutcomeLaw`. Each pin fixes a declaration's
type, so an accidental change to a hypothesis or conclusion fails the build.
Abstract outcome spaces and the monetary specialization use the same named API. The final checks
exercise the scalar comparison and wealth-form uses needed by F2. Only the public umbrella is
imported, so a missing export fails these checks.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Decision MathEconLib.Probability

namespace DecisionCompatibility

section Vector

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

example (u : E → ℝ) (I : Set E) :
    LotteryRiskAverse u I ↔
      ∀ (α : Type) [Fintype α] (d : FinDist α) (x : α → E),
        (∀ a, 0 < d.pmf a → x a ∈ I) → d.expect (u ∘ x) ≤ u (d.expect x) :=
  Iff.rfl

example {u : E → ℝ} {I : Set E} (hu : ConcaveOn ℝ I u) : LotteryRiskAverse u I :=
  lotteryRiskAverse_of_concaveOn hu

example {u : E → ℝ} {I : Set E} (hI : Convex ℝ I) (hu : LotteryRiskAverse u I) :
    ConcaveOn ℝ I u :=
  concaveOn_of_lotteryRiskAverse hI hu

example {u : E → ℝ} {I : Set E} (hI : Convex ℝ I) :
    LotteryRiskAverse u I ↔ ConcaveOn ℝ I u :=
  lotteryRiskAverse_iff_concaveOn hI

example {u : E → ℝ} {I : Set E} (hu : LotteryRiskAverse u I) {α : Type*} [Fintype α]
    (d : FinDist α) (x : α → E) (hx : ∀ a, 0 < d.pmf a → x a ∈ I) :
    d.expect (u ∘ x) ≤ u (d.expect x) :=
  hu.expect_comp_le d x hx

example {u : E → ℝ} {I : Set E} (hu : LotteryRiskAverse u I)
    (d : FinDist (ULift.{1} (Fin 2))) (x : ULift.{1} (Fin 2) → E)
    (hx : ∀ a, 0 < d.pmf a → x a ∈ I) : d.expect (u ∘ x) ≤ u (d.expect x) :=
  hu.expect_comp_le d x hx

end Vector

-- These monetary calls deliberately leave the outcome-space parameter inferred.
example (u : ℝ → ℝ) (I : Set ℝ) :
    LotteryRiskAverse u I ↔
      ∀ (α : Type) [Fintype α] (d : FinDist α) (x : α → ℝ),
        (∀ a, 0 < d.pmf a → x a ∈ I) → d.expect (u ∘ x) ≤ u (d.expect x) :=
  Iff.rfl

example {u : ℝ → ℝ} {I : Set ℝ} (hu : ConcaveOn ℝ I u) :
    LotteryRiskAverse u I :=
  lotteryRiskAverse_of_concaveOn hu

example {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) (hu : LotteryRiskAverse u I) :
    ConcaveOn ℝ I u :=
  concaveOn_of_lotteryRiskAverse hI hu

example {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) :
    LotteryRiskAverse u I ↔ ConcaveOn ℝ I u :=
  lotteryRiskAverse_iff_concaveOn hI

example {u : ℝ → ℝ} {I : Set ℝ} (hu : LotteryRiskAverse u I) {α : Type*} [Fintype α]
    (d : FinDist α) (x : α → ℝ) (hx : ∀ a, 0 < d.pmf a → x a ∈ I) :
    d.expect (u ∘ x) ≤ u (d.expect x) :=
  hu.expect_comp_le d x hx

example {α : Type*} [Fintype α] {I : Set ℝ} (hI : Convex ℝ I) (d : FinDist α) {x : α → ℝ}
    (hx : ∀ a, 0 < d.pmf a → x a ∈ I) : d.expect x ∈ I :=
  FinDist.expect_mem_of_convex hI d hx

-- F2 compares a candidate certainty equivalent with expected monetary wealth.
example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ}
    (hI : Convex ℝ I) (hu : LotteryRiskAverse u I) (hmono : StrictMonoOn u I)
    (hx : ∀ a, 0 < d.pmf a → x a ∈ I) {c : ℝ} (hc : c ∈ I)
    (heq : u c = d.expect (u ∘ x)) : c ≤ d.expect x := by
  have h := hu.expect_comp_le d x hx
  by_contra! hlt
  have hstrict := hmono (FinDist.expect_mem_of_convex hI d hx) hc hlt
  linarith

-- F2's forward wealth-form bridge uses the same scalar specialization and linearity.
example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} (hu : LotteryRiskAverse u I)
    (d : FinDist α) (w : ℝ) (z : α → ℝ) (hz : d.expect z = 0)
    (hx : ∀ a, w + z a ∈ I) : d.expect (fun a ↦ u (w + z a)) ≤ u w := by
  have h := hu.expect_comp_le d (fun a ↦ w + z a) (fun a _ ↦ hx a)
  have hmean : d.expect (fun a ↦ w + z a) = w := by
    change d.expect ((fun _ ↦ w) + z) = w
    rw [FinDist.expect_add, FinDist.expect_const, hz, add_zero]
  simpa only [Function.comp_def, hmean] using h

/-! ### Certainty equivalents and risk premia -/

example {α : Type*} [Fintype α] (u : ℝ → ℝ) (I : Set ℝ) (d : FinDist α) (x : α → ℝ) (c : ℝ) :
    IsCertaintyEquivalent u I d x c ↔ c ∈ I ∧ u c = d.expect (u ∘ x) :=
  Iff.rfl

example {α : Type*} [Fintype α] (u : ℝ → ℝ) (I : Set ℝ) (d : FinDist α) (x : α → ℝ) (π : ℝ) :
    IsRiskPremium u I d x π ↔ IsCertaintyEquivalent u I d x (d.expect x - π) :=
  isRiskPremium_iff_isCertaintyEquivalent_expect_sub

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ} {c : ℝ} :
    IsCertaintyEquivalent u I d x c ↔ IsRiskPremium u I d x (d.expect x - c) :=
  isCertaintyEquivalent_iff_isRiskPremium_expect_sub

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hu : ContinuousOn u I) (d : FinDist α) {x : α → ℝ} (hx : ∀ a, 0 < d.pmf a → x a ∈ I) :
    ∃ c, IsCertaintyEquivalent u I d x c :=
  exists_isCertaintyEquivalent hI hu d hx

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hu : ContinuousOn u I) (d : FinDist α) {x : α → ℝ} (hx : ∀ a, 0 < d.pmf a → x a ∈ I) :
    ∃ π, IsRiskPremium u I d x π :=
  exists_isRiskPremium hI hu d hx

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ}
    (hu : Set.InjOn u I) {c₁ c₂ : ℝ} (h₁ : IsCertaintyEquivalent u I d x c₁)
    (h₂ : IsCertaintyEquivalent u I d x c₂) : c₁ = c₂ :=
  h₁.eq_of_injOn hu h₂

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ}
    (hu : Set.InjOn u I) {π₁ π₂ : ℝ} (h₁ : IsRiskPremium u I d x π₁)
    (h₂ : IsRiskPremium u I d x π₂) : π₁ = π₂ :=
  h₁.eq_of_injOn hu h₂

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hu : ContinuousOn u I) (hinj : Set.InjOn u I) (d : FinDist α) {x : α → ℝ}
    (hx : ∀ a, 0 < d.pmf a → x a ∈ I) : ∃! c, IsCertaintyEquivalent u I d x c :=
  existsUnique_isCertaintyEquivalent hI hu hinj d hx

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hu : ContinuousOn u I) (hinj : Set.InjOn u I) (d : FinDist α) {x : α → ℝ}
    (hx : ∀ a, 0 < d.pmf a → x a ∈ I) : ∃! π, IsRiskPremium u I d x π :=
  existsUnique_isRiskPremium hI hu hinj d hx

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ}
    (hI : Convex ℝ I) (hra : LotteryRiskAverse u I) (hmono : StrictMonoOn u I)
    (hx : ∀ a, 0 < d.pmf a → x a ∈ I) {c : ℝ} (hc : IsCertaintyEquivalent u I d x c) :
    c ≤ d.expect x :=
  hc.le_expect hI hra hmono hx

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ}
    (hI : Convex ℝ I) (hra : LotteryRiskAverse u I) (hmono : StrictMonoOn u I)
    (hx : ∀ a, 0 < d.pmf a → x a ∈ I) {π : ℝ} (hπ : IsRiskPremium u I d x π) : 0 ≤ π :=
  hπ.nonneg hI hra hmono hx

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {w π : ℝ}
    {z : α → ℝ} :
    IsRiskPremium u I d (fun a ↦ w + z a) π ↔
      IsCertaintyEquivalent u I d (fun a ↦ w + z a) (w + d.expect z - π) :=
  isRiskPremium_const_add_iff

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {w π : ℝ}
    {z : α → ℝ} (hz : d.expect z = 0) :
    IsRiskPremium u I d (fun a ↦ w + z a) π ↔
      IsCertaintyEquivalent u I d (fun a ↦ w + z a) (w - π) :=
  isRiskPremium_const_add_iff_of_expect_eq_zero hz

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} (hu : LotteryRiskAverse u I)
    (d : FinDist α) {z : α → ℝ} (hz : d.expect z = 0) {w : ℝ}
    (hmem : ∀ a, 0 < d.pmf a → w + z a ∈ I) : d.expect (fun a ↦ u (w + z a)) ≤ u w :=
  hu.expect_const_add_le d hz hmem

example {u : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) :
    LotteryRiskAverse u I ↔
      ∀ w ∈ I, ∀ (n : ℕ) (d : FinDist (Fin n)) (z : Fin n → ℝ), d.expect z = 0 →
        (∀ i, w + z i ∈ I) → d.expect (fun i ↦ u (w + z i)) ≤ u w :=
  lotteryRiskAverse_iff_forall_expect_const_add_le hI

example {α V : Type*} [Fintype α] [AddCommMonoid V] [Module ℝ V] (d : FinDist α) (c : V)
    (f : α → V) : d.expect (fun a ↦ c + f a) = c + d.expect f :=
  d.expect_const_add c f

/-! ### Certainty equivalents and risk premia of probability laws -/

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {c : ℝ} :
    IsLawCertaintyEquivalent u I μ c ↔
      c ∈ I ∧ MeasureTheory.Integrable u (μ : MeasureTheory.Measure ℝ) ∧
        u c = ∫ w, u w ∂(μ : MeasureTheory.Measure ℝ) :=
  Iff.rfl

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {π : ℝ} :
    IsLawRiskPremium u I μ π ↔
      MeasureTheory.Integrable (fun w : ℝ ↦ w) (μ : MeasureTheory.Measure ℝ) ∧
        IsLawCertaintyEquivalent u I μ ((∫ w, w ∂(μ : MeasureTheory.Measure ℝ)) - π) :=
  Iff.rfl

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {π : ℝ}
    (hπ : IsLawRiskPremium u I μ π) :
    IsLawCertaintyEquivalent u I μ ((∫ w, w ∂(μ : MeasureTheory.Measure ℝ)) - π) :=
  hπ.isLawCertaintyEquivalent

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {c : ℝ}
    (hμ : MeasureTheory.Integrable (fun w : ℝ ↦ w) (μ : MeasureTheory.Measure ℝ))
    (hc : IsLawCertaintyEquivalent u I μ c) :
    IsLawRiskPremium u I μ ((∫ w, w ∂(μ : MeasureTheory.Measure ℝ)) - c) :=
  hc.isLawRiskPremium hμ

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {c : ℝ}
    (hμ : MeasureTheory.Integrable (fun w : ℝ ↦ w) (μ : MeasureTheory.Measure ℝ)) :
    IsLawCertaintyEquivalent u I μ c ↔
      IsLawRiskPremium u I μ ((∫ w, w ∂(μ : MeasureTheory.Measure ℝ)) - c) :=
  isLawCertaintyEquivalent_iff_isLawRiskPremium_integral_sub hμ

example {u : ℝ → ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b)
    (hu : ContinuousOn u (Set.Icc a b)) :
    MeasureTheory.Integrable u (μ : MeasureTheory.Measure ℝ) :=
  hμ.integrable_of_continuousOn hu

example {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b) :
    ∫ w, w ∂(μ : MeasureTheory.Measure ℝ) ∈ Set.Icc a b :=
  hμ.integral_id_mem_Icc

example {u : ℝ → ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b))
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃ c, IsLawCertaintyEquivalent u (Set.Icc a b) μ c :=
  exists_isLawCertaintyEquivalent hu hμ

example {u : ℝ → ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b))
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃ π, IsLawRiskPremium u (Set.Icc a b) μ π :=
  exists_isLawRiskPremium hu hμ

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ}
    (hI : Convex ℝ I) (hu : ContinuousOn u I) (hμ : ∀ᵐ w ∂(μ : MeasureTheory.Measure ℝ), w ∈ I)
    (hint : MeasureTheory.Integrable u (μ : MeasureTheory.Measure ℝ)) :
    ∃ c, IsLawCertaintyEquivalent u I μ c :=
  exists_isLawCertaintyEquivalent_of_convex hI hu hμ hint

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ}
    (hI : Convex ℝ I) (hu : ContinuousOn u I) (hμ : ∀ᵐ w ∂(μ : MeasureTheory.Measure ℝ), w ∈ I)
    (hint : MeasureTheory.Integrable u (μ : MeasureTheory.Measure ℝ))
    (hmean : MeasureTheory.Integrable id (μ : MeasureTheory.Measure ℝ)) :
    ∃ π, IsLawRiskPremium u I μ π :=
  exists_isLawRiskPremium_of_convex hI hu hμ hint hmean

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} (hu : Set.InjOn u I)
    {c₁ c₂ : ℝ} (h₁ : IsLawCertaintyEquivalent u I μ c₁)
    (h₂ : IsLawCertaintyEquivalent u I μ c₂) : c₁ = c₂ :=
  h₁.eq_of_injOn hu h₂

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} (hu : Set.InjOn u I)
    {π₁ π₂ : ℝ} (h₁ : IsLawRiskPremium u I μ π₁) (h₂ : IsLawRiskPremium u I μ π₂) : π₁ = π₂ :=
  h₁.eq_of_injOn hu h₂

example {u : ℝ → ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hinj : Set.InjOn u (Set.Icc a b))
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃! c, IsLawCertaintyEquivalent u (Set.Icc a b) μ c :=
  existsUnique_isLawCertaintyEquivalent hu hinj hμ

example {u : ℝ → ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hinj : Set.InjOn u (Set.Icc a b))
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b) :
    ∃! π, IsLawRiskPremium u (Set.Icc a b) μ π :=
  existsUnique_isLawRiskPremium hu hinj hμ

example {u : ℝ → ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hconc : ConcaveOn ℝ (Set.Icc a b) u)
    (hmono : StrictMonoOn u (Set.Icc a b))
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b) {c : ℝ}
    (hc : IsLawCertaintyEquivalent u (Set.Icc a b) μ c) :
    c ≤ ∫ w, w ∂(μ : MeasureTheory.Measure ℝ) :=
  hc.le_integral hu hconc hmono hμ

example {u : ℝ → ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hconc : ConcaveOn ℝ (Set.Icc a b) u)
    (hmono : StrictMonoOn u (Set.Icc a b))
    (hμ : MathEconLib.ValueDistribution.IsSupportedOnInterval μ a b) {π : ℝ}
    (hπ : IsLawRiskPremium u (Set.Icc a b) μ π) : 0 ≤ π :=
  hπ.nonneg hu hconc hmono hμ

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {c : ℝ}
    (hu : ContinuousOn u I) (hconc : ConcaveOn ℝ I u) (hmono : StrictMonoOn u I)
    (hI : IsClosed I) (hμ : ∀ᵐ w ∂(μ : MeasureTheory.Measure ℝ), w ∈ I)
    (hint : MeasureTheory.Integrable id (μ : MeasureTheory.Measure ℝ))
    (hc : IsLawCertaintyEquivalent u I μ c) : c ≤ ∫ w, w ∂(μ : MeasureTheory.Measure ℝ) :=
  hc.le_integral_of_isClosed hu hconc hmono hI hμ hint

example {u : ℝ → ℝ} {I : Set ℝ} {μ : MeasureTheory.ProbabilityMeasure ℝ} {π : ℝ}
    (hu : ContinuousOn u I) (hconc : ConcaveOn ℝ I u) (hmono : StrictMonoOn u I)
    (hI : IsClosed I) (hμ : ∀ᵐ w ∂(μ : MeasureTheory.Measure ℝ), w ∈ I)
    (hπ : IsLawRiskPremium u I μ π) : 0 ≤ π :=
  hπ.nonneg_of_isClosed hu hconc hmono hI hμ

-- The law of a finite lottery: no measurable structure on the labels and no regularity of `u`.
example {α : Type*} [Fintype α] (d : FinDist α) (x : α → ℝ) :
    (d.outcomeLaw x : MeasureTheory.Measure ℝ) =
      ∑ a, ENNReal.ofReal (d.pmf a) • MeasureTheory.Measure.dirac (x a) :=
  d.toMeasure_outcomeLaw x

example {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (d : FinDist α)
    (x : α → ℝ) :
    MeasureTheory.Measure.map x d.toMeasure = (d.outcomeLaw x : MeasureTheory.Measure ℝ) :=
  d.map_toMeasure_eq_outcomeLaw x

example {α : Type*} [Fintype α] (d : FinDist α) (x : α → ℝ) (u : ℝ → ℝ) :
    MeasureTheory.Integrable u (d.outcomeLaw x : MeasureTheory.Measure ℝ) :=
  d.integrable_outcomeLaw x u

example {α : Type*} [Fintype α] (d : FinDist α) (x : α → ℝ) (u : ℝ → ℝ) :
    ∫ t, u t ∂(d.outcomeLaw x : MeasureTheory.Measure ℝ) = d.expect (u ∘ x) :=
  d.integral_outcomeLaw x u

example {α : Type*} [Fintype α] (d : FinDist α) (x : α → ℝ) :
    ∫ t, t ∂(d.outcomeLaw x : MeasureTheory.Measure ℝ) = d.expect x :=
  d.integral_id_outcomeLaw x

example {α : Type*} [Fintype α] (d : FinDist α) (x : α → ℝ) (s : Set ℝ) :
    (∀ᵐ t ∂(d.outcomeLaw x : MeasureTheory.Measure ℝ), t ∈ s) ↔ ∀ a, 0 < d.pmf a → x a ∈ s :=
  d.ae_outcomeLaw_iff x s

-- Exact agreement with the finite predicates, for an arbitrary utility and domain.
example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ} {c : ℝ} :
    IsLawCertaintyEquivalent u I (d.outcomeLaw x) c ↔ IsCertaintyEquivalent u I d x c :=
  isLawCertaintyEquivalent_outcomeLaw_iff

example {α : Type*} [Fintype α] {u : ℝ → ℝ} {I : Set ℝ} {d : FinDist α} {x : α → ℝ} {π : ℝ} :
    IsLawRiskPremium u I (d.outcomeLaw x) π ↔ IsRiskPremium u I d x π :=
  isLawRiskPremium_outcomeLaw_iff

example {α : Type*} [Fintype α] {d : FinDist α} {x : α → ℝ} {a b : ℝ} :
    MathEconLib.ValueDistribution.IsSupportedOnInterval (d.outcomeLaw x) a b ↔
      ∀ i, 0 < d.pmf i → x i ∈ Set.Icc a b :=
  isSupportedOnInterval_outcomeLaw_iff

end DecisionCompatibility
