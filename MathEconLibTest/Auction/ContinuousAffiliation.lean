/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

public import MathEconLib.Auction.Affiliation.CondExpGeneral
public import MathEconLib.Auction.Affiliation.CondMLR
public import MathEconLibExamples.Auction.Affiliation.OwnSignal

/-!
# Continuous affiliation: statement pins and the own-signal example

The pins fix the statements of the single-observed-signal comparison: the cross-multiplied
inequality, its division form on the set of positive denominators, and the frozen-coordinate
inequality. They are pointwise in the given weights and mention no probability law.

The example checks import `MathEconLibExamples.Auction.Affiliation.OwnSignal` and restate its
conclusions, including two numerical values of the slice average.
-/

@[expose] public section

namespace MathEconLibTest.ContinuousAffiliation

open MeasureTheory MathEconLib MathEconLib.Auction.Affiliation
open scoped Function

/-! ## Statement pins -/

example : ∀ {n : ℕ} (μ : Measure ℝ) (f g : (Fin n → ℝ) → ℝ) (i : Fin n) (t : ℝ),
    condNumer μ f g i t = marginalList μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) (rivals i) 0 :=
  fun _ _ _ _ _ => rfl

example : ∀ {n : ℕ} (μ : Measure ℝ) (f : (Fin n → ℝ) → ℝ) (i : Fin n) (t : ℝ),
    condDenom μ f i t = marginalList μ (fun z => f (z[i ↦ t])) (rivals i) 0 :=
  fun _ _ _ _ => rfl

example : ∀ {n : ℕ} (μ : Measure ℝ) (F : (Fin n → ℝ) → ℝ) (j : Fin n) (l : List (Fin n))
    (x : Fin n → ℝ),
    marginalList μ F (j :: l) x = marginalList μ (fun y => ∫ s, F (y[j ↦ s]) ∂μ) l x :=
  fun _ _ _ _ _ => rfl

example : ∀ {n : ℕ} (i j : Fin n), j ∈ rivals i ↔ j ≠ i := @mem_rivals_iff

example : ∀ {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {f g : (Fin n → ℝ) → ℝ},
    Affiliated f → 0 ≤ f → Monotone g → 0 ≤ g → ∀ (i : Fin n) {t t' : ℝ}, t ≤ t' →
    FibreIntegrable μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) (rivals i) →
    FibreIntegrable μ (fun z => f (z[i ↦ t'])) (rivals i) →
    FibreIntegrable μ (fun z => f (z[i ↦ t])) (rivals i) →
    FibreIntegrable μ (fun z => g (z[i ↦ t']) * f (z[i ↦ t'])) (rivals i) →
    condNumer μ f g i t * condDenom μ f i t' ≤ condDenom μ f i t * condNumer μ f g i t' :=
  @Affiliated.condNumer_mul_condDenom_le

example : ∀ {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {f g : (Fin n → ℝ) → ℝ},
    Affiliated f → 0 ≤ f → Monotone g → 0 ≤ g → ∀ (i : Fin n),
    (∀ t : ℝ, FibreIntegrable μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) (rivals i)) →
    (∀ t : ℝ, FibreIntegrable μ (fun z => f (z[i ↦ t])) (rivals i)) →
    MonotoneOn (fun t => condNumer μ f g i t / condDenom μ f i t)
      {t : ℝ | 0 < condDenom μ f i t} :=
  @Affiliated.monotoneOn_condExp

example : ∀ {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {f g : (Fin n → ℝ) → ℝ},
    Affiliated f → 0 ≤ f → Monotone g → ∀ {m : ℝ}, (∀ y, m ≤ g y) → ∀ (i : Fin n) {t t' : ℝ},
    t ≤ t' →
    FibreIntegrable μ (fun z => g (z[i ↦ t]) * f (z[i ↦ t])) (rivals i) →
    FibreIntegrable μ (fun z => f (z[i ↦ t'])) (rivals i) →
    FibreIntegrable μ (fun z => f (z[i ↦ t])) (rivals i) →
    FibreIntegrable μ (fun z => g (z[i ↦ t']) * f (z[i ↦ t'])) (rivals i) →
    condNumer μ f g i t * condDenom μ f i t' ≤ condDenom μ f i t * condNumer μ f g i t' :=
  @Affiliated.condNumer_mul_condDenom_le_of_bddBelow

example : ∀ {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ] {f g : (Fin n → ℝ) → ℝ},
    Affiliated f → 0 ≤ f → Monotone g → ∀ (i j : Fin n) (x : Fin n → ℝ) {t t' : ℝ},
    t ≤ t' →
    Integrable (fun y => f (x[i ↦ t][j ↦ y])) μ →
    Integrable (fun y => f (x[i ↦ t'][j ↦ y])) μ →
    Integrable (fun y => g (x[i ↦ t][j ↦ y]) * f (x[i ↦ t][j ↦ y])) μ →
    Integrable (fun y => g (x[i ↦ t][j ↦ y]) * f (x[i ↦ t'][j ↦ y])) μ →
    Integrable (fun y => g (x[i ↦ t'][j ↦ y]) * f (x[i ↦ t'][j ↦ y])) μ →
    (∫ y, g (x[i ↦ t][j ↦ y]) * f (x[i ↦ t][j ↦ y]) ∂μ) * (∫ y, f (x[i ↦ t'][j ↦ y]) ∂μ) ≤
      (∫ y, g (x[i ↦ t'][j ↦ y]) * f (x[i ↦ t'][j ↦ y]) ∂μ) * (∫ y, f (x[i ↦ t][j ↦ y]) ∂μ) :=
  @Affiliated.integral_mul_integral_le

/-! ## The own-signal example -/

section OwnSignal

open MathEconLibExamples.Auction.Affiliation.OwnSignal

example : Affiliated lowWeights := lowWeights_affiliated

example : ¬ ∃ g, Factors lowWeights g := lowWeights_not_factors

example {z : Fin 3 → ℝ} (hz : ∀ k, z k ∈ Set.Icc (0 : ℝ) 1) : payoff z = z 2 :=
  payoff_eq (hz 2).1

example {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : condDenom volume lowWeights 0 t = t :=
  condDenom_eq ht

example {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condNumer volume lowWeights payoff 0 t = t ^ 2 / 2 :=
  condNumer_eq ht

example {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    condNumer volume lowWeights payoff 0 t / condDenom volume lowWeights 0 t = t / 2 :=
  sliceAverage_eq ht

example : MonotoneOn
    (fun t => condNumer volume lowWeights payoff 0 t / condDenom volume lowWeights 0 t)
    (Set.Ioc (0 : ℝ) 1) :=
  monotoneOn_sliceAverage

/-- The slice average at `1 / 2` is `1 / 4`. -/
example : condNumer volume lowWeights payoff 0 (1 / 2) / condDenom volume lowWeights 0 (1 / 2)
    = 1 / 4 := by
  rw [sliceAverage_eq ⟨by norm_num, by norm_num⟩]; norm_num

/-- The slice average at `1` is `1 / 2`. -/
example : condNumer volume lowWeights payoff 0 1 / condDenom volume lowWeights 0 1 = 1 / 2 :=
  sliceAverage_eq ⟨by norm_num, le_rfl⟩

/-- The comparison is silent off the unit interval and at `0`: the denominator vanishes there,
so these observed values are outside the set on which monotonicity is asserted. -/
example : (2 : ℝ) ∉ {t : ℝ | 0 < condDenom volume lowWeights 0 t} ∧
    (0 : ℝ) ∉ {t : ℝ | 0 < condDenom volume lowWeights 0 t} := by
  rw [setOf_condDenom_pos]
  constructor <;> simp

/-- The monotone conclusion follows from the closed form alone, which checks the direction of
the theorem independently. -/
example {s t : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hst : s ≤ t) :
    condNumer volume lowWeights payoff 0 s / condDenom volume lowWeights 0 s
      ≤ condNumer volume lowWeights payoff 0 t / condDenom volume lowWeights 0 t := by
  rw [sliceAverage_eq hs, sliceAverage_eq ht]
  linarith

end OwnSignal

end MathEconLibTest.ContinuousAffiliation
