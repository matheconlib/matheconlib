/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import MathEconLib

/-!
# Lorenz curves of finite distributions: API pins

This client imports only the public `MathEconLib` umbrella. The pins fix the statements proposed
in #588: the shape of the bottom mass and of the Lorenz curve, the quantile bound, the stacked
bound and its sharpness. Each pin restates the declaration and applies it, so a change of
hypotheses or conclusion turns this file red.

The inference-energy application lives in `MathEconLibExamples/Probability/Lorenz.lean`.
-/

open MathEconLib.Probability

namespace MathEconLibTest.FinDistLorenz

variable {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ)

/-! ## Shape -/

example {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w ∈ d.partialWeights p, d.bottomMass f p = ∑ a, w a * f a :=
  d.exists_mem_partialWeights_bottomMass_eq f hp

example : d.bottomMass f 0 = 0 := d.bottomMass_zero f

example : d.bottomMass f 1 = d.expect f := d.bottomMass_one f

example {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : d.bottomMass f p ≤ p * d.expect f :=
  d.bottomMass_le_mul_expect f hp

example : ConvexOn ℝ (Set.Icc 0 1) (d.bottomMass f) := d.convexOn_bottomMass f

example (hf : ∀ a, 0 ≤ f a) : MonotoneOn (d.bottomMass f) (Set.Icc 0 1) :=
  d.monotoneOn_bottomMass f hf

example : d.lorenz f 0 = 0 := d.lorenz_zero f

example (hμ : d.expect f ≠ 0) : d.lorenz f 1 = 1 := d.lorenz_one f hμ

example (hμ : 0 ≤ d.expect f) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : d.lorenz f p ≤ p :=
  d.lorenz_le_self f hμ hp

example (hμ : 0 ≤ d.expect f) : ConvexOn ℝ (Set.Icc 0 1) (d.lorenz f) := d.convexOn_lorenz f hμ

example (hf : ∀ a, 0 ≤ f a) : MonotoneOn (d.lorenz f) (Set.Icc 0 1) := d.monotoneOn_lorenz f hf

/-! ## Quantile bounds -/

example {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ d.probEvent {a | f a ≤ q}) :
    d.bottomMass f p ≤ p * q :=
  d.bottomMass_le_of_quantile f hp hq

example {p₁ p₂ q₂ : ℝ} (hp₁ : 0 ≤ p₁) (h₁₂ : p₁ ≤ p₂) (hq : p₂ ≤ d.probEvent {a | f a ≤ q₂}) :
    d.bottomMass f p₂ ≤ d.bottomMass f p₁ + (p₂ - p₁) * q₂ :=
  d.bottomMass_le_add f hp₁ h₁₂ hq

example (hμ : 0 < d.expect f) {p q : ℕ → ℝ} (h0 : p 0 = 0) (n : ℕ)
    (hp : ∀ i < n, p i ≤ p (i + 1)) (hq : ∀ i < n, p (i + 1) ≤ d.probEvent {a | f a ≤ q i}) :
    1 - (∑ i ∈ Finset.range n, (p (i + 1) - p i) * q i) / d.expect f ≤ 1 - d.lorenz f (p n) :=
  d.one_sub_sum_div_le_one_sub_lorenz f hμ h0 n hp hq

/-! ## Fractional cutoff and relocated event bounds -/

example {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    p * t - d.expect (fun a ↦ max (t - f a) 0) ≤ d.bottomMass f p :=
  d.mul_sub_expect_hinge_le_bottomMass f hp t

example {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t : ℝ, d.probEvent {a | f a < t} ≤ p ∧ p ≤ d.probEvent {a | f a ≤ t} :=
  d.exists_bottomMass_cutoff f hp

example {β : Type*} [LinearOrder β] (g : α → β) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a ∈ d.support, d.probEvent {b | g b < g a} ≤ p ∧ p ≤ d.probEvent {b | g b ≤ g a} ∧
      (0 < p → d.probEvent {b | g b < g a} < p) :=
  d.exists_probEvent_cutoff_on_support g hp

example {p t : ℝ} (hl : d.probEvent {a | f a < t} ≤ p)
    (hu : p ≤ d.probEvent {a | f a ≤ t}) :
    d.bottomMass f p = p * t - d.expect (fun a ↦ max (t - f a) 0) :=
  d.bottomMass_cutoff_eq f hl hu

example (e : Set α) [DecidablePred (· ∈ e)] : d.probEvent e ≤ 1 :=
  d.probEvent_le_one e

example {e e' : Set α} [DecidablePred (· ∈ e)] [DecidablePred (· ∈ e')]
    (h : e ⊆ e') : d.probEvent e ≤ d.probEvent e' :=
  d.probEvent_mono h

/-! ## Sharpness -/

example {s : Set α} [DecidablePred (· ∈ s)] {t : ℝ} (hs : ∀ a ∈ s, f a ≤ t)
    (hsc : ∀ a ∉ s, t ≤ f a) :
    d.bottomMass f (d.probEvent s) = ∑ a, if a ∈ s then d a * f a else 0 :=
  d.bottomMass_probEvent_eq f hs hsc

example {p q : ℕ → ℝ} {μ : ℝ} (h0 : p 0 = 0) (n : ℕ) (hp : ∀ i < n, p i ≤ p (i + 1))
    (hpn : p n < 1) (hq : ∀ i j, i ≤ j → j < n → q i ≤ q j)
    (hμ : ∀ j < n, q j ≤ (μ - ∑ i ∈ Finset.range n, (p (i + 1) - p i) * q i) / (1 - p n)) :
    ∃ (d : FinDist (Fin (n + 1))) (f : Fin (n + 1) → ℝ), d.expect f = μ ∧
      (∀ j < n, p (j + 1) ≤ d.probEvent {a | f a ≤ q j}) ∧
      d.bottomMass f (p n) = ∑ i ∈ Finset.range n, (p (i + 1) - p i) * q i ∧
      1 - d.lorenz f (p n) = 1 - (∑ i ∈ Finset.range n, (p (i + 1) - p i) * q i) / μ :=
  FinDist.exists_one_sub_lorenz_eq_of_quantiles h0 n hp hpn hq hμ

/-! ## A boundary case -/

/-- A sure outcome has a diagonal Lorenz curve: the bottom `p` carries `p` times the mean. Here
`f` is constant on the single outcome of `Unit`. -/
example (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (FinDist.pure () : FinDist Unit).bottomMass (fun _ ↦ 1) p = p := by
  obtain ⟨w, ⟨-, -, hws⟩, hB⟩ :=
    (FinDist.pure () : FinDist Unit).exists_mem_partialWeights_bottomMass_eq (fun _ ↦ 1) hp
  simpa [hB] using hws

end MathEconLibTest.FinDistLorenz
