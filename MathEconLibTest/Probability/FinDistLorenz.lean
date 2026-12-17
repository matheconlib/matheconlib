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

example {p t : ℝ} (hl : d.probEvent {a | f a < t} ≤ p)
    (hu : p ≤ d.probEvent {a | f a ≤ t}) :
    d.bottomMass f p = p * t - d.expect (fun a ↦ max (t - f a) 0) :=
  d.bottomMass_cutoff_eq f hl hu

example (e : Set α) [DecidablePred (· ∈ e)] : d.probEvent e ≤ 1 :=
  d.probEvent_le_one e

example {e e' : Set α} [DecidablePred (· ∈ e)] [DecidablePred (· ∈ e')]
    (h : e ⊆ e') : d.probEvent e ≤ d.probEvent e' :=
  d.probEvent_mono h

/-! ## Lorenz and convex order -/

section Order

variable {β : Type*} [Fintype β] (e : FinDist β) (g : β → ℝ)

example {ι V : Type*} [AddCommMonoid V] [Module ℝ V] (s : Finset ι) (x : ι → α → V) :
    d.expect (fun a ↦ ∑ i ∈ s, x i a) = ∑ i ∈ s, d.expect (x i) :=
  d.expect_finset_sum s x

example :
    FinDist.IncreasingConcaveLE d f e g ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1, d.bottomMass f p ≤ e.bottomMass g p :=
  FinDist.increasingConcaveLE_iff_bottomMass_le

example (hm : d.expect f = e.expect g) :
    FinDist.IncreasingConcaveLE d f e g ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → e.expect (φ ∘ g) ≤ d.expect (φ ∘ f) :=
  FinDist.increasingConcaveLE_iff_expect_convex_ge hm

example (hμ : 0 < d.expect f) (hm : d.expect f = e.expect g) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, d.lorenz f p ≤ e.lorenz g p) ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → e.expect (φ ∘ g) ≤ d.expect (φ ∘ f) :=
  FinDist.lorenz_le_iff_expect_convex_ge hμ hm

example (hf : 0 < d.expect f) (hg : 0 < e.expect g) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, d.lorenz f p ≤ e.lorenz g p) ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
        e.expect (fun b ↦ φ (g b / e.expect g)) ≤ d.expect (fun a ↦ φ (f a / d.expect f)) :=
  FinDist.lorenz_le_iff_expect_convex_normalized_ge hf hg

end Order

/-- The comparison normalizes a fair coin on `0` and `4` and the sure payoff `1` by their
respective means, `2` and `1`, before applying convexity. -/
example :
    ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (FinDist.uniform : FinDist (Fin 2)).lorenz (![0, 4] : Fin 2 → ℝ) p ≤
        (FinDist.pure ()).lorenz (fun _ ↦ 1) p := by
  have hmean : (FinDist.uniform : FinDist (Fin 2)).expect (![0, 4] : Fin 2 → ℝ) = 2 := by
    norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two]
  refine (FinDist.lorenz_le_iff_expect_convex_normalized_ge (by rw [hmean]; norm_num)
    (by rw [FinDist.expect_pure]; norm_num)).mpr ?_
  intro φ hφ
  have hmid := hφ.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num)
  norm_num [hmean, FinDist.expect_pure, FinDist.expect_eq_sum, Fin.sum_univ_two] at *
  linarith

/-! ## Component means -/

example {β : Type*} [Fintype β] (weights : FinDist β) (components : β → FinDist α) :
    FinDist.IncreasingConcaveLE (weights.finMixture components) f weights
      (fun b ↦ (components b).expect f) :=
  FinDist.increasingConcaveLE_finMixture_expect weights components f

example {β : Type*} [Fintype β] (weights : FinDist β) (components : β → FinDist α)
    (hμ : 0 < (weights.finMixture components).expect f) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (weights.finMixture components).lorenz f p ≤ weights.lorenz (fun b ↦ (components b).expect f) p :=
  FinDist.lorenz_finMixture_le_lorenz_expect weights components f hμ hp

/-- With weights `3/4` and `1/4`, a fair coin on `0, 4` and a sure `4` give a mixture with
mean `5/2`. Compressing the components to `2` and `4` raises its Lorenz curve. -/
example :
    let w := FinDist.mixture ⟨3 / 4, by norm_num, by norm_num⟩ (FinDist.pure true) (FinDist.pure false)
    let K : Bool → FinDist (Fin 2) := fun b ↦ if b then FinDist.uniform else FinDist.pure 1
    let x : Fin 2 → ℝ := ![0, 4]
    ∀ p ∈ Set.Icc (0 : ℝ) 1,
      (w.finMixture K).lorenz x p ≤ w.lorenz (fun b ↦ (K b).expect x) p := by
  intro w K x p hp
  have hm : (w.finMixture K).expect x = 5 / 2 := by
    simp only [w, FinDist.expect_finMixture, FinDist.expect_mixture, FinDist.expect_pure, K,
      x, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two]
  exact FinDist.lorenz_finMixture_le_lorenz_expect w K x (by rw [hm]; norm_num) hp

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
