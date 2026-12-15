/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One generation of the Galor–Weil economy

The state records adult schooling `e`, inherited innovation `g`, effective land per
worker `x` and adult population `L`. A conditional fixed point holds the first three
coordinates constant while population follows its own law.

Galor and Weil, AER 2000, equations (6), (8) and (10)–(16).
g is a net technology growth rate. E is the schooling response. P.innov can
ignore L for the conditional system (A3). No path uses an imposed switching date.
Only states with z > c can support a positive next population.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

structure Model where
  α : ℝ
  γ : ℝ
  c : ℝ
  q : ℝ
  u : ℝ
  h : ℝ → ℝ → ℝ
  E : ℝ → ℝ
  innov : ℝ → ℝ → ℝ

structure State where
  e : ℝ
  g : ℝ
  x : ℝ
  L : ℝ

def Model.Regular (P : Model) : Prop :=
  0 < P.α ∧ P.α < 1 ∧ 0 < P.γ ∧ P.γ < 1 ∧ 0 < P.c ∧ 0 < P.q ∧ 0 < P.u ∧
  (∀ e g : ℝ, 0 ≤ e → 0 ≤ g → 0 < P.h e g) ∧
  (∀ g : ℝ, 0 ≤ g → 0 ≤ P.E g) ∧
  (∀ e L : ℝ, 0 ≤ e → 0 < L → 0 ≤ P.innov e L)

def cost (P : Model) (e : ℝ) := P.q + P.u * e
def z (P : Model) (s : State) := (P.h s.e s.g) ^ P.α * s.x ^ (1 - P.α)
def time (P : Model) (y : ℝ) := min P.γ (1 - P.c / y)
def frontier (P : Model) := P.c / (1 - P.γ)
def rate (P : Model) (s : State) := P.innov s.e s.L
def school (P : Model) (s : State) := P.E (rate P s)
def births (P : Model) (s : State) := time P (z P s) / cost P (school P s)
def need (P : Model) (s : State) := (1 + rate P s) * cost P (school P s)
def viable (P : Model) (s : State) : Prop :=
  0 ≤ s.e ∧ 0 ≤ s.g ∧ 0 < s.x ∧ 0 < s.L ∧ P.c < z P s

def step (P : Model) (s : State) : State :=
  ⟨school P s, rate P s, (1 + rate P s) / births P s * s.x, births P s * s.L⟩

def path (P : Model) (s : State) (t : ℕ) := (step P)^[t] s

theorem path_step (P : Model) (s : State) (t : ℕ) :
    path P s (t + 1) = step P (path P s t) := Function.iterate_succ_apply' _ _ _

variable {P : Model} {s : State}

theorem positive (h : P.Regular) (v : viable P s) :
    0 < time P (z P s) ∧ 0 < cost P (school P s) ∧
    0 < births P s ∧ 0 < need P s := by
  obtain ⟨_, _, hγ, _, hc, hq, hu, _, he, hi⟩ := h
  have hg : 0 ≤ rate P s := hi s.e s.L v.1 v.2.2.2.1
  have hz := v.2.2.2.2
  have ht : 0 < time P (z P s) :=
    lt_min hγ (sub_pos.mpr ((div_lt_one (hc.trans hz)).2 hz))
  have hk : 0 < cost P (school P s) := add_pos_of_pos_of_nonneg hq
    (mul_nonneg hu.le (he _ hg))
  exact ⟨ht, hk, div_pos ht hk, mul_pos (by linarith) hk⟩

theorem step_resources (h : P.Regular) (v : viable P s) :
    (step P s).x = need P s / time P (z P s) * s.x := by
  obtain ⟨ht, hk, _, _⟩ := positive h v
  change _ / (time P (z P s) / cost P (school P s)) * s.x = _
  unfold need
  rw [div_div_eq_mul_div]

theorem resource_sign (h : P.Regular) (v : viable P s) :
    (s.x < (step P s).x ↔ time P (z P s) < need P s) ∧
    ((step P s).x = s.x ↔ time P (z P s) = need P s) ∧
    ((step P s).x < s.x ↔ need P s < time P (z P s)) := by
  have ht := (positive h v).1
  have hx := v.2.2.1
  rw [step_resources h v]
  constructor
  · rw [lt_mul_iff_one_lt_left hx, one_lt_div ht]
  constructor
  · rw [mul_eq_right₀ hx.ne', div_eq_one_iff_eq ht.ne', eq_comm]
  · rw [mul_lt_iff_lt_one_left hx, div_lt_one ht]

theorem frontier_iff (h : P.Regular) {y : ℝ} (hy : 0 < y) :
    frontier P ≤ y ↔ P.γ ≤ 1 - P.c / y := by
  have hg := h.2.2.2.1
  rw [frontier, div_le_iff₀ (by linarith : 0 < 1 - P.γ), le_sub_comm, div_le_iff₀ hy, mul_comm]

/-- All conditional resource steady states, including the boundary ray. -/
theorem stationary_resources (h : P.Regular) (v : viable P s) :
    (step P s).x = s.x ↔
    (need P s < P.γ ∧ z P s = P.c / (1 - need P s)) ∨
    (need P s = P.γ ∧ frontier P ≤ z P s) := by
  have hg := h.2.2.2.1
  have hz := h.2.2.2.2.1.trans v.2.2.2.2
  rw [(resource_sign h v).2.1, time, frontier_iff h hz]
  by_cases ha : P.γ ≤ 1 - P.c / z P s
  · rw [min_eq_left ha]
    constructor
    · exact fun he => Or.inr ⟨he.symm, ha⟩
    · rintro (⟨hlo, he⟩|⟨he, _⟩)
      · rw [eq_div_iff (by linarith : 1 - need P s ≠ 0)] at he
        have hh : P.c / z P s = 1 - need P s := (div_eq_iff hz.ne').2 (by linarith)
        linarith
      · exact he.symm
  · rw [min_eq_right (le_of_not_ge ha)]
    constructor
    · intro he
      have hl : need P s < P.γ := he ▸ lt_of_not_ge ha
      refine Or.inl ⟨hl, (eq_div_iff (by linarith : 1 - need P s ≠ 0)).2 ?_⟩
      have hf : P.c / z P s = 1 - need P s := by linarith
      linarith [(div_eq_iff hz.ne').1 hf]
    · rintro (⟨hl, he⟩|⟨_, hbad⟩)
      · rw [eq_div_iff (by linarith : 1 - need P s ≠ 0)] at he
        have hh : P.c / z P s = 1 - need P s := (div_eq_iff hz.ne').2 (by linarith)
        linarith
      · exact (ha hbad).elim

/-- Conditional stationarity holds L fixed in innovation, but not in accounting. -/
def conditionalFixed (P : Model) (s : State) : Prop :=
  (step P s).e = s.e ∧ (step P s).g = s.g ∧ (step P s).x = s.x

theorem conditional_iff (h : P.Regular) (v : viable P s) :
    conditionalFixed P s ↔
    P.E (rate P s) = s.e ∧ rate P s = s.g ∧
    ((need P s < P.γ ∧ z P s = P.c / (1 - need P s)) ∨
      (need P s = P.γ ∧ frontier P ≤ z P s)) := by
  rw [conditionalFixed, stationary_resources h v]
  rfl

theorem accumulation (h : P.Regular) (v : viable P s) :
    (step P s).x * (step P s).L = (1 + rate P s) * (s.x * s.L) := by
  have hn := (positive h v).2.2.1
  change (1 + rate P s) / births P s * s.x * (births P s * s.L) = _
  field_simp

theorem no_full_fixed (h : P.Regular) (v : viable P s) (hg : 0 < rate P s) :
    step P s ≠ s := by
  have hp := mul_pos v.2.2.1 v.2.2.2.1
  have ha := accumulation h v
  intro he
  rw [he] at ha
  nlinarith [mul_pos hg hp]

end MathEconLibExamples.Macroeconomics.GalorWeil
end
