/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.IndustryLimit
public import MathEconLibExamples.Competition.Organizer
import Mathlib.Tactic.Linarith

/-!
# From replacement contracts to market concentration

Imas, Koh and Legg, *Organizing Intelligence* (2026), Appendix B and
Proposition 3, https://arxiv.org/abs/2611.05417. Optimal intensities are
tested against every nonnegative intensity, including inactivity. Menus
encode implementability at each output. We do not construct a measurable
assignment of producers or prove the existence of a supporting menu.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Organizer

open MeasureTheory Industry ScaleConcentration
open scoped Topology

/-- Profit maximization at a fixed recipe and intensity. -/
def Optimal (margin x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ y : ℝ, 0 ≤ y → y * margin ≤ x * margin

/-- The one-unit expansion and shutdown tests are jointly sufficient. -/
theorem optimal_iff (m x : ℝ) :
    Optimal m x ↔ 0 ≤ x ∧ m ≤ 0 ∧ x * m = 0 := by
  constructor
  · rintro ⟨hx, h⟩
    have hm : m ≤ 0 := by linarith [h (x + 1) (by linarith)]
    exact ⟨hx, hm, le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx hm)
      (by linarith [h 0 le_rfl])⟩
  · rintro ⟨hx, hm, he⟩
    exact ⟨hx, fun y hy ↦ (mul_nonpos_of_nonneg_of_nonpos hy hm).trans he.ge⟩

/-- Optimal labor supply is complementary slackness at a nonnegative premium. -/
theorem labor_iff {w h H : ℝ} (hw : 0 ≤ w) (hh : h ∈ Set.Icc (0 : ℝ) H) :
    (∀ y ∈ Set.Icc (0 : ℝ) H, w * y ≤ w * h) ↔ w * (H - h) = 0 := by
  constructor
  · intro he
    linarith [he H ⟨hh.1.trans hh.2, le_rfl⟩, mul_le_mul_of_nonneg_left hh.2 hw]
  · intro he y hy
    linarith [mul_le_mul_of_nonneg_left hy.2 hw]

variable {I F : Type*} [Fintype I] [MeasurableSpace F] {T : Technology F}

/-- Quantities and allocations before imposing welfare optimality. Atomistic
production uses bounded productivity, just as in Industry.Markets. -/
structure Sequence (I : Type*) [Fintype I] (T : Technology F) where
  menu : ℕ → Menu I
  deal : ℕ → Deal I
  stable : ∀ n, (deal n).Stable (menu n)
  μ : ℕ → Measure F
  s : ℕ → F → ℝ
  atom : ℕ → ℝ
  payment : ℕ → ℝ
  D : ℝ
  shares : ∀ n, Shares (μ n) (s n)
  total : ∀ n, 0 ≤ (deal n).plan.output
  account : ∀ n, ∀ᵐ i ∂(μ n), (deal n).plan.output * s n i = T.q i
  finite : ∀ n, Integrable T.cost (μ n)
  atom_nonneg : ∀ n, 0 ≤ atom n
  productivity : 0 < D
  residual : ∀ n, (deal n).plan.output * (1 - ∫ i, s n i ∂(μ n)) ≤ D * atom n
  inputs : ∀ n, min T.w T.r * atom n ≤ payment n
  resources : ∀ n, (deal n).plan.cost = (∫ i, T.cost i ∂(μ n)) + payment n
  single : ∀ n x, 0 < x → (menu n).feasible (T.q (T.machine x)) (T.r * x)
  priceBound : ∃ p > (0 : ℝ), ∀ n q, 0 ≤ q → (menu n).benefit q ≤ p * q
  rate : ℝ
  replicate : ∀ n q, 0 ≤ q → (menu n).feasible q (rate * q)
  scaleDemand : ∀ n : ℕ, ∀ z > (0 : ℝ), (menu n).benefit (n * z) = n * (menu 1).benefit z
  viable : ∃ p > rate, Filter.Tendsto (fun z ↦ (menu 1).benefit z / z) (𝓝[>] 0) (𝓝 p)

namespace Sequence

variable (E : Sequence I T)

/-- Stability supplies the efficiency field. No output-growth or cost
comparison hypothesis enters this conversion. -/
def markets : Markets T where
  μ := E.μ
  s := E.s
  Q n := (E.deal n).plan.output
  atom := E.atom
  payment := E.payment
  D := E.D
  shares := E.shares
  total := E.total
  account := E.account
  finite := E.finite
  atom_nonneg := E.atom_nonneg
  productivity := E.productivity
  residual := E.residual
  inputs := E.inputs
  benefit n := (E.menu n).benefit
  feasible n := (E.menu n).feasible
  realized n := by
    rw [← E.resources n]
    exact (E.menu n).valid _ (E.stable n).1.1
  efficient n q c hc := by
    rw [← E.resources n]
    exact (((E.deal n).stable_iff _ (E.stable n).1).mp (E.stable n)).2 q c hc
  single := E.single
  priceBound := E.priceBound
  rate := E.rate
  replicate := E.replicate
  scaleDemand := E.scaleDemand
  viable := E.viable

/-- The wage bill includes the premium for each type of human input. -/
def bill (labor : F → I → ℝ) (n : ℕ) (f : F) : ℝ :=
  T.cost f + ∑ i, (E.deal n).plan.premium i * labor f i

/-- Competitive actions at the selected deals. The unit-output machine
recipe can operate at any intensity. Active firms operate at positive intensity. -/
structure Actions (labor : F → I → ℝ) (stock : I → ℝ) : Prop where
  labor_nonneg : ∀ f i, 0 ≤ labor f i
  premium : ∀ n i, 0 ≤ (E.deal n).plan.premium i
  jobs : ∀ n i, (E.deal n).plan.jobs i ∈ Set.Icc (0 : ℝ) (stock i)
  choice : ∀ n i, ∀ y ∈ Set.Icc (0 : ℝ) (stock i),
    (E.deal n).plan.premium i * y ≤ (E.deal n).plan.premium i * (E.deal n).plan.jobs i
  machine : ∀ n, ∃ x, Optimal ((E.deal n).plan.price - E.rate) x
  active : ∀ n, ∀ᵐ f ∂(E.μ n), ∃ x > (0 : ℝ),
    Optimal ((E.deal n).plan.price * T.q f - E.bill labor n f) x

variable {labor : F → I → ℝ} {stock : I → ℝ}

theorem scarcity (a : E.Actions labor stock) (n : ℕ) (i : I) :
    (E.deal n).plan.premium i * (stock i - (E.deal n).plan.jobs i) = 0 :=
  (labor_iff (a.premium n i) (a.jobs n i)).mp (a.choice n i)

theorem support (a : E.Actions labor stock) : E.markets.Support := by
  constructor
  intro n
  obtain ⟨x, hx⟩ := a.machine n
  refine ⟨(E.deal n).plan.price, sub_nonpos.mp ((optimal_iff _ _).mp hx).2.1,
    E.bill labor n, ?_⟩
  filter_upwards [a.active n] with f hf
  obtain ⟨y, hy, hopt⟩ := hf
  have h := (mul_eq_zero.mp ((optimal_iff _ _).mp hopt).2.2).resolve_left hy.ne'
  refine ⟨?_, (sub_eq_zero.mp h).symm⟩
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (a.premium n i) (a.labor_nonneg f i))

/-- Replacement stability alone suffices for the concentration direction. -/
theorem concentrates (hg : 1 < T.γ) :
    Filter.Tendsto (fun n ↦ concentration (E.μ n) (E.s n)) Filter.atTop (𝓝 1) :=
  E.markets.supercritical hg

/-- Both large-market conclusions with efficiency and price comparisons derived. -/
theorem limits (a : E.Actions labor stock) :
    (T.γ < 1 → Filter.Tendsto (fun n ↦ essSup (fun i ↦ ENNReal.ofReal (E.s n i)) (E.μ n))
      Filter.atTop (𝓝 0)) ∧
    (1 < T.γ → Filter.Tendsto (fun n ↦ concentration (E.μ n) (E.s n))
      Filter.atTop (𝓝 1)) :=
  E.markets.proposition_three (E.support a)

end Sequence
end MathEconLibExamples.Organizer
