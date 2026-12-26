/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capital allocation for prevention projects with shared risks

A planner allocates one divisible budget across finitely many projects. The
mean is expected net social benefit per dollar, including avoided losses.
The columns of the loading table describe exposure to common shocks, for
example failure of a tracking network used by several orbital cleanup projects.

For centered orthogonal unit-variance factors, scaling loadings by the square
root of risk aversion gives the usual mean minus half risk-weighted variance.
We take the factor objective as primitive. No equilibrium prices are assumed.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.AssetPricing.PreventionPortfolio

variable {I F : Type*} [Fintype I] [Fintype F]

/-- Nonnegative shares exhaust the budget. Cash can be included as a project. -/
def funded (x : I → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- Total exposure to a single factor, or total benefit for a mean vector. -/
def total (a x : I → ℝ) : ℝ := ∑ i, a i * x i

variable (μ : I → ℝ) (a : F → I → ℝ) (x y : I → ℝ)

/-- Risk-adjusted social value. -/
def value : ℝ := total μ x - (∑ f, total (a f) x ^ 2) / 2

/-- Marginal benefit net of the project's exposure to risk already held. -/
def score (i : I) : ℝ := μ i - ∑ f, total (a f) x * a f i

/-- Squared distance in exposure space. Distinct allocations can have distance zero. -/
def riskGap : ℝ := ∑ f, (total (a f) y - total (a f) x) ^ 2

theorem riskGap_nonneg : 0 ≤ riskGap a x y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem price_sum :
    total (score μ a x) y = total μ y - ∑ f, total (a f) x * total (a f) y := by
  unfold total score
  simp only [total, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  congr 1
  rw [Finset.sum_comm]

/-- Exact welfare change, including the second-order cost of changing exposure. -/
theorem repricing :
    value μ a y - value μ a x =
      total (score μ a x) y - total (score μ a x) x - riskGap a x y / 2 := by
  rw [price_sum, price_sum]
  have h : riskGap a x y = (∑ f, total (a f) y ^ 2) - 2 *
      (∑ f, total (a f) x * total (a f) y) + (∑ f, total (a f) x * total (a f) x) := by
    unfold riskGap
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  unfold value
  simp only [h, ← sq]
  ring

/-- Invest a fraction t in project i, keeping the old portfolio for the rest. -/
def tilt (i : I) (t : ℝ) : I → ℝ := by
  classical
  exact fun j ↦ (1 - t) * x j + if j = i then t else 0

theorem tilt_funded (hx : funded x) (i : I) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    funded (tilt x i t) := by
  classical
  constructor
  · intro j
    unfold tilt
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hx.1 j)) (by split <;> simp [ht])
  · simp [tilt, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2]

private theorem total_tilt (u : I → ℝ) (i : I) (t : ℝ) :
    total u (tilt x i t) = (1 - t) * total u x + t * u i := by
  classical
  simp only [total, tilt, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- Exact gain from a partial reallocation to one project. -/
theorem tilt_gain (i : I) (t : ℝ) :
    value μ a (tilt x i t) - value μ a x =
      t * (score μ a x i - total (score μ a x) x) -
      t ^ 2 * (∑ f, (a f i - total (a f) x) ^ 2) / 2 := by
  rw [repricing, total_tilt]
  have h : riskGap a x (tilt x i t) = t ^ 2 * ∑ f, (a f i - total (a f) x) ^ 2 := by
    rw [riskGap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [total_tilt]; ring
  rw [h]
  ring

/-- A project above the portfolio's average score gives a strictly improving
feasible trade, even if investing the entire budget in it would be worse. -/
theorem improving_trade (hx : funded x) (i : I)
    (hi : total (score μ a x) x < score μ a x i) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ funded (tilt x i t) ∧ value μ a x < value μ a (tilt x i t) := by
  let g := score μ a x i - total (score μ a x) x
  let d := ∑ f, (a f i - total (a f) x) ^ 2
  have hg : 0 < g := sub_pos.mpr hi
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd' : 0 < d + 1 := by linarith
  let t := min 1 (g / (d + 1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hg hd')
  have ht' : t ≤ 1 := min_le_left _ _
  have htd : t * (d + 1) ≤ g := (le_div_iff₀ hd').mp (min_le_right _ _)
  refine ⟨t, ht, ht', tilt_funded x hx i ht.le ht', ?_⟩
  apply sub_pos.mp
  rw [tilt_gain]
  change 0 < t * g - t ^ 2 * d / 2
  linarith [mul_le_mul_of_nonneg_left htd ht.le, mul_pos ht hg, sq_nonneg t]

/-- Approximate score tests bound welfare regret against every funded alternative. -/
theorem regret (hy : funded y) {ε : ℝ}
    (h : ∀ i, score μ a x i ≤ total (score μ a x) x + ε) :
    value μ a y - value μ a x + riskGap a x y / 2 ≤ ε := by
  have hs : total (score μ a x) y ≤ total (score μ a x) x + ε := by
    calc
      _ ≤ ∑ i, (total (score μ a x) x + ε) * y i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (hy.1 i)
      _ = _ := by rw [← Finset.mul_sum, hy.2, mul_one]
  linarith [repricing μ a x y]

/-- No project beats the portfolio's own average marginal score exactly at a
global optimum. This test requires neither an inverse nor a separate multiplier. -/
theorem optimal_iff (hx : funded x) :
    (∀ y, funded y → value μ a y ≤ value μ a x) ↔
      ∀ i, score μ a x i ≤ total (score μ a x) x := by
  constructor
  · intro h i
    by_contra! hi
    obtain ⟨t, _, _, ht, hv⟩ := improving_trade μ a x hx i hi
    exact hv.not_ge (h _ ht)
  · intro h y hy
    have hr := regret μ a x y hy (ε := 0) (fun i ↦ by simpa using h i)
    linarith [riskGap_nonneg a x y]

/-- All optimal portfolios have the same exposure to each factor, even when
different projects can deliver it. -/
theorem exposure_unique (hx : funded x) (hy : funded y)
    (ho : ∀ z, funded z → value μ a z ≤ value μ a x)
    (he : value μ a y = value μ a x) (f : F) : total (a f) y = total (a f) x := by
  have h := (optimal_iff μ a x hx).mp ho
  have hr := regret μ a x y hy (ε := 0) (fun i ↦ by simpa using h i)
  have hs : (total (a f) y - total (a f) x) ^ 2 ≤ riskGap a x y :=
    Finset.single_le_sum (f := fun j ↦ (total (a j) y - total (a j) x) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ f)
  by_contra hn
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

/-- Tracking has higher expected benefit than independent backup capacity. -/
def benefits (i : Fin 2) : ℝ := if i = 0 then 3 else 2

/-- Only tracking is exposed to the modeled network outage. -/
def outage (_ : Unit) (i : Fin 2) : ℝ := if i = 0 then 2 else 0

/-- Fraction allocated to tracking with the remainder invested in backup. -/
def splitBudget (t : ℝ) (i : Fin 2) : ℝ := if i = 0 then t else 1 - t

/-- The best portfolio spends 1/4 on tracking. Relative to tracking alone it
gains 9/8, even though tracking has the highest standalone expected benefit. -/
theorem orbital_example :
    funded (splitBudget (1 / 4)) ∧
    (∀ y, funded y → value benefits outage y ≤ value benefits outage (splitBudget (1 / 4))) ∧
    value benefits outage (splitBudget (1 / 4)) - value benefits outage (splitBudget 1) =
      9 / 8 := by
  have hx : funded (splitBudget (1 / 4)) := by
    constructor
    · intro i
      unfold splitBudget
      split <;> norm_num
    · norm_num [Fin.sum_univ_two, splitBudget]
  refine ⟨hx, (optimal_iff _ _ _ hx).2 ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;>
      norm_num [score, total, benefits, outage, splitBudget, Fin.sum_univ_two, hi]
  · norm_num [value, total, benefits, outage, splitBudget, Fin.sum_univ_two]

end MathEconLibExamples.AssetPricing.PreventionPortfolio
