/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Optimization.Liquidation
import Mathlib.Tactic.Linarith

/-!
# The price of impact uncertainty in capped liquidation

A trader schedules a fixed sale using forecast quadratic temporary impact `a`.
Each realized coefficient `b i` lies between `l * a i` and `u * a i`.
Participation caps and order size stay fixed. No distribution or independence
assumption is needed. Compare with any feasible schedule chosen in hindsight.

The sharp cost factor is the Kantorovich constant `(l + u)^2 / (4*l*u)`.
The upper bound uses the clipped optimizer's loss inequality even at binding caps.
For the lower bound two indistinguishable forecasts allow opposite realized profiles.
Every fixed schedule faces the claimed factor against a feasible alternative in
at least one profile. The comparison is cross-multiplied to cover zero orders.

This extends the temporary-impact example in `Liquidation`. There is no adaptive
rebalancing, permanent impact or price risk in this model.
-/

@[expose] public noncomputable section

namespace MathEconLib.LiquidationExample

open QuadraticKnapsack

private theorem impact_bound {l u a b : ℝ} (hl : 0 < l) (hu : 0 < u)
    (ha : 0 < a) (h₁ : l * a ≤ b) (h₂ : b ≤ u * a) (v w : ℝ) :
    2 * l * u * (l + u) * (a * w ^ 2 - a * v ^ 2 - a * (w - v) ^ 2) ≤
      (l + u) ^ 2 * (b * w ^ 2) - 4 * l * u * (b * v ^ 2) := by
  have hb := lt_of_lt_of_le (mul_pos hl ha) h₁
  apply le_of_mul_le_mul_left _ hb
  have h := mul_nonneg (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 * l * u by
    exact mul_nonneg (mul_nonneg (by norm_num) hl.le) hu.le) (sq_nonneg v))
    (sub_nonneg.mpr h₁)) (sub_nonneg.mpr h₂)
  linarith only [h, sq_nonneg ((l + u) * b * w - 2 * l * u * a * v)]

/-- Forecast-optimal execution against any hindsight alternative, with the
same participation caps. The result remains meaningful at zero volume. -/
theorem realized_cost_le {ι : Type*} [Fintype ι] {a b c v w : ι → ℝ} {X l u : ℝ}
    (hl : 0 < l) (hu : 0 < u) (ha : ∀ i, 0 < a i)
    (lower : ∀ i, l * a i ≤ b i) (upper : ∀ i, b i ≤ u * a i)
    (hv : IsOptimal a c X v) (hw : IsFeasible c X w) :
    4 * l * u * cost b v ≤ (l + u) ^ 2 * cost b w := by
  have hc : ∀ i, 0 ≤ c i := fun i ↦ (hw.1 i).trans (hw.2.1 i)
  obtain ⟨μ, _, hsum, rfl⟩ := (isOptimal_iff ha hc).mp hv
  have gap := sum_sq_le_cost_sub ha hw.2.1 (hw.2.2.trans hsum.symm)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    impact_bound hl hu (ha i) (lower i) (upper i) (clipped a c μ i) (w i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hp := mul_pos (mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) hl) hu) (add_pos hl hu)
  unfold cost at gap ⊢
  linarith only [h, mul_nonneg hp.le (sub_nonneg.mpr gap)]

/-- In the existing binding-cap example, a 20% error in either direction
costs at most 1/24 above the best realized temporary impact. -/
theorem schedule_robust {b w : Fin 3 → ℝ}
    (lower : ∀ i, 4 / 5 * impact i ≤ b i) (upper : ∀ i, b i ≤ 6 / 5 * impact i)
    (hw : IsFeasible caps 5 w) : 24 * cost b schedule ≤ 25 * cost b w := by
  have h := realized_cost_le (l := 4 / 5) (u := 6 / 5) (by norm_num) (by norm_num)
    impact_pos lower upper schedule_isOptimal hw
  linarith

/-- Any fixed split can be forced to pay the full factor. For a flat forecast
of one, the realized coefficients are either `(l,u)` or `(u,l)`. The comparison
schedules trade more in the cheaper period and obey the same caps. -/
theorem two_period_lower {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    {v : Fin 2 → ℝ} (hv : IsFeasible (fun _ ↦ l + u) (l + u) v) :
    IsFeasible (fun _ ↦ l + u) (l + u) (![u, l] : Fin 2 → ℝ) ∧
    IsFeasible (fun _ ↦ l + u) (l + u) (![l, u] : Fin 2 → ℝ) ∧
    ((l + u) ^ 2 * cost ![l, u] ![u, l] ≤ 4 * l * u * cost ![l, u] v ∨
     (l + u) ^ 2 * cost ![u, l] ![l, u] ≤ 4 * l * u * cost ![u, l] v) := by
  have hu := hl.trans_le hlu
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> norm_num <;> linarith
  · intro i; fin_cases i <;> norm_num <;> linarith
  · simp [Fin.sum_univ_two, add_comm]
  · intro i; fin_cases i <;> norm_num <;> linarith
  · intro i; fin_cases i <;> norm_num <;> linarith
  · simp [Fin.sum_univ_two]
  have total := hv.2.2
  rw [Fin.sum_univ_two] at total
  have h := mul_nonneg (mul_nonneg (mul_nonneg hl.le hu.le) (add_pos hl hu).le)
    (sq_nonneg (v 0 - v 1))
  have eq : l * u * (l + u) * (v 0 + v 1) ^ 2 = l * u * (l + u) * (l + u) ^ 2 := by
    rw [total]
  norm_num [cost, Fin.sum_univ_two]
  by_cases h₁ : (l + u) ^ 2 * (l * u ^ 2 + u * l ^ 2) ≤
      4 * l * u * (l * v 0 ^ 2 + u * v 1 ^ 2)
  · left; linarith only [h₁]
  · right; linarith only [h, eq, lt_of_not_ge h₁]

end MathEconLib.LiquidationExample
