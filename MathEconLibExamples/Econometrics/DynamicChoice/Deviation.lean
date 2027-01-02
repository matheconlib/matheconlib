/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Supply
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# From one-step inequalities to finite and limiting deviations

Fix a firm and its rivals' stationary policy. A deviation can change with time
and the current state. Nonnegative discounted transition weights, with row sums
at most `q`, propagate a terminal upper error of `B` into at most `q^n * B`.
If `0 ≤ q < 1`, every convergent sequence of these finite-horizon returns has
limit at most the candidate value. Existence of that limit is a separate premise.

Restrictions on transitions and one-step payoffs apply only at feasible
unilateral deviations, using demand recomputed at each deviating profile.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace MathEconLib.Examples.Econometrics.DynamicChoice.Supply

variable {I S P Y : Type*} [Fintype S]

/-- Discount restrictions only on a fixed firm's feasible unilateral deviations. -/
structure DeviationDiscount (M : Primitives I S P Y) (D : S → P → Y)
    (policy : S → P) (i : I) (q : ℝ) : Prop where
  nonneg : ∀ s p, M.feasible s p → M.deviation i s (policy s) p →
    ∀ t, 0 ≤ M.kernel s p (D s p) t
  mass_le : ∀ s p, M.feasible s p → M.deviation i s (policy s) p →
    ∑ t, M.kernel s p (D s p) t ≤ q

/-- Return from `n` decisions, starting at time `k`, followed by terminal payoff `g`.
The time-dependent profile `σ k s` changes only the fixed firm's action when the
feasibility and deviation hypotheses in the theorems hold. -/
def deviationReturn (M : Primitives I S P Y) (D : S → P → Y) (i : I)
    (σ : ℕ → S → P) (g : S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, s => g s
  | n + 1, k, s => M.flow i s (σ k s) (D s (σ k s)) +
      ∑ t, M.kernel s (σ k s) (D s (σ k s)) t * deviationReturn M D i σ g n (k + 1) t

/-- The one-step test controls every finite sequence of feasible Markov deviations.
Only an upper bound on terminal error is needed; an absolute error bound implies it. -/
theorem deviationReturn_le (M : Primitives I S P Y) (D : S → P → Y)
    (policy : S → P) (V : I → S → ℝ) (i : I) {q B : ℝ}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hd : DeviationDiscount M D policy i q)
    (ho : ∀ s p, M.feasible s p → M.deviation i s (policy s) p →
      payoff M D V i s p ≤ V i s)
    (σ : ℕ → S → P) (hf : ∀ k s, M.feasible s (σ k s))
    (hu : ∀ k s, M.deviation i s (policy s) (σ k s))
    (g : S → ℝ) (hg : ∀ s, g s ≤ V i s + B) (n k : ℕ) (s : S) :
    deviationReturn M D i σ g n k s ≤ V i s + q ^ n * B := by
  induction n generalizing k s with
  | zero => simpa only [deviationReturn, pow_zero, one_mul] using hg s
  | succ n ih =>
    have he : 0 ≤ q ^ n * B := mul_nonneg (pow_nonneg hq n) hB
    calc
      deviationReturn M D i σ g (n + 1) k s ≤
          M.flow i s (σ k s) (D s (σ k s)) +
            ∑ t, M.kernel s (σ k s) (D s (σ k s)) t * (V i t + q ^ n * B) := by
        rw [deviationReturn]
        apply add_le_add le_rfl
        exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih (k + 1) t)
          (hd.nonneg s _ (hf k s) (hu k s) t)
      _ = payoff M D V i s (σ k s) +
          (∑ t, M.kernel s (σ k s) (D s (σ k s)) t) * (q ^ n * B) := by
        simp only [payoff, continuation, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        ring
      _ ≤ V i s + q * (q ^ n * B) :=
        add_le_add (ho s _ (hf k s) (hu k s))
          (mul_le_mul_of_nonneg_right (hd.mass_le s _ (hf k s) (hu k s)) he)
      _ = V i s + q ^ (n + 1) * B := by rw [pow_succ]; ring

/-- Any existing limit of the deviation returns is bounded by the candidate value.
Convergence is assumed, while disappearance of the terminal error is proved. -/
theorem deviation_limit_le (M : Primitives I S P Y) (D : S → P → Y)
    (policy : S → P) (V : I → S → ℝ) (i : I) {q B : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B) (hd : DeviationDiscount M D policy i q)
    (ho : ∀ s p, M.feasible s p → M.deviation i s (policy s) p →
      payoff M D V i s p ≤ V i s)
    (σ : ℕ → S → P) (hf : ∀ k s, M.feasible s (σ k s))
    (hu : ∀ k s, M.deviation i s (policy s) (σ k s))
    (g : S → ℝ) (hg : ∀ s, g s ≤ V i s + B) (k : ℕ) (s : S) {L : ℝ}
    (hL : Tendsto (fun n => deviationReturn M D i σ g n k s) atTop (𝓝 L)) :
    L ≤ V i s := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const B
  have hb : Tendsto (fun n : ℕ => V i s + q ^ n * B) atTop (𝓝 (V i s)) := by
    simpa only [zero_mul, add_zero] using hz.const_add (V i s)
  exact le_of_tendsto_of_tendsto' hL hb
    (fun n => deviationReturn_le M D policy V i hq hB hd ho σ hf hu g hg n k s)

end MathEconLib.Examples.Econometrics.DynamicChoice.Supply
