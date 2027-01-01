/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Lorenz
public import MathEconLib.ForMathlib.Analysis.Convex.EndpointIncrement

/-!
# Sharp probability-report error for the generalized Lorenz curve

Uses the native bottom mass introduced by Michel Hua and Sven Hardy Benson.
Only the reported mass level varies; the finite payoff law is fixed.
The bound is attained at the highest two levels, not a statement about
perturbing the distribution or the payoff.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ)

/-- An upper probability report with one-sided error at most `δ` increases the
reported bottom mass by at most the income carried by the last `δ` mass. -/
theorem bottomMass_sub_le_endpoint_increment (hf : ∀ x, 0 ≤ f x)
    {δ a b : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hstep : b - a ≤ δ) :
    d.bottomMass f b - d.bottomMass f a ≤
      d.expect f - d.bottomMass f (max 0 (1 - δ)) := by
  rw [← d.bottomMass_one f]
  exact (d.convexOn_bottomMass f).sub_le_endpoint_increment
    (d.monotoneOn_bottomMass f hf) hδ ha hab hb hstep

/-- Exact universal bound on the report premium; no distribution approximation or
upper estimate of the largest payoff is needed. -/
theorem bottomMass_report_premium_iff (hf : ∀ x, 0 ≤ f x)
    {δ W : ℝ} (hδ : 0 ≤ δ) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b - a ≤ δ →
      d.bottomMass f b - d.bottomMass f a ≤ W) ↔
      d.expect f - d.bottomMass f (max 0 (1 - δ)) ≤ W := by
  rw [← d.bottomMass_one f]
  exact (d.convexOn_bottomMass f).endpoint_increment_le_iff
    (d.monotoneOn_bottomMass f hf) zero_le_one hδ

end MathEconLib.Probability.FinDist
