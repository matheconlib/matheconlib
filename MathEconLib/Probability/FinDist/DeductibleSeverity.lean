/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.ForMathlib.Analysis.Convex.EndpointIncrement
import Mathlib.Tactic.Linarith

/-!
# Expected deductible claims under bounded severity calibration error

The same finite scenario law is used at both scales. The deductible stays fixed,
and losses are nonnegative. More scenarios may cross the deductible when their
severity scale increases. This is an expected indemnity comparison, not a
premium including expenses or capital, or a robust bound over unknown laws.

The endpoint argument is consumed from the independent convexity port of
EnergyLib #59. Related to MathEconLib #1041 (fixed-law deductible coverage) and
#2132 (unknown-law moment bounds). AI-assisted formalization.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α) (loss : α → ℝ) (D : ℝ)

/-- Expected payment above a fixed deductible when the losses share a gain. -/
def expectedDeductibleClaim (g : ℝ) : ℝ :=
  d.expect (fun x ↦ max (g * loss x - D) 0)

/-- Each scenario's deductible claim increases with gain for nonnegative losses. -/
theorem monotone_expectedDeductibleClaim (hL : ∀ x, 0 ≤ loss x) :
    Monotone (d.expectedDeductibleClaim loss D) := by
  intro a b hab
  exact d.expect_mono _ _ fun x ↦
    max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right hab (hL x)) D) le_rfl

/-- Convexity on the gain interval: subtracting a fixed deductible from the linear severity
and taking its positive part preserves convexity; the law has nonnegative mass. -/
theorem convexOn_expectedDeductibleClaim (G : ℝ) :
    ConvexOn ℝ (Set.Icc 0 G) (d.expectedDeductibleClaim loss D) := by
  refine ⟨convex_Icc 0 G, fun x _ y _ s t hs ht hst ↦ ?_⟩
  change d.expect (fun a ↦ max ((s * x + t * y) * loss a - D) 0) ≤
    s * d.expect (fun a ↦ max (x * loss a - D) 0) +
      t * d.expect (fun a ↦ max (y * loss a - D) 0)
  calc
    _ ≤ d.expect (s • (fun a ↦ max (x * loss a - D) 0) +
          t • (fun a ↦ max (y * loss a - D) 0)) := by
      apply d.expect_mono
      intro a
      change max ((s * x + t * y) * loss a - D) 0 ≤
        s * max (x * loss a - D) 0 + t * max (y * loss a - D) 0
      have e : (s * x + t * y) * loss a - D =
          s * (x * loss a - D) + t * (y * loss a - D) := by
        have h := congrArg (fun z : ℝ ↦ z * D) hst
        nlinarith only [h]
      rw [e]
      exact max_le
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))
        (add_nonneg (mul_nonneg hs (le_max_right _ _))
          (mul_nonneg ht (le_max_right _ _)))
    _ = _ := by simp only [expect_add, expect_smul, smul_eq_mul]

/-- Severity calibration by a bounded step has the endpoint upper bound. -/
theorem expectedDeductibleClaim_sub_le_endpoint (hL : ∀ x, 0 ≤ loss x)
    {a b G δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ G) (hstep : b - a ≤ δ) :
    d.expectedDeductibleClaim loss D b - d.expectedDeductibleClaim loss D a ≤
      d.expectedDeductibleClaim loss D G -
        d.expectedDeductibleClaim loss D (max 0 (G - δ)) :=
  (d.convexOn_expectedDeductibleClaim loss D G).sub_le_endpoint_increment
    ((d.monotone_expectedDeductibleClaim loss D hL).monotoneOn (Set.Icc 0 G)) hδ ha hab hb hstep

/-- Exact universal upper bound over gain pairs in the cap and width constraints.
It is attained at the rightmost pair; for a more restricted observation model
this is only an upper bound unless that pair is jointly feasible. -/
theorem expectedDeductibleClaim_premium_iff (hL : ∀ x, 0 ≤ loss x)
    {G δ W : ℝ} (hG : 0 ≤ G) (hδ : 0 ≤ δ) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ G → b - a ≤ δ →
      d.expectedDeductibleClaim loss D b - d.expectedDeductibleClaim loss D a ≤ W) ↔
      d.expectedDeductibleClaim loss D G -
        d.expectedDeductibleClaim loss D (max 0 (G - δ)) ≤ W :=
  (d.convexOn_expectedDeductibleClaim loss D G).endpoint_increment_le_iff
    ((d.monotone_expectedDeductibleClaim loss D hL).monotoneOn (Set.Icc 0 G)) hG hδ

end MathEconLib.Probability.FinDist
