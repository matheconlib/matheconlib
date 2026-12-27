/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.MergerMargins
public import MathEconLibExamples.Econometrics.QuantalPricing.PrecisePricing
public import MathEconLibExamples.Econometrics.QuantalPricing.MergerOdds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Consumer surplus and the precision of joint pricing

Fix the merged firm and change only its error scale. All portfolios remain
available. Prices are 3 and 4 and the attraction at the lower price is h.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

/-- The single owner randomizes over price vectors, including both mixed profiles. -/
def policy (h τ : ℝ) : (Bool → Bool) → ℝ := response τ (profit h)

/-- This law is exactly the entropy-regularized optimum using the joint
owner's portfolio payoffs. The reference state x has no role with one owner. -/
theorem policy_iff (h : ℝ) {τ : ℝ} (ht : 0 < τ) (x : Bool → Bool)
    (p : (Bool → Bool) → ℝ) :
    let V := ((industry h).joint (fun _ _ ↦ 1)).value x ()
    (Simplex p ∧ ∀ q, Simplex q → entropicValue τ V q ≤ entropicValue τ V p) ↔
      p = policy h τ :=
  entropic_best_iff ht (profit h) p

/-- Expected money-metric consumer surplus under joint pricing. -/
def consumers (h τ : ℝ) := average (policy h τ) (surplus h)

private theorem different : high ≠ low := by
  intro he
  have := congrFun he false
  contradiction

/-- Below the threshold more precise joint pricing benefits consumers. -/
theorem consumers_gain {h τ σ : ℝ} (hh : 0 < h) (ht : h < 1 / 2)
    (hτ : 0 < τ) (hστ : τ < σ) : consumers h σ < consumers h τ := by
  have hW := surplus_lt_low hh different
  exact precision_gain (profit h) (surplus h) hτ hστ
    (fun _ _ hlt ↦ (profit_strict_mono hh ht hlt).le)
    ⟨low, high, hW, profit_strict_mono hh ht hW⟩

/-- Above the threshold more precise joint pricing hurts consumers. -/
theorem consumers_lose {h τ σ : ℝ} (hh : 0 < h) (ht : 1 / 2 < h)
    (hτ : 0 < τ) (hστ : τ < σ) : consumers h τ < consumers h σ := by
  have tilt (a b : Bool → Bool) (hw : surplus h b < surplus h a) :
      (profit h a - profit h b) / τ < (profit h a - profit h b) / σ := by
    have hneg := profit_strict_anti hh ht hw
    rw [div_lt_div_iff₀ hτ (hτ.trans hστ)]
    exact mul_lt_mul_of_neg_left hστ (sub_neg.mpr hneg)
  have hW := surplus_lt_low hh different
  exact gain_of_scaled_gaps (profit h) (profit h) (surplus h) τ σ
    (fun _ _ hw ↦ (tilt _ _ hw).le) ⟨low, high, hW, tilt _ _ hW⟩

/-- At equality every portfolio has profit one and the entire law stays fixed. -/
theorem policy_half (τ σ : ℝ) : policy (1/2) τ = policy (1/2) σ :=
  response_eq_of_all_profits_tied (profit (1/2))
    (fun a b ↦ (profit_half a).trans (profit_half b).symm) τ σ

/-- The threshold concerns the precision effect with ownership held fixed. -/
theorem consumers_gain_iff {h τ σ : ℝ} (hh : 0 < h)
    (hτ : 0 < τ) (hlt : τ < σ) : consumers h σ < consumers h τ ↔ h < 1 / 2 := by
  refine ⟨fun hg ↦ ?_, fun ht ↦ consumers_gain hh ht hτ hlt⟩
  rcases lt_trichotomy h (1/2) with ht | rfl | ht
  · exact ht
  · unfold consumers at hg
    rw [policy_half σ τ] at hg
    exact (lt_irrefl _ hg).elim
  · exact ((consumers_lose hh ht hτ hlt).not_gt hg).elim

/-- Operating profits improve on either side of the threshold. -/
theorem profits_gain {h τ σ : ℝ} (hh : 0 < h) (ht : h ≠ 1 / 2)
    (hτ : 0 < τ) (hlt : τ < σ) :
    average (policy h σ) (profit h) < average (policy h τ) (profit h) := by
  apply precision_gain (profit h) (profit h) hτ hlt (fun _ _ h ↦ h.le)
  rcases lt_or_gt_of_ne ht with hc | hc
  · have hw := profit_lt_low hh hc different
    exact ⟨low, high, hw, hw⟩
  · have hw := profit_lt_high hh hc (Ne.symm different)
    exact ⟨high, low, hw, hw⟩

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
