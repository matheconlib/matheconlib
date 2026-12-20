/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.HiddenAction
public import MathEconLib.Decision.RiskAversion

/-!
# Least-cost effort under a fixed wage

A constant wage leaves effort costs as the only source of utility differences. Given a wage
that exactly covers the reservation utility and target cost, Jensen's inequality bounds the
expected wage of every participating contract at that target. The comparison holds effort
fixed and does not select among tied best responses.

## References

* Mas-Colell, Whinston and Green (1995), *Microeconomic Theory*, §14.B, pp. 483–484.
* Related result: KrepsFoundations contributors, LeanEconomics/LeanMicroeconomics,
  MWGPrincipalAgent/RiskAverse.lean, `ha_implement_low`. This proof uses finite lotteries.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.ContractTheory.HiddenAction

variable {A X : Type*} [Fintype X] {P : A → FinDist X} {u : ℝ → ℝ} {c : A → ℝ}
    {a : A} {b outside : ℝ} {I : Set ℝ} {t : X → ℝ}

/-- Output risk disappears from utility under a fixed wage. -/
theorem agentUtility_const (P : A → FinDist X) (u : ℝ → ℝ) (c : A → ℝ) (b : ℝ) (a : A) :
    agentUtility P u c (fun _ ↦ b) a = u b - c a := by
  simp only [agentUtility, Function.comp_def, FinDist.expect_const]

/-- All and only cost minimizers are best responses, including ties. -/
theorem effortIC_const_iff :
    EffortIC P u c (fun _ ↦ b) a ↔ ∀ a', c a ≤ c a' := by
  simp only [effortIC_iff, agentUtility_const, sub_le_sub_iff_left]

/-- Participation alone forces the expected wage to cover the reservation wage.
Only wages on the target's support enter this comparison. -/
theorem Participates.le_expect_wage (hp : Participates P u c outside t a)
    (hI : Convex ℝ I) (hr : LotteryRiskAverse u I) (hm : StrictMonoOn u I)
    (hb : b ∈ I) (he : u b = outside + c a) (ht : ∀ x, 0 < (P a).pmf x → t x ∈ I) :
    b ≤ (P a).expect t := by
  apply (hm.le_iff_le hb (FinDist.expect_mem_of_convex hI (P a) ht)).mp
  rw [he]
  exact (le_sub_iff_add_le.mp hp).trans (hr.expect_comp_le (P a) t ht)

/-- A reservation wage implements a cost minimizer with binding participation and minimizes
expected transfers among feasible participating implementations of the same effort. -/
theorem fixedWage_minimizes (P : A → FinDist X) (hc : ∀ a', c a ≤ c a')
    (hI : Convex ℝ I) (hr : LotteryRiskAverse u I) (hm : StrictMonoOn u I)
    (hb : b ∈ I) (he : u b = outside + c a) :
    EffortIC P u c (fun _ ↦ b) a ∧
    agentUtility P u c (fun _ ↦ b) a = outside ∧
    Participates P u c outside (fun _ ↦ b) a ∧
    ∀ t : X → ℝ, (∀ x, t x ∈ I) → EffortIC P u c t a → Participates P u c outside t a →
      (P a).expect (fun _ ↦ b) ≤ (P a).expect t := by
  have hbind : agentUtility P u c (fun _ ↦ b) a = outside := by
    rw [agentUtility_const, he, add_sub_cancel_right]
  refine ⟨effortIC_const_iff.mpr hc, hbind, hbind.ge, fun t ht _ hp ↦ ?_⟩
  rw [FinDist.expect_const]
  exact hp.le_expect_wage hI hr hm hb he fun x _ ↦ ht x

end MathEconLib.ContractTheory.HiddenAction
