/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.RedundantSignal

/-!
# Profit guarantees under arbitrary effort tie breaking

A worker who accepts can choose any utility-maximizing effort. The employer wants a
profit floor even under the least favorable choice. A signal with an effort-independent
conditional law given output cannot expand the set of attainable floors, even when gross
revenue depends on the signal. Output-only accounting uses conditional mean revenue.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.ContractTheory.HiddenAction

variable {A X Y : Type*} [Fintype X] [Fintype Y]

/-- At least one best effort exists and meets the outside option. Conditional on acceptance,
every best effort delivers the required expected profit. -/
def GuaranteesProfit (P : A → FinDist X) (u : ℝ → ℝ) (c : A → ℝ)
    (outside : ℝ) (r t : X → ℝ) (floor : ℝ) : Prop :=
  (∃ a, EffortIC P u c t a ∧ Participates P u c outside t a) ∧
    ∀ a, EffortIC P u c t a → floor ≤ principalPayoff P r t a

variable {P : A → FinDist X} {S : A → FinDist Y} {u : ℝ → ℝ} {c : A → ℝ}
    {outside floor : ℝ} {r t : X → ℝ} {s w : Y → ℝ}

/-- Preserving worker utility at every effort and raising profit pointwise preserves
the guarantee across observation spaces, including all ties. -/
theorem GuaranteesProfit.transfer (h : GuaranteesProfit P u c outside r t floor)
    (hu : agentUtility S u c w = agentUtility P u c t)
    (hp : ∀ a, principalPayoff P r t a ≤ principalPayoff S s w a) :
    GuaranteesProfit S u c outside s w floor := by
  obtain ⟨⟨a, ha, hpart⟩, hall⟩ := h
  refine ⟨⟨a, ?_, ?_⟩, fun b hb ↦ (hall b ?_).trans (hp b)⟩
  · rwa [EffortIC, hu]
  · rwa [Participates, hu]
  · rwa [EffortIC, hu] at hb

variable [DecidableEq X] [DecidableEq Y]

/-- Exactly the same profit floors are feasible with and without signal-contingent pay.
No optimal wage, finite effort set or favorable tie breaking is assumed. -/
theorem exists_guaranteesProfit_jointSignal_iff (P : A → FinDist X) (Q : X → FinDist Y)
    (R : X × Y → ℝ) (c : A → ℝ) (outside floor : ℝ) {I : Set ℝ}
    (hI : Convex ℝ I) (hu : ContinuousOn u I) (hr : LotteryRiskAverse u I)
    (hm : StrictMonoOn u I) :
    (∃ w : X × Y → ℝ, (∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I) ∧
      GuaranteesProfit (jointSignal P Q) u c outside R w floor) ↔
    ∃ t : X → ℝ, (∀ x, t x ∈ I) ∧
      GuaranteesProfit P u c outside (fun x ↦ (Q x).expect (R ∘ Prod.mk x)) t floor := by
  constructor
  · rintro ⟨w, hw, hg⟩
    obtain ⟨t, ht, _, h⟩ := exists_redundantSignal_replacement P Q c hI hu hr hm hw
    refine ⟨t, fun x ↦ (ht x).1, hg.transfer (agentUtility_jointSignal P Q c ht) ?_⟩
    intro a
    rw [principalPayoff, principalPayoff, FinDist.expect_sub, FinDist.expect_sub,
      expect_jointSignal P Q a R]
    exact sub_le_sub_left (h a).2.2 _
  · rintro ⟨t, ht, hg⟩
    refine ⟨fun z ↦ t z.1, fun x _ _ ↦ ht x, hg.transfer ?_ ?_⟩
    · funext a
      simp only [agentUtility, expect_jointSignal, Function.comp_def, FinDist.expect_const]
    · intro a
      rw [principalPayoff, principalPayoff, FinDist.expect_sub, FinDist.expect_sub,
        expect_jointSignal, expect_jointSignal]
      simp only [Function.comp_def, FinDist.expect_const, le_refl]

end MathEconLib.ContractTheory.HiddenAction
