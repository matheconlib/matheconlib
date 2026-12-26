/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Decision.Information
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disruption warnings with a dispatch deadline

A report arrives in time with probability t, independent of the state and the report.
Otherwise the dispatcher sees only a missing report and can still choose a fallback action.
This independence matters: when disrupted shipments systematically report late, silence
could itself be evidence of disruption.

Uses the finite decision experiment of MathEconLib #676.
-/

@[expose] public section

namespace MathEconLibExamples.DisruptionWarning

open MathEconLib.Probability MathEconLib.Decision

variable {Θ Y A : Type*} [Fintype Θ] [Fintype Y] [DecidableEq Y]
  (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) (t : unitInterval)

/-- A late report is indistinguishable from every other late report at dispatch time. -/
noncomputable def byDeadline (θ : Θ) : FinDist (Option Y) :=
  FinDist.finMixture (P θ) fun y ↦
    FinDist.mixture t (FinDist.pure (some y)) (FinDist.pure none)

/-- A dispatch rule consists of a response to timely reports and one fallback action. -/
theorem rule_split (r : Option Y → A) :
    rulePayoff π (byDeadline P t) u r =
      (t : ℝ) * rulePayoff π P u (fun y ↦ r (some y)) +
      (1 - (t : ℝ)) * rulePayoff π (fun _ ↦ FinDist.pure ()) u (fun _ ↦ r none) := by
  simp only [rulePayoff, byDeadline, FinDist.expect_finMixture, FinDist.expect_mixture,
    FinDist.expect_pure]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, FinDist.sum_one, one_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  · exact Finset.sum_congr rfl fun w _ ↦ by ring

variable [Fintype A] [Nonempty A]

/-- Optimize separately on timely reports and on silence. Both optima can be attained
by a single rule, also when either part has zero probability. -/
theorem deadline_value :
    decisionValue π (byDeadline P t) u =
      (t : ℝ) * decisionValue π P u +
      (1 - (t : ℝ)) * decisionValue π (fun _ ↦ FinDist.pure ()) u := by
  apply le_antisymm
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π (byDeadline P t) u
    rw [← hr, rule_split]
    exact add_le_add (mul_le_mul_of_nonneg_left (rulePayoff_le_decisionValue ..) t.2.1)
      (mul_le_mul_of_nonneg_left (rulePayoff_le_decisionValue ..) (sub_nonneg.mpr t.2.2))
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P u
    obtain ⟨b, hb⟩ := exists_rulePayoff_eq_decisionValue π (fun _ ↦ FinDist.pure ()) u
    have h := rulePayoff_le_decisionValue π (byDeadline P t) u
      (fun y ↦ y.elim (b ()) r)
    rw [rule_split] at h
    rw [← hr, ← hb]
    exact h

/-- The largest fee for a warning is the full timely premium scaled by timely delivery. -/
theorem subscribe_iff (fee : ℝ) :
    decisionValue π (fun _ ↦ FinDist.pure ()) u ≤ decisionValue π (byDeadline P t) u - fee ↔
      fee ≤ (t : ℝ) * (decisionValue π P u - decisionValue π (fun _ ↦ FinDist.pure ()) u) := by
  rw [deadline_value]
  constructor <;> intro h <;> linarith

/-- Preventive diversion costs four. Without diversion a disruption costs ten. -/
def dispatch (divert disrupted : Bool) : ℝ :=
  if divert then -4 else if disrupted then -10 else 0

/-- Equally likely states and a perfect report when timely. The full information premium
is two, so delivery in time on half the shipments is worth one per shipment. -/
theorem dispatch_fee (fee : ℝ) :
    let prior := FinDist.mixture (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)
      (FinDist.pure true) (FinDist.pure false)
    decisionValue prior (fun _ ↦ FinDist.pure ()) dispatch ≤
      decisionValue prior (byDeadline (fun w ↦ FinDist.pure w) t) dispatch - fee ↔
        fee ≤ 2 * (t : ℝ) := by
  dsimp only
  rw [subscribe_iff]
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  norm_num [decisionValue, signalPayoff, hu, Finset.sup'_insert, FinDist.mixture, FinDist.pmf,
    FinDist.pure_pmf, dispatch]
  ring_nf

/-- Independence is essential. A constant message carries no information, but if it
arrives on time exactly in the normal state, silence reveals the disruption. -/
theorem informative_silence :
    let prior := FinDist.mixture (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)
      (FinDist.pure true) (FinDist.pure false)
    let constant := fun _ : Bool ↦ FinDist.pure ()
    decisionValue prior constant dispatch = -4 ∧
      decisionValue prior
        (fun w ↦ byDeadline constant (if w then 0 else 1) w) dispatch = -2 := by
  dsimp only
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  have ho : (Finset.univ : Finset (Option Unit)) = {some (), none} := by decide
  norm_num [decisionValue, signalPayoff, hu, ho, Finset.sup'_insert, byDeadline,
    FinDist.finMixture_pure_left, FinDist.mixture, FinDist.pmf, FinDist.pure_pmf, dispatch]

end MathEconLibExamples.DisruptionWarning
