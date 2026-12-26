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
    exact add_le_add (mul_le_mul_of_nonneg_left (rulePayoff_le_decisionValue ..) t.property.1)
      (mul_le_mul_of_nonneg_left (rulePayoff_le_decisionValue ..) (sub_nonneg.mpr t.property.2))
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

/-! ## The effect of cheaper diversion

A backup route can lower the cost of diverting. A backup supplier can reduce the loss
from staying put. How do these changes affect the price of a warning?
-/

/-- Gross warning premium at outage probability q, diversion cost c and residual loss L
when diversion costs at most L. -/
def premium (q : unitInterval) (c L : ℝ) : ℝ :=
  (t : ℝ) * (min c ((q : ℝ) * L) - (q : ℝ) * c)

/-- With a perfect timely report, diversion is chosen only in the disruption state.
Without it, compare the fixed diversion cost with the expected loss from staying. -/
theorem premium_eq (q : unitInterval) {c L : ℝ} (hc : 0 ≤ c) (hL : c ≤ L) :
    let prior := FinDist.mixture q (FinDist.pure true) (FinDist.pure false)
    let payoff := fun a w : Bool ↦ if a then -c else if w then -L else 0
    decisionValue prior (byDeadline (fun w ↦ FinDist.pure w) t) payoff -
      decisionValue prior (fun _ ↦ FinDist.pure ()) payoff = premium t q c L := by
  intro prior payoff
  have hq : 0 ≤ (q : ℝ) := q.property.1
  have hq' : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.property.2
  have hp : decisionValue prior (fun w ↦ FinDist.pure w) payoff = -(q : ℝ) * c := by
    apply le_antisymm
    · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue prior (fun w ↦ FinDist.pure w) payoff
      rw [← hr]
      simp only [rulePayoff, prior, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
      cases h : r true <;> cases h' : r false <;>
        simp only [payoff, Bool.false_eq_true, ite_false, ite_true] <;>
        linarith [mul_nonneg hq' hc, mul_le_mul_of_nonneg_left hL hq]
    · have h := rulePayoff_le_decisionValue prior (fun w ↦ FinDist.pure w) payoff id
      simpa [rulePayoff, prior, FinDist.expect_mixture, FinDist.expect_pure,
        smul_eq_mul, payoff, neg_mul] using h
  have hb : decisionValue prior (fun _ ↦ FinDist.pure ()) payoff = -min c ((q : ℝ) * L) := by
    have h (r : Unit → Bool) :
        rulePayoff prior (fun _ ↦ FinDist.pure ()) payoff r =
          if r () then -c else -((q : ℝ) * L) := by
      simp only [rulePayoff, prior, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
      cases r () <;> simp [payoff]
      ring
    apply le_antisymm
    · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue prior (fun _ ↦ FinDist.pure ()) payoff
      rw [← hr, h]
      split
      · exact neg_le_neg (min_le_left _ _)
      · exact neg_le_neg (min_le_right _ _)
    · have h₁ := rulePayoff_le_decisionValue prior (fun _ ↦ FinDist.pure ()) payoff (fun _ ↦ true)
      have h₂ := rulePayoff_le_decisionValue prior (fun _ ↦ FinDist.pure ()) payoff (fun _ ↦ false)
      simp only [h, ite_true] at h₁
      simp only [h, Bool.false_eq_true, ite_false] at h₂
      rcases le_total c ((q : ℝ) * L) with he | he
      · rwa [min_eq_left he]
      · rwa [min_eq_right he]
  rw [deadline_value, hp, hb, premium]
  ring

/-- On the modeled range 0 ≤ c ≤ L, value peaks at the blind dispatcher’s tie. -/
theorem peak (q : unitInterval) (c L : ℝ) :
    premium t q c L ≤ premium t q ((q : ℝ) * L) L := by
  unfold premium
  rw [min_self]
  apply mul_le_mul_of_nonneg_left _ t.property.1
  rcases le_total c ((q : ℝ) * L) with h | h
  · rw [min_eq_left h]
    linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr q.property.2)]
  · rw [min_eq_right h]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h q.property.1) _

/-- Lower residual losses from standby supply weakly reduce the warning premium. -/
theorem premium_mono_loss (q : unitInterval) (c : ℝ) {L L' : ℝ} (h : L ≤ L') :
    premium t q c L ≤ premium t q c L' :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub (min_le_min_left c (mul_le_mul_of_nonneg_left h q.property.1)) le_rfl)
    t.property.1

/-- With positive timeliness and both states possible, only the blind tie attains
the peak. At a certain state or with no timely reports the premium is flat on [0,L]. -/
theorem peak_eq_iff (q : unitInterval) (ht : 0 < (t : ℝ)) (hq : 0 < (q : ℝ))
    (h₁ : (q : ℝ) < 1) (c L : ℝ) :
    premium t q c L = premium t q ((q : ℝ) * L) L ↔ c = (q : ℝ) * L := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  unfold premium at h
  rw [min_self] at h
  have he := mul_left_cancel₀ ht.ne' h
  rcases lt_trichotomy c ((q : ℝ) * L) with hl | heq | hr
  · rw [min_eq_left hl.le] at he
    linarith [mul_lt_mul_of_pos_left hl (sub_pos.mpr h₁)]
  · exact heq
  · rw [min_eq_right hr.le] at he
    linarith [mul_lt_mul_of_pos_left hr hq]

end MathEconLibExamples.DisruptionWarning
