/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Replacement stability and organizer compensation

Imas, Koh and Legg, *Organizing Intelligence* (2026), Theorem 1 and
Appendix B, https://arxiv.org/abs/2611.05417. The continuation menu is
given. Its accounting identity records aggregate zero profit. Unrestricted
lump-sum transfers are balanced by the organizer's residual fee.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Organizer

/-- A continuation before lump-sum transfers. Premium is the excess of
the wage over the reservation wage. -/
structure Plan (I : Type*) where
  output : ℝ
  cost : ℝ
  price : ℝ
  premium : I → ℝ
  jobs : I → ℝ

variable {I : Type*} [Fintype I]

/-- A menu of competitively implementable continuations. At each feasible
output, arbitrarily close cost comparison suffices in place of attainment. -/
structure Menu (I : Type*) [Fintype I] where
  benefit : ℝ → ℝ
  feasible : ℝ → ℝ → Prop
  admits : Plan I → Prop
  valid : ∀ a, admits a → feasible a.output a.cost
  clears : ∀ a, admits a →
    a.price * a.output = a.cost + ∑ i, a.premium i * a.jobs i
  approximate : ∀ q c, feasible q c → ∀ ε > (0 : ℝ), ∃ a, admits a ∧
    a.output = q ∧ a.cost ≤ c + ε

/-- Agents receive the indicated transfers. The organizer balances the budget. -/
structure Deal (I : Type*) where
  plan : Plan I
  consumer : ℝ
  workers : I → ℝ

namespace Deal

variable (M : Menu I) (d e : Deal I)

/-- The organizer receives the negative of all other transfers. -/
def fee : ℝ := -(d.consumer + ∑ i, d.workers i)

def buyer : ℝ := M.benefit d.plan.output - d.plan.price * d.plan.output + d.consumer

def labor (i : I) : ℝ := d.plan.premium i * d.plan.jobs i + d.workers i

def protectedTotal : ℝ := d.buyer M + ∑ i, d.labor i

def Admissible : Prop :=
  M.admits d.plan ∧ 0 ≤ d.fee ∧ 0 ≤ d.buyer M ∧ ∀ i, 0 ≤ d.labor i

/-- Every protected party must accept separately. -/
def Preserves : Prop := d.buyer M ≤ e.buyer M ∧ ∀ i, d.labor i ≤ e.labor i

/-- An inactive organizer compares its fee with zero. -/
def Stable : Prop := d.Admissible M ∧
  ∀ r : Deal I, r.Admissible M → d.Preserves M r → r.fee ≤ 0

def Efficient : Prop := ∀ q c, M.feasible q c →
  M.benefit q - c ≤ M.benefit d.plan.output - d.plan.cost

theorem accounting (h : M.admits d.plan) :
    d.protectedTotal M + d.fee = M.benefit d.plan.output - d.plan.cost := by
  unfold protectedTotal buyer labor fee
  rw [Finset.sum_add_distrib, M.clears d.plan h]
  ring

/-- The entrant pays exactly the old net payoff to each protected party. -/
def matchPay (a : Plan I) : Deal I where
  plan := a
  consumer := d.buyer M - (M.benefit a.output - a.price * a.output)
  workers i := d.labor i - a.premium i * a.jobs i

theorem matched (a : Plan I) :
    (d.matchPay M a).buyer M = d.buyer M ∧
      ∀ i, (d.matchPay M a).labor i = d.labor i := by
  constructor
  · simp [buyer, matchPay]
  · intro i
    simp [labor, matchPay]

theorem match_fee (a : Plan I) (ha : M.admits a) :
    (d.matchPay M a).fee = M.benefit a.output - a.cost - d.protectedTotal M := by
  have he : (d.matchPay M a).protectedTotal M = d.protectedTotal M := by
    unfold protectedTotal
    rw [(d.matched M a).1, funext (d.matched M a).2]
  have h := (d.matchPay M a).accounting M ha
  rw [he] at h
  change d.protectedTotal M + _ = M.benefit a.output - a.cost at h
  linarith

theorem fee_le (he : M.admits e.plan) (hp : d.Preserves M e) :
    e.fee ≤ M.benefit e.plan.output - e.plan.cost - d.protectedTotal M := by
  have ht : d.protectedTotal M ≤ e.protectedTotal M :=
    add_le_add hp.1 (Finset.sum_le_sum fun i _ ↦ hp.2 i)
  linarith [e.accounting M he]

/-- Exact blocking criterion for a given continuation, including the tie. -/
theorem blocks_iff (hd : d.Admissible M) (a : Plan I) (ha : M.admits a) :
    (∃ r : Deal I, r.plan = a ∧ r.Admissible M ∧ d.Preserves M r ∧ 0 < r.fee) ↔
      d.protectedTotal M < M.benefit a.output - a.cost := by
  constructor
  · rintro ⟨r, rfl, hr, hp, hpos⟩
    linarith [d.fee_le M r hr.1 hp]
  · intro h
    have hpos : 0 < (d.matchPay M a).fee := by
      rw [d.match_fee M a ha]
      exact sub_pos.mpr h
    obtain ⟨hb, hw⟩ := d.matched M a
    exact ⟨d.matchPay M a, rfl, ⟨ha, hpos.le, hd.2.2.1.trans hb.ge,
      fun i ↦ (hd.2.2.2 i).trans (hw i).ge⟩, ⟨hb.ge, fun i ↦ (hw i).ge⟩, hpos⟩

/-- Bounding all acceptable challengers' fees is equivalent to bounding
the sum of the incumbent fee and the welfare loss against every feasible
alternative. A tolerance permits both errors, but they share one budget. -/
theorem fee_cap_iff (hd : d.Admissible M) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ r : Deal I, r.Admissible M → d.Preserves M r → r.fee ≤ δ) ↔
    ∀ q c, M.feasible q c →
      d.fee + (M.benefit q - c - (M.benefit d.plan.output - d.plan.cost)) ≤ δ := by
  have hacc := d.accounting M hd.1
  constructor
  · intro h q c hc
    apply le_of_not_gt
    intro hbetter
    have hp : 0 < M.benefit q - c - d.protectedTotal M - δ := by linarith
    obtain ⟨a, ha, he, hcost⟩ := M.approximate q c hc _ (half_pos hp)
    have hf := d.match_fee M a ha
    rw [he] at hf
    have hpos : δ < (d.matchPay M a).fee := by linarith
    obtain ⟨hb, hw⟩ := d.matched M a
    have hr : (d.matchPay M a).Admissible M :=
      ⟨ha, hδ.trans hpos.le, hd.2.2.1.trans hb.ge, fun i ↦ (hd.2.2.2 i).trans (hw i).ge⟩
    exact hpos.not_ge (h _ hr ⟨hb.ge, fun i ↦ (hw i).ge⟩)
  · intro h r hr hp
    linarith [h _ _ (M.valid _ hr.1), d.fee_le M r hr.1 hp]

/-- A copy rules out positive incumbent rent. A strictly better feasible
alternative remains profitable after a sufficiently small implementation loss. -/
theorem stable_iff (hd : d.Admissible M) :
    d.Stable M ↔ d.fee = 0 ∧ d.Efficient M := by
  have cap := d.fee_cap_iff M hd (le_refl (0 : ℝ))
  constructor
  · intro h
    have hu := cap.mp h.2
    have hz : d.fee = 0 := by linarith [hu _ _ (M.valid _ hd.1), hd.2.1]
    exact ⟨hz, fun q c hc ↦ by linarith [hu q c hc]⟩
  · rintro ⟨hz, he⟩
    exact ⟨hd, cap.mpr fun q c hc ↦ by linarith [he q c hc]⟩

/-- Give workers their reservation payoffs and the consumer all surplus. -/
def rebate (a : Plan I) : Deal I where
  plan := a
  consumer := ∑ i, a.premium i * a.jobs i
  workers i := -(a.premium i * a.jobs i)

/-- Implementation of any supported efficient plan with nonnegative surplus. -/
theorem rebate_stable (a : Plan I) (ha : M.admits a)
    (hs : a.cost ≤ M.benefit a.output) (he : (rebate a).Efficient M) :
    (rebate a).Stable M := by
  have hz : (rebate a).fee = 0 := by simp [fee, rebate, Finset.sum_neg_distrib]
  have hd : (rebate a).Admissible M := by
    refine ⟨ha, hz.ge, ?_, fun i ↦ ?_⟩
    · simp only [buyer, rebate, M.clears a ha]
      linarith
    · simp [labor, rebate]
  exact ((rebate a).stable_iff M hd).mpr ⟨hz, he⟩

/-- With the zero outside option feasible, a plan admits a stable contract
exactly when supported and efficient. -/
theorem implementation_iff (a : Plan I) (hout : M.feasible 0 0) (hzero : M.benefit 0 = 0) :
    (∃ r : Deal I, r.plan = a ∧ r.Stable M) ↔ M.admits a ∧ (rebate a).Efficient M := by
  constructor
  · rintro ⟨r, rfl, hr⟩
    exact ⟨hr.1.1, ((r.stable_iff M hr.1).mp hr).2⟩
  · rintro ⟨ha, he⟩
    have hs : M.benefit 0 - 0 ≤ M.benefit a.output - a.cost := he 0 0 hout
    exact ⟨rebate a, rfl, rebate_stable M a ha (by linarith) he⟩

end Deal
end MathEconLibExamples.Organizer
