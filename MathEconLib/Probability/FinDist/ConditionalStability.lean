/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Tactic

/-!
# Sharp conditioning stability in finite total variation

The existing positive-mass conditional and half-L1 total variation are
used without new distribution carriers. The larger of the two event masses
is the sharp denominator. More locally, if the first event mass is larger,
the tariff is the positive part of the signed first-minus-second prior
difference restricted to the event.

No bound on conditional behavior is claimed for null conditioning events.
This is a classical finite normalization inequality, not a new estimation
result, and does not assume a likelihood model or infer likelihood error
from KL. Complements the existing MEL #217, #62, #1291 and #1376.
-/

@[expose] public section

set_option autoImplicit false

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

/-- Restrict the positive part of the prior signed difference to the event.
This is an event-local directed tariff, not a distance between laws. -/
noncomputable def eventPositiveGap (p q : FinDist α) (A : Set α)
    [DecidablePred (· ∈ A)] : ℝ :=
  ∑ x, if x ∈ A then max 0 (p.pmf x - q.pmf x) else 0

private theorem sum_positive_eq_tv (p q : FinDist α) :
    (∑ x, max 0 (p.pmf x - q.pmf x)) = p.tv q := by
  have hsum : (∑ x, (p.pmf x - q.pmf x)) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
  have hterm (z : ℝ) : 2 * max 0 z = |z| + z := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_left hz, abs_of_nonpos hz]
      ring
    · rw [max_eq_right hz, abs_of_nonneg hz]
      ring
  have h := calc
    2 * (∑ x, max 0 (p.pmf x - q.pmf x)) =
        ∑ x, 2 * max 0 (p.pmf x - q.pmf x) := by rw [Finset.mul_sum]
    _ = ∑ x, (|p.pmf x - q.pmf x| + (p.pmf x - q.pmf x)) :=
      Finset.sum_congr rfl (fun x _ => hterm _)
    _ = (∑ x, |p.pmf x - q.pmf x|) := by
      rw [Finset.sum_add_distrib, hsum, add_zero]
  unfold tv
  linarith

theorem eventPositiveGap_le_tv (p q : FinDist α) (A : Set α)
    [DecidablePred (· ∈ A)] :
    p.eventPositiveGap q A ≤ p.tv q := by
  rw [← sum_positive_eq_tv]
  unfold eventPositiveGap
  apply Finset.sum_le_sum
  intro x _
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- The larger-mass direction pays only positive signed prior differences
inside the conditioning event. This can be sharper than global TV. -/
theorem conditionalOn_mul_tv_le_eventPositiveGap (p q : FinDist α) (A : Set α)
    [DecidablePred (· ∈ A)] (hp : 0 < p.probEvent A) (hq : 0 < q.probEvent A)
    (hmass : q.probEvent A ≤ p.probEvent A) :
    p.probEvent A * (p.conditionalOn A hp).tv (q.conditionalOn A hq) ≤
      p.eventPositiveGap q A := by
  rw [← sum_positive_eq_tv, Finset.mul_sum]
  unfold eventPositiveGap
  apply Finset.sum_le_sum
  intro x _
  have hpr : p.probEvent A * (p.conditionalOn A hp).pmf x =
      if x ∈ A then p.pmf x else 0 := by
    exact p.probEvent_mul_conditionalOnOrSelf_apply A x
  have hqr : q.probEvent A * (q.conditionalOn A hq).pmf x =
      if x ∈ A then q.pmf x else 0 := by
    exact q.probEvent_mul_conditionalOnOrSelf_apply A x
  have hn := (q.conditionalOn A hq).nonneg x
  have hscale := mul_le_mul_of_nonneg_right hmass hn
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx] at hpr hqr ⊢
    by_cases hd : 0 ≤ (p.conditionalOn A hp).pmf x - (q.conditionalOn A hq).pmf x
    · rw [max_eq_right hd, mul_sub]
      exact (show p.probEvent A * (p.conditionalOn A hp).pmf x -
          p.probEvent A * (q.conditionalOn A hq).pmf x ≤ p.pmf x - q.pmf x by
        linarith).trans (le_max_right _ _)
    · rw [max_eq_left (le_of_lt (lt_of_not_ge hd)), mul_zero]
      exact le_max_left _ _
  · rw [ite_eq_right hx]
    have hpn : (p.conditionalOn A hp).pmf x = 0 := by
      rw [ite_eq_right hx] at hpr
      exact (mul_eq_zero.mp hpr).resolve_left hp.ne'
    have hqn : (q.conditionalOn A hq).pmf x = 0 := by
      rw [ite_eq_right hx] at hqr
      exact (mul_eq_zero.mp hqr).resolve_left hq.ne'
    change p.probEvent A * max 0 ((p.conditionalOn A hp).pmf x -
      (q.conditionalOn A hq).pmf x) ≤ 0
    rw [hpn, hqn]
    simp

/-- A symmetric larger-denominator conditioning bound in multiplicative
form, with strictly positive probability under both laws. -/
theorem conditionalOn_max_mul_tv_le (p q : FinDist α) (A : Set α)
    [DecidablePred (· ∈ A)] (hp : 0 < p.probEvent A) (hq : 0 < q.probEvent A) :
    max (p.probEvent A) (q.probEvent A) *
      (p.conditionalOn A hp).tv (q.conditionalOn A hq) ≤ p.tv q := by
  rcases le_total (q.probEvent A) (p.probEvent A) with h | h
  · rw [max_eq_left h]
    exact (p.conditionalOn_mul_tv_le_eventPositiveGap q A hp hq h).trans
      (p.eventPositiveGap_le_tv q A)
  · rw [max_eq_right h, tv_comm (p.conditionalOn A hp), tv_comm p q]
    exact (q.conditionalOn_mul_tv_le_eventPositiveGap p A hq hp h).trans
      (q.eventPositiveGap_le_tv p A)

private theorem tv_unit_cap (p q : FinDist α) : p.tv q ≤ 1 := by
  rw [← sum_positive_eq_tv, ← p.sum_one]
  apply Finset.sum_le_sum
  intro x _
  exact max_le (p.nonneg x) (sub_le_self _ (q.nonneg x))

/-- The sharp normalized conditioning bound, capped by one. -/
theorem conditionalOn_tv_le (p q : FinDist α) (A : Set α)
    [DecidablePred (· ∈ A)] (hp : 0 < p.probEvent A) (hq : 0 < q.probEvent A) :
    (p.conditionalOn A hp).tv (q.conditionalOn A hq) ≤
      min 1 (p.tv q / max (p.probEvent A) (q.probEvent A)) := by
  have hm : 0 < max (p.probEvent A) (q.probEvent A) :=
    hp.trans_le (le_max_left _ _)
  refine le_min (tv_unit_cap _ _) ((le_div_iff₀ hm).mpr ?_)
  rw [mul_comm]
  exact p.conditionalOn_max_mul_tv_le q A hp hq

/-- Shared bounded payoffs inherit the sharp conditional TV bound. -/
theorem conditionalOn_abs_expect_sub_le (p q : FinDist α) (A : Set α)
    [DecidablePred (· ∈ A)] (hp : 0 < p.probEvent A) (hq : 0 < q.probEvent A)
    (f : α → ℝ) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1) :
    |(p.conditionalOn A hp).expect f - (q.conditionalOn A hq).expect f| ≤
      min 1 (p.tv q / max (p.probEvent A) (q.probEvent A)) :=
  ((p.conditionalOn A hp).abs_expect_sub_le_tv (q.conditionalOn A hq) f h₀ h₁).trans
    (p.conditionalOn_tv_le q A hp hq)

/-- Comparing attained optimal decisions on the same menu costs at most
one conditional-TV tariff, even when their optimizing actions differ.
No optimizer existence, changing menus or likelihood-model estimates are
asserted. -/
theorem conditionalOn_optimum_gap_le {β : Type*} (p q : FinDist α) (A : Set α)
    [DecidablePred (· ∈ A)] (hp : 0 < p.probEvent A) (hq : 0 < q.probEvent A)
    (u : β → α → ℝ) (menu : Set β) (a b : β) (ha : a ∈ menu) (hb : b ∈ menu)
    (h₀ : ∀ z ∈ menu, ∀ x, 0 ≤ u z x) (h₁ : ∀ z ∈ menu, ∀ x, u z x ≤ 1)
    (hpa : ∀ z ∈ menu, (p.conditionalOn A hp).expect (u z) ≤
      (p.conditionalOn A hp).expect (u a))
    (hqb : ∀ z ∈ menu, (q.conditionalOn A hq).expect (u z) ≤
      (q.conditionalOn A hq).expect (u b)) :
    |(p.conditionalOn A hp).expect (u a) - (q.conditionalOn A hq).expect (u b)| ≤
      min 1 (p.tv q / max (p.probEvent A) (q.probEvent A)) := by
  have hA := abs_le.mp (p.conditionalOn_abs_expect_sub_le q A hp hq (u a) (h₀ a ha) (h₁ a ha))
  have hB := abs_le.mp (p.conditionalOn_abs_expect_sub_le q A hp hq (u b) (h₀ b hb) (h₁ b hb))
  exact abs_le.mpr ⟨by linarith [hB.1, hpa b hb], by linarith [hA.2, hqb a ha]⟩

end MathEconLib.Probability.FinDist
