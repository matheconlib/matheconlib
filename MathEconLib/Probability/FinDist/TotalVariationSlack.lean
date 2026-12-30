/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact slack in finite total variation payoff bounds

The shared half-L1 convention of #804 bounds the payoff gap by the payoff range times total
variation. The difference between this bound and the actual gap is precisely the total surplus
mass times its shortfall from the upper payoff endpoint, plus the total deficit mass times its
excess above the lower endpoint.

This gives equality criteria that distinguish overlapping laws from disjoint point masses, and
arbitrary payoffs from maximizing indicators.

## Main statements

* `FinDist.tv_mul_sub_expect_sub_eq`: exact oriented payoff slack.
* `FinDist.expect_sub_eq_tv_mul_iff`: equality on an interval.
* `FinDist.exists_expect_sub_eq_tv_mul`: attainable interval bound.

The half-L1 convention and payoff-span foundation are Bo Cowgill and Sven Benson's #804.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α]

private lemma sum_pmf_sub_eq_zero (p q : FinDist α) :
    ∑ x, (p.pmf x - q.pmf x) = 0 := by
  rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]

/-- The exact gap from the range-times-TV certificate is a sum of signed mass
mismatches priced at their distance from the corresponding payoff endpoint.
This algebraic identity does not require the payoffs to lie in the interval. -/
theorem tv_mul_sub_expect_sub_eq (p q : FinDist α) (f : α → ℝ) (l u : ℝ) :
    p.tv q * (u - l) - (p.expect f - q.expect f) =
      ∑ x, if q.pmf x ≤ p.pmf x then (p.pmf x - q.pmf x) * (u - f x)
        else (q.pmf x - p.pmf x) * (f x - l) := by
  classical
  let w : α → ℝ := fun x ↦ p.pmf x - q.pmf x
  have hw : ∑ x, w x = 0 := sum_pmf_sub_eq_zero p q
  have hexp : p.expect f - q.expect f = ∑ x, w x * f x := by
    simp only [expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul, w]
  rw [hexp, tv]
  change (∑ x, |w x|) / 2 * (u - l) - ∑ x, w x * f x = _
  calc
    _ = (∑ x, |w x| * ((u - l) / 2)) - (∑ x, w x * f x) +
        (∑ x, w x * ((u + l) / 2)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hw, zero_mul]
      ring
    _ = ∑ x, (|w x| * ((u - l) / 2) - w x * f x + w x * ((u + l) / 2)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [w]
      split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
        ring

/-- A bounded payoff attains the oriented TV certificate exactly when it equals
the upper endpoint on each strict surplus cell and the lower endpoint on each
strict deficit cell. Equal-mass cells are unconstrained beyond the interval. -/
theorem expect_sub_eq_tv_mul_iff (p q : FinDist α) (f : α → ℝ) (l u : ℝ)
    (hl : ∀ x, l ≤ f x) (hu : ∀ x, f x ≤ u) :
    p.expect f - q.expect f = p.tv q * (u - l) ↔
      (∀ x, q.pmf x < p.pmf x → f x = u) ∧
      (∀ x, p.pmf x < q.pmf x → f x = l) := by
  classical
  let s : α → ℝ := fun x ↦
    if q.pmf x ≤ p.pmf x then (p.pmf x - q.pmf x) * (u - f x)
    else (q.pmf x - p.pmf x) * (f x - l)
  have hs (x : α) : 0 ≤ s x := by
    dsimp only [s]
    split_ifs with h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hu x))
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (sub_nonneg.mpr (hl x))
  have hgap : p.tv q * (u - l) - (p.expect f - q.expect f) = ∑ x, s x :=
    tv_mul_sub_expect_sub_eq p q f l u
  constructor
  · intro h
    have hz : ∑ x, s x = 0 := by rw [h, sub_self] at hgap; exact hgap.symm
    have hcell (x : α) : s x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hs x).mp hz x (Finset.mem_univ x)
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hh := hcell x
      rw [show s x = (p.pmf x - q.pmf x) * (u - f x) by
        simp only [s, ite_eq_left (le_of_lt hx)]] at hh
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_pos.mpr hx).ne')).symm
    · have hh := hcell x
      rw [show s x = (q.pmf x - p.pmf x) * (f x - l) by
        simp only [s, ite_eq_right (not_le_of_gt hx)]] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_pos.mpr hx).ne')
  · rintro ⟨hp, hq⟩
    have hcell (x : α) : s x = 0 := by
      dsimp only [s]
      split_ifs with hx
      · rcases hx.lt_or_eq with hlt | he
        · rw [hp x hlt, sub_self, mul_zero]
        · rw [he, sub_self, zero_mul]
      · rw [hq x (lt_of_not_ge hx), sub_self, mul_zero]
    rw [Finset.sum_eq_zero fun x _ ↦ hcell x] at hgap
    exact (sub_eq_zero.mp hgap).symm

/-- Every pair of finite laws attains the oriented TV bound on every nonempty
payoff interval, via the indicator of the surplus cells. -/
theorem exists_expect_sub_eq_tv_mul (p q : FinDist α) (l u : ℝ) (hlu : l ≤ u) :
    ∃ f : α → ℝ, (∀ x, l ≤ f x) ∧ (∀ x, f x ≤ u) ∧
      p.expect f - q.expect f = p.tv q * (u - l) := by
  classical
  let f : α → ℝ := fun x ↦ if q.pmf x ≤ p.pmf x then u else l
  have hl (x : α) : l ≤ f x := by dsimp only [f]; split_ifs <;> first | exact hlu | rfl
  have hu (x : α) : f x ≤ u := by dsimp only [f]; split_ifs <;> first | exact hlu | rfl
  refine ⟨f, hl, hu, (expect_sub_eq_tv_mul_iff p q f l u hl hu).mpr ?_⟩
  exact ⟨fun x h ↦ by simp only [f, ite_eq_left (le_of_lt h)],
    fun x h ↦ by simp only [f, ite_eq_right (not_le_of_gt h)]⟩

end MathEconLib.Probability.FinDist
