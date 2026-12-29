/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.ConditionalOn
import Mathlib.Tactic.Linarith

/-!
# Survival-adjusted Bellman bounds

A benchmark can understate the best one-step return by at most ε on a live region.
If every available action stays in the region with probability at most q and the benchmark
covers optimal value on supported exits, the full shortfall is at most ε / (1 - β q).

For stopping, take the benchmark to be immediate sale proceeds, extended by zero at a
zero-payoff absorbing exit. Death and voluntary sale both leave the live region.
The estimate is one-sided and allows state-dependent survival and arbitrary live transitions.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] [DecidableEq S]

private theorem expect_le_mass_mul (p : FinDist S) (R : Finset S) (f : S → ℝ) (m : ℝ)
    (inside : ∀ t ∈ R, f t ≤ m) (outside : ∀ t ∈ p.support, t ∉ R → f t ≤ 0) :
    p.expect f ≤ p.probEvent (↑R : Set S) * m := by
  refine (p.expect_mono_of_support f (fun t ↦ if t ∈ R then m else 0) ?_).trans_eq ?_
  · intro t ht
    split
    · exact inside t ‹_›
    · exact outside t ht ‹_›
  · rw [FinDist.expect_eq_sum, FinDist.probEvent_eq_sum_ite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t ∈ R <;> simp [ht, smul_eq_mul, FinDist.pmf_eq_coe]

/-- Test each action against its own probability of staying live. This avoids combining
the largest one-step gain with the survival probability of an unrelated action. -/
theorem value_sub_le_of_row_bound (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (R : Finset S) (b : S → ℝ) {D : ℝ}
    (step : ∀ i ∈ R, ∀ a ∈ M.menu i, score M β b i a ≤
      b i + (1 - (β : ℝ) * (M.row i a).probEvent (↑R : Set S)) * D)
    (exit : ∀ i ∈ R, ∀ a ∈ M.menu i, ∀ t ∈ (M.row i a).support, t ∉ R →
      valueFunction M β hβ t ≤ b t)
    {s : S} (hs : s ∈ R) : valueFunction M β hβ s - b s ≤ D := by
  let v := valueFunction M β hβ
  let d := fun t ↦ v t - b t
  obtain ⟨i, hi, hm⟩ := R.exists_max_image d ⟨s, hs⟩
  refine (hm s hs).trans ?_
  obtain ⟨a, ha, he⟩ := attained M β v i
  have hv : v i = score M β v i a := (congrFun (fixed M β hβ) i).symm.trans he
  have hh := expect_le_mass_mul (M.row i a) R d (d i) hm
    (fun t ht hout ↦ sub_nonpos.mpr (exit i hi a ha t ht hout))
  have hdiff : (M.row i a).expect v - (M.row i a).expect b ≤
      (M.row i a).probEvent (↑R : Set S) * d i := by
    rw [← FinDist.expect_sub]
    exact hh
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hden : 0 < 1 - (β : ℝ) * (M.row i a).probEvent (↑R : Set S) :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right β.coe_nonneg
      ((M.row i a).probEvent_le_one _)) hb)
  have hstep := step i hi a ha
  unfold score at hv hstep
  apply le_of_mul_le_mul_left _ hden
  have hd : d i = v i - b i := rfl
  linarith only [hd, hv, hstep, mul_le_mul_of_nonneg_left hdiff β.coe_nonneg]

/-- An upper bound on the one-step gain over a benchmark propagates at the discount
times the probability of staying in the live region. Only supported exits need a bound. -/
theorem value_sub_le_of_survival (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (R : Finset S) (b : S → ℝ) {ε q : ℝ} (hε : 0 ≤ ε) (hq : q ≤ 1)
    (step : ∀ i ∈ R, ∀ a ∈ M.menu i, score M β b i a ≤ b i + ε)
    (stay : ∀ i ∈ R, ∀ a ∈ M.menu i, (M.row i a).probEvent (↑R : Set S) ≤ q)
    (exit : ∀ i ∈ R, ∀ a ∈ M.menu i, ∀ t ∈ (M.row i a).support, t ∉ R →
      valueFunction M β hβ t ≤ b t)
    {s : S} (hs : s ∈ R) :
    valueFunction M β hβ s - b s ≤ ε / (1 - (β : ℝ) * q) := by
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hden : 0 < 1 - (β : ℝ) * q :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right β.coe_nonneg hq) hb)
  refine value_sub_le_of_row_bound M β hβ R b ?_ exit hs
  intro i hi a ha
  refine (step i hi a ha).trans (add_le_add_right ?_ _)
  calc
    ε = (1 - (β : ℝ) * q) * (ε / (1 - (β : ℝ) * q)) :=
      (mul_div_cancel₀ ε hden.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (stay i hi a ha) β.coe_nonneg) _)
      (div_nonneg hε hden.le)

/-- Every admissible triple attains the bound with a genuine stop action. The live state
is true. False is an absorbing zero-payoff exit. Stopping pays zero and continuing pays
ε immediately and survives with probability q. The benchmark is identically zero. -/
theorem exists_attaining_survival_bound (β : ℝ≥0) (hβ : β < 1)
    {ε q : ℝ} (hε : 0 ≤ ε) (hq₀ : 0 ≤ q) (hq : q ≤ 1) :
    ∃ M : Model Bool Bool,
      (∀ i, M.menu i = Finset.univ) ∧
      (∀ i, M.reward i false = 0 ∧ M.row i false = FinDist.pure false) ∧
      (∀ a, M.reward false a = 0 ∧ M.row false a = FinDist.pure false) ∧
      M.reward true true = ε ∧ (M.row true true).probEvent {true} = q ∧
      (∀ a, score M β (fun _ ↦ 0) true a ≤ ε) ∧
      (∀ a, (M.row true a).probEvent {true} ≤ q) ∧
      valueFunction M β hβ false = 0 ∧
      valueFunction M β hβ true = ε / (1 - (β : ℝ) * q) := by
  let p : FinDist Bool :=
    ⟨fun i ↦ if i then q else 1 - q, by
      constructor
      · intro i
        cases i
        · exact sub_nonneg.mpr hq
        · exact hq₀
      · simp⟩
  let M : Model Bool Bool :=
    { menu := fun _ ↦ Finset.univ
      available := fun _ ↦ ⟨true, Finset.mem_univ _⟩
      reward := fun i a ↦ if i && a then ε else 0
      row := fun i a ↦ if i && a then p else FinDist.pure false }
  let v := fun i : Bool ↦ if i then ε / (1 - (β : ℝ) * q) else 0
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hd : 0 < 1 - (β : ℝ) * q :=
    sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right β.coe_nonneg hq) hb)
  have hp : p.probEvent {true} = q := by
    simp [FinDist.probEvent_eq_sum_ite, show p true = q from rfl]
  have hc : score M β v true true = v true := by
    have he : p.expect v = q * v true := by
      simp [FinDist.expect_eq_sum, show p true = q from rfl, v, smul_eq_mul]
    change ε + (β : ℝ) * p.expect v = v true
    rw [he]
    have hv : v true * (1 - (β : ℝ) * q) = ε := div_mul_cancel₀ _ hd.ne'
    linarith only [hv]
  have hz (i a : Bool) (h : (i && a) = false) : score M β v i a = 0 := by
    simp [score, M, h, FinDist.expect_pure, v]
  have heq : v = valueFunction M β hβ := by
    apply (contracts M β hβ).fixedPoint_unique
    funext i
    apply le_antisymm
    · apply Finset.sup'_le
      intro a _
      cases i <;> cases a
      · exact (hz _ _ rfl).le
      · exact (hz _ _ rfl).le
      · exact (hz _ _ rfl).le.trans (div_nonneg hε hd.le)
      · exact hc.le
    · have h := score_le_bellman M β v i (a := true) (Finset.mem_univ _)
      cases i
      · exact (hz false true rfl).symm.le.trans h
      · exact hc.symm.le.trans h
  refine ⟨M, fun i ↦ rfl, ?_, ?_, rfl, hp, ?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> exact ⟨rfl, rfl⟩
  · intro a; cases a <;> exact ⟨rfl, rfl⟩
  · intro a; cases a <;> simp [score, M, FinDist.expect_const, hε]
  · intro a
    cases a
    · simp [M, FinDist.probEvent_eq_sum_ite, hq₀]
    · exact hp.le
  · rw [← heq]; rfl
  · rw [← heq]; rfl

end MathEconLib.DynamicProgramming.StochasticBellman
