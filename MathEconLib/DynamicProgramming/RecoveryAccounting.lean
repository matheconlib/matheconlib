/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Robust recovery accounting

Evaluate fixed Markov policies on separate harm channels by the native singleton-menu
Bellman model. A simplex of nonnegative normalized valuations averages the channel
costs in a declared common accounting scale. The incremental program fee is paid
upfront, after discounting the subsequent cost streams.

This is fixed-policy accounting, not a claim about intervention effectiveness.
The exact worst valuation is a pure weight on a least-improved channel.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal Finset

namespace MathEconLib.DynamicProgramming.RecoveryAccounting

variable {S C : Type*} [Fintype S] [Fintype C]

/-- A fixed Markov policy as a singleton-menu stochastic model, with costs rather than rewards. -/
def fixedModel (row : S → FinDist S) (cost : S → ℝ) : StochasticBellman.Model S Unit where
  menu := fun _ ↦ {()}
  available := fun _ ↦ singleton_nonempty _
  reward := fun s _ ↦ cost s
  row := fun s _ ↦ row s

/-- Lifetime cost of one channel under a specified fixed policy. -/
def lifetime (row : S → FinDist S) (cost : S → ℝ) (β : ℝ≥0) (hβ : β < 1) : S → ℝ :=
  StochasticBellman.valueFunction (fixedModel row cost) β hβ

private theorem bellman_singleton (row : S → FinDist S) (cost : S → ℝ)
    (β : ℝ≥0) (v : S → ℝ) (s : S) :
    StochasticBellman.bellman (fixedModel row cost) β v s =
      cost s + (β : ℝ) * (row s).expect v := by
  obtain ⟨a, _, ha⟩ := StochasticBellman.attained (fixedModel row cost) β v s
  exact ha

/-- The lifetime cost satisfies the discounted fixed-policy recursion. -/
theorem lifetime_fixed (row : S → FinDist S) (cost : S → ℝ) (β : ℝ≥0)
    (hβ : β < 1) (s : S) :
    lifetime row cost β hβ s =
      cost s + (β : ℝ) * (row s).expect (lifetime row cost β hβ) := by
  calc
    _ = StochasticBellman.bellman (fixedModel row cost) β (lifetime row cost β hβ) s :=
      (congrFun (StochasticBellman.fixed (fixedModel row cost) β hβ) s).symm
    _ = _ := bellman_singleton row cost β _ s

/-- The unique solution to the fixed-policy recursion is the native Bellman value. -/
theorem eq_lifetime (row : S → FinDist S) (cost : S → ℝ) (β : ℝ≥0)
    (hβ : β < 1) (v : S → ℝ)
    (hv : ∀ s, v s = cost s + (β : ℝ) * (row s).expect v) :
    v = lifetime row cost β hβ := by
  apply (StochasticBellman.contracts (fixedModel row cost) β hβ).fixedPoint_unique
  funext s
  rw [bellman_singleton]
  exact (hv s).symm

/-- Nonnegative one-period costs give nonnegative lifetime costs. -/
theorem lifetime_nonneg (row : S → FinDist S) (cost : S → ℝ)
    (β : ℝ≥0) (hβ : β < 1) (hc : ∀ s, 0 ≤ cost s) (s : S) :
    0 ≤ lifetime row cost β hβ s := by
  classical
  let v := lifetime row cost β hβ
  obtain ⟨t, _, ht⟩ := univ.exists_min_image v ⟨s, mem_univ _⟩
  have he : v t ≤ (row t).expect v := by
    rw [← (row t).expect_const (v t)]
    exact (row t).expect_mono _ _ (fun u ↦ ht u (mem_univ _))
  have hf := lifetime_fixed row cost β hβ t
  change v t = cost t + (β : ℝ) * (row t).expect v at hf
  have hp : 0 ≤ (1 - (β : ℝ)) * v t := by
    linarith only [hc t, hf, mul_le_mul_of_nonneg_left he β.coe_nonneg]
  have hvt : 0 ≤ v t := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr (show (β : ℝ) < 1 from hβ)) hn).not_ge hp
  exact hvt.trans (ht s (mem_univ _))

private theorem expect_exchange (p : FinDist S) (w : FinDist C) (f : C → S → ℝ) :
    p.expect (fun s ↦ w.expect (fun c ↦ f c s)) =
      w.expect (fun c ↦ p.expect (f c)) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Weighting channels before evaluation equals weighting their lifetime costs after evaluation. -/
theorem lifetime_weighted (row : S → FinDist S) (cost : C → S → ℝ)
    (β : ℝ≥0) (hβ : β < 1) (w : FinDist C) (s : S) :
    lifetime row (fun t ↦ w.expect (fun c ↦ cost c t)) β hβ s =
      w.expect (fun c ↦ lifetime row (cost c) β hβ s) := by
  let v := fun t ↦ w.expect (fun c ↦ lifetime row (cost c) β hβ t)
  have hv : ∀ t, v t = w.expect (fun c ↦ cost c t) + (β : ℝ) * (row t).expect v := by
    intro t
    change w.expect (fun c ↦ lifetime row (cost c) β hβ t) = _
    have he : (row t).expect v = w.expect
        (fun c ↦ (row t).expect (lifetime row (cost c) β hβ)) :=
      expect_exchange (row t) w _
    rw [he]
    have hm := w.expect_smul (β : ℝ) (fun c ↦ (row t).expect (lifetime row (cost c) β hβ))
    simp only [smul_eq_mul] at hm
    rw [← hm, ← w.expect_add]
    congr 1
    funext c
    exact lifetime_fixed row (cost c) β hβ t
  exact (congrFun (eq_lifetime row _ β hβ v hv) s).symm

/-- Each component's saved lifetime cost, before incremental program expenditure. -/
def improvement (baselineRow trialRow : S → FinDist S) (baseline trial : C → S → ℝ)
    (β : ℝ≥0) (hβ : β < 1) (s : S) (c : C) : ℝ :=
  lifetime baselineRow (baseline c) β hβ s - lifetime trialRow (trial c) β hβ s

/-- All admissible normalized valuations agree that the proposed fee does not exceed the savings.
Equivalently, the all-in trial cost must not exceed baseline in every channel separately. -/
theorem robust_fee_iff (baselineRow trialRow : S → FinDist S)
    (baseline trial : C → S → ℝ) (β : ℝ≥0) (hβ : β < 1) (s : S) (fee : ℝ) :
    (∀ w : FinDist C, fee +
      lifetime trialRow (fun t ↦ w.expect (fun c ↦ trial c t)) β hβ s ≤
      lifetime baselineRow (fun t ↦ w.expect (fun c ↦ baseline c t)) β hβ s) ↔
    ∀ c, fee ≤ improvement baselineRow trialRow baseline trial β hβ s c := by
  classical
  constructor
  · intro h c
    have hh := h (FinDist.pure c)
    rw [lifetime_weighted, lifetime_weighted, FinDist.expect_pure, FinDist.expect_pure] at hh
    unfold improvement
    linarith only [hh]
  · intro h w
    rw [lifetime_weighted, lifetime_weighted]
    have hh := w.expect_mono (fun _ ↦ fee)
      (improvement baselineRow trialRow baseline trial β hβ s) h
    rw [w.expect_const] at hh
    unfold improvement at hh
    rw [FinDist.expect_sub] at hh
    linarith only [hh]

/-- The maximal robust fee is attained by a lowest-improved channel; the same pure valuation
witnesses failure of every strictly larger fee. -/
theorem exists_worst_valuation [Nonempty C]
    (baselineRow trialRow : S → FinDist S)
    (baseline trial : C → S → ℝ) (β : ℝ≥0) (hβ : β < 1) (s : S) :
    ∃ c₀ : C, ∀ fee : ℝ,
      (∀ w : FinDist C, fee +
        lifetime trialRow (fun t ↦ w.expect (fun c ↦ trial c t)) β hβ s ≤
        lifetime baselineRow (fun t ↦ w.expect (fun c ↦ baseline c t)) β hβ s) ↔
      fee ≤ improvement baselineRow trialRow baseline trial β hβ s c₀ := by
  classical
  obtain ⟨c₀, _, hc⟩ := univ.exists_min_image
    (improvement baselineRow trialRow baseline trial β hβ s) univ_nonempty
  refine ⟨c₀, fun fee ↦ (robust_fee_iff baselineRow trialRow baseline trial β hβ s fee).trans ?_⟩
  exact ⟨fun h ↦ h c₀, fun h c ↦ h.trans (hc c (mem_univ _))⟩

/-- Strict robust improvement is possible exactly at fees strictly below every component gain.
A pure valuation on a failing channel supplies the converse. -/
theorem robust_strict_fee_iff [Nonempty C] (baselineRow trialRow : S → FinDist S)
    (baseline trial : C → S → ℝ) (β : ℝ≥0) (hβ : β < 1) (s : S) (fee : ℝ) :
    (∀ w : FinDist C, fee +
      lifetime trialRow (fun t ↦ w.expect (fun c ↦ trial c t)) β hβ s <
      lifetime baselineRow (fun t ↦ w.expect (fun c ↦ baseline c t)) β hβ s) ↔
    ∀ c, fee < improvement baselineRow trialRow baseline trial β hβ s c := by
  classical
  constructor
  · intro h c
    have hh := h (FinDist.pure c)
    rw [lifetime_weighted, lifetime_weighted, FinDist.expect_pure, FinDist.expect_pure] at hh
    unfold improvement
    linarith only [hh]
  · intro h w
    obtain ⟨c₀, hc₀⟩ := exists_worst_valuation baselineRow trialRow baseline trial β hβ s
    have hh := (hc₀ _).mpr (le_refl _) w
    linarith only [h c₀, hh]

/-- A fixed deterministic successor gives an explicit discounted cost ledger. -/
theorem lifetime_const_successor [DecidableEq S] (t : S) (cost : S → ℝ)
    (β : ℝ≥0) (hβ : β < 1) (s : S) :
    lifetime (fun _ ↦ FinDist.pure t) cost β hβ s =
      cost s + (β : ℝ) * (cost t / (1 - (β : ℝ))) := by
  have hn : 1 - (β : ℝ) ≠ 0 := (sub_pos.mpr (show (β : ℝ) < 1 from hβ)).ne'
  have h := eq_lifetime (fun _ ↦ FinDist.pure t) cost β hβ
    (fun u ↦ cost u + (β : ℝ) * (cost t / (1 - (β : ℝ)))) (by
      intro u
      rw [FinDist.expect_pure]
      field_simp [hn]
      ring)
  exact (congrFun h s).symm

end MathEconLib.DynamicProgramming.RecoveryAccounting
