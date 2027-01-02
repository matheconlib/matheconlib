/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.ChannelInformation
public import MathEconLib.Optimization.BudgetPrice
import Mathlib.Tactic.Linarith

/-!
# Finite rate–distortion and the value of information

Both orientations use all stochastic channels, with no full-support assumption.
In the distortion formulation the maximand is negative information, so the
dual lower bound on the required rate is the negative of the generic upper bound.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Decision.Channel
open Probability BudgetPrice

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Expected payoff or distortion under a state-contingent action law. -/
def average (π : FinDist S) (u : S → A → ℝ) (K : S → FinDist A) : ℝ :=
  ∑ s, π.pmf s * ∑ a, (K s).pmf a * u s a

theorem continuous_average (π : FinDist S) (u : S → A → ℝ) :
    Continuous (average π u) := by
  refine continuous_finsetSum _ fun s _ ↦ continuous_const.mul
    (continuous_finsetSum _ fun a _ ↦ Continuous.mul ?_ continuous_const)
  exact (continuous_apply a).comp (continuous_subtype_val.comp (continuous_apply s))

theorem average_mix (π : FinDist S) (u : S → A → ℝ) (K L : S → FinDist A)
    (t : unitInterval) :
    average π u (mix t K L) =
      (t : ℝ) * average π u K + (1 - (t : ℝ)) * average π u L := by
  unfold average
  rw [Finset.mul_sum, Finset.mul_sum _ _ (1 - (t : ℝ)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp only [mix, FinDist.mixture_pmf, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private theorem joint_mix (π : FinDist S) (u : S → A → ℝ)
    (K L : S → FinDist A) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ M, information π M ≤ a * information π K + b * information π L ∧
      average π u M = a * average π u K + b * average π u L := by
  let t : unitInterval := ⟨a, ha.le, by linarith⟩
  have ht : (t : ℝ) = a := rfl
  have he : 1 - a = b := by linarith
  refine ⟨mix t K L, ?_, ?_⟩
  · simpa only [ht, he] using information_mix_le π K L t ha (by rw [ht]; linarith)
  · simpa only [ht, he] using average_mix π u K L t

/-- Every nonnegative information budget admits an optimal decision channel.
A constant action law supplies strict feasibility at every positive budget. -/
theorem information_budget [Nonempty A] (π : FinDist S) (u : S → A → ℝ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K, PricedOptimum (information π) (average π u) C K := by
  classical
  obtain ⟨a⟩ := ‹Nonempty A›
  refine solve (continuous_information π) (continuous_average π u)
    ⟨fun _ ↦ FinDist.pure a, (information_const π _).le.trans hC⟩ ?_
  intro K L α β hα hβ h
  obtain ⟨M, hi, hu⟩ := joint_mix π u K L α β hα hβ h
  exact ⟨M, hi, hu.ge⟩

/-- Every feasible distortion target admits a minimum-information channel.
Strong duality holds even at the minimum attainable distortion. -/
theorem rate_distortion (π : FinDist S) (d : S → A → ℝ)
    {D : ℝ} (feas : ∃ K, average π d K ≤ D) :
    ∃ K, PricedOptimum (average π d) (fun L ↦ -information π L) D K := by
  refine solve (continuous_average π d) (continuous_information π).neg feas ?_
  intro K L α β hα hβ h
  obtain ⟨M, hi, hd⟩ := joint_mix π d K L α β hα hβ h
  exact ⟨M, hd.le, by linarith⟩

/-- The required rate equals the supremum of penalized lower bounds.
For fixed p the bound equals infimum over channels of I + p (distortion − target). -/
theorem rate_distortion_lub (π : FinDist S) (d : S → A → ℝ)
    {D : ℝ} (feas : ∃ K, average π d K ≤ D) :
    ∃ K, average π d K ≤ D ∧
      (∀ L, average π d L ≤ D → information π K ≤ information π L) ∧
      IsLUB ((fun p ↦ -dual (average π d) (fun L ↦ -information π L) D p) '' Set.Ici 0)
        (information π K) := by
  obtain ⟨K, hk, ho, hg, _⟩ := rate_distortion π d feas
  refine ⟨K, hk, fun L hl ↦ neg_le_neg_iff.mp (ho L hl), ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact neg_le.mp (hg.1 (Set.mem_image_of_mem _ hp))
  · intro z hz
    apply neg_le_neg_iff.mp
    apply hg.2
    rintro _ ⟨p, hp, rfl⟩
    exact neg_le.mp (hz (Set.mem_image_of_mem _ hp))

/-- A finite price per nat implements the optimum for every positive budget.
It is the smallest such price, including when the maximizer is not unique. -/
theorem least_information_price [Nonempty A] (π : FinDist S) (u : S → A → ℝ)
    {C : ℝ} (hC : 0 < C) :
    ∃ K p, Supports (information π) (average π u) C K p ∧
      dual (information π) (average π u) C p = average π u K ∧
      ∀ q, Supports (information π) (average π u) C K q → p ≤ q := by
  classical
  obtain ⟨K, _, _, _, prices⟩ := information_budget π u hC.le
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨p, hp, hleast⟩ := prices
    ⟨fun _ ↦ FinDist.pure a, by rw [information_const]; exact hC⟩
  exact ⟨K, p, hp, dual_eq hp, hleast⟩

/-- Concavity in available nats, stated directly for optimal policies.
No price is needed at zero. -/
theorem value_concave (π : FinDist S) (u : S → A → ℝ)
    {C D a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {K L M : S → FinDist A} (hk : information π K ≤ C) (hl : information π L ≤ D)
    (hm : PricedOptimum (information π) (average π u) (a * C + b * D) M) :
    a * average π u K + b * average π u L ≤ average π u M := by
  obtain ⟨N, hi, he⟩ := joint_mix π u K L a b ha hb hab
  exact he.ge.trans (hm.2.1 N (hi.trans (add_le_add
    (mul_le_mul_of_nonneg_left hk ha.le) (mul_le_mul_of_nonneg_left hl hb.le))))

end MathEconLib.Decision.Channel
