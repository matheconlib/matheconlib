/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.IncreasingConcave
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Investment thresholds with learning

Installing now yields m + s. Here s is a transfer paid once upon installation,
available today and later. Waiting pays W(s) in present value. A Lipschitz
constant below one for W gives a unique indifference transfer and a sharp
minimum nonnegative grant after including abandonment at zero.

For one review date, x is the conditional expected net project payoff upon
receiving a report. Its mean is the payoff from committing today. Waiting
costs c today and gives the discounted right to decline after the report.
This is a risk-neutral comparison. Increased uncertainty refers to a
mean-preserving spread of conditional means, with the same timing and cost.

See Dixit and Pindyck (1994), *Investment under Uncertainty*, chapter 2.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.InvestmentThreshold

variable {β : ℝ≥0} (hβ : β < 1) (m : ℝ) {W : ℝ → ℝ} (hW : LipschitzWith β W)

include hβ hW in
/-- Net waiting value is a contraction in the transfer. -/
theorem contracts_net : ContractingWith β (fun s ↦ W s - m) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hW.dist_le_mul s t

/-- Signed transfer at which immediate installation ties with delay. -/
def cutoff : ℝ := ContractingWith.fixedPoint _ (contracts_net hβ m hW)

/-- The cutoff includes the value of keeping eligibility for the subsidy. -/
theorem cutoff_eq : m + cutoff hβ m hW = W (cutoff hβ m hW) := by
  have h : W (cutoff hβ m hW) - m = cutoff hβ m hW :=
    (contracts_net hβ m hW).fixedPoint_isFixedPt
  linarith

include hW in
/-- Each additional unit of grant increases the advantage of installing now
over waiting by at least one minus the continuation Lipschitz bound. -/
theorem advantage_growth (s t : ℝ) (hst : s ≤ t) :
    (1 - (β : ℝ)) * (t - s) ≤ (m + t - W t) - (m + s - W s) := by
  have h := hW.dist_le_mul t s
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  linarith only [(le_abs_self _).trans h]

include hβ hW in
private theorem strict_advantage : StrictMono (fun s ↦ m + s - W s) := by
  intro s t h
  exact sub_pos.mp ((mul_pos (sub_pos.mpr (show (β : ℝ) < 1 from hβ))
    (sub_pos.mpr h)).trans_le (advantage_growth m hW s t h.le))

/-- Weak preference for installation over waiting, including the tie. -/
theorem install_vs_wait_iff (s : ℝ) :
    W s ≤ m + s ↔ cutoff hβ m hW ≤ s := by
  rw [← (strict_advantage hβ m hW).le_iff_le (a := cutoff hβ m hW) (b := s)]
  simp only [cutoff_eq, sub_self, sub_nonneg]

/-- Strict preference for installation over waiting. -/
theorem strict_install_iff (s : ℝ) :
    W s < m + s ↔ cutoff hβ m hW < s := by
  rw [← (strict_advantage hβ m hW).lt_iff_lt (a := cutoff hβ m hW) (b := s)]
  simp only [cutoff_eq, sub_self, sub_pos]

/-- Minimum feasible grant for immediate adoption, allowing abandonment at
zero. An arbitrary increase above this minimum makes adoption strictly best. -/
def grant : ℝ := max 0 (max (-m) (cutoff hβ m hW))

/-- Exact grant test. Below the cutoff some alternative strictly dominates. -/
theorem grant_le_iff (s : ℝ) :
    grant hβ m hW ≤ s ↔ 0 ≤ s ∧ max 0 (W s) ≤ m + s := by
  rw [grant, max_le_iff, max_le_iff, max_le_iff, install_vs_wait_iff hβ m hW]
  constructor <;> rintro ⟨ha, hb, hc⟩ <;> exact ⟨ha, by linarith, hc⟩

/-- The minimum is attained. -/
theorem isLeast_grant :
    IsLeast {s : ℝ | 0 ≤ s ∧ max 0 (W s) ≤ m + s} (grant hβ m hW) :=
  ⟨(grant_le_iff hβ m hW _).mp le_rfl, fun s hs ↦ (grant_le_iff hβ m hW s).mpr hs⟩

/-- Any strictly larger grant makes waiting and abandonment strictly worse. -/
theorem strict_of_grant_lt {s : ℝ} (h : grant hβ m hW < s) : max 0 (W s) < m + s := by
  obtain ⟨_, h₁, h₂⟩ := (show 0 < s ∧ -m < s ∧ cutoff hβ m hW < s by
    simpa only [grant, max_lt_iff] using h)
  exact max_lt (by linarith) ((strict_install_iff hβ m hW s).mpr h₂)

/-- A higher continuation value raises the cutoff. Strictness only needs to
be checked at the old indifference transfer. -/
theorem cutoff_lt_iff {V : ℝ → ℝ} (hV : LipschitzWith β V) :
    cutoff hβ m hW < cutoff hβ m hV ↔ W (cutoff hβ m hW) < V (cutoff hβ m hW) := by
  rw [← not_le, ← install_vs_wait_iff, cutoff_eq, not_le]

/-- Strict delay beats both other choices exactly below the indifference
transfer while the waiting opportunity still has positive value. -/
theorem strict_wait_iff (s : ℝ) :
    max 0 (m + s) < W s ↔ 0 < W s ∧ s < cutoff hβ m hW := by
  rw [max_lt_iff, ← not_le (a := cutoff hβ m hW), ← install_vs_wait_iff, not_le]

/-- The grant rises strictly iff waiting beats installation at the old
minimum. This includes a binding zero-grant or break-even constraint. -/
theorem grant_lt_iff {V : ℝ → ℝ} (hV : LipschitzWith β V) :
    grant hβ m hW < grant hβ m hV ↔ m + grant hβ m hW < V (grant hβ m hW) := by
  have h := (isLeast_grant hβ m hW).1
  rw [← not_le, grant_le_iff, and_iff_right h.1, max_le_iff,
    and_iff_right (max_le_iff.mp h.2).1, not_le]

include hβ in
open StochasticBellman in
/-- At a controlled review date the optimal control may also respond to
the grant. If next period's value can move by at most the change in the
one-time transfer, the optimized continuation meets the cutoff hypothesis. -/
theorem bellman_lipschitz {S A : Type*} [Fintype S] (M : Model S A) (i : S)
    (V : ℝ → S → ℝ) (hV : ∀ s t j, V s j ≤ V t j + |s - t|) :
    LipschitzWith β (fun s ↦ bellman M β (V s) i) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  have hv : ‖V s - V t‖ ≤ |s - t| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have h := hV t s j
    rw [abs_sub_comm] at h
    constructor <;> linarith only [h, hV s t j]
  have h := (contracts M β hβ).2.dist_le_mul (V s) (V t)
  rw [dist_eq_norm, dist_eq_norm] at h
  rw [Real.dist_eq, Real.dist_eq]
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hv β.coe_nonneg))
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using
    norm_le_pi_norm (bellman M β (V s) - bellman M β (V t)) i

variable {I J : Type*} [Fintype I] [Fintype J] (p : FinDist I) (x : I → ℝ)
  (b : ℝ≥0) (c : ℝ)

/-- Buy only on favorable reports at the review date. -/
def wait (s : ℝ) : ℝ := (b : ℝ) * p.expect (fun i ↦ max (s + x i) 0) - c

/-- Paying the grant only upon exercise bounds the response of delay. -/
theorem wait_lipschitz : LipschitzWith b (wait p x b c) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  unfold wait
  rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
    abs_of_nonneg b.coe_nonneg]
  apply mul_le_mul_of_nonneg_left _ b.coe_nonneg
  apply FinDist.abs_expect_sub_le_of_forall
  intro i
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [add_sub_add_right_eq_sub])

/-- Avoided downside net of discounting and the information cost. -/
theorem wait_sub_now (s : ℝ) :
    wait p x b c s - (p.expect x + s) =
      (b : ℝ) * p.expect (fun i ↦ max (-s - x i) 0) -
        ((1 - (b : ℝ)) * (p.expect x + s) + c) := by
  have e : (fun i ↦ max (s + x i) 0) =
      (fun i ↦ s + x i) + (fun i ↦ max (-s - x i) 0) := by
    funext i
    simp only [Pi.add_apply]
    rcases le_total 0 (s + x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -s - x i ≤ 0), add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -s - x i)]
      ring
  rw [wait, e, FinDist.expect_add, FinDist.expect_const_add]
  ring

/-- When adoption already covers its cost, delay strictly beats both
alternatives iff the discounted downside avoided exceeds both costs. -/
theorem learn_iff (s : ℝ) (h : 0 ≤ p.expect x + s) :
    max 0 (p.expect x + s) < wait p x b c s ↔
      (1 - (b : ℝ)) * (p.expect x + s) + c < (b : ℝ) * p.expect (fun i ↦ max (-s - x i) 0) := by
  rw [max_eq_right h, ← sub_pos, wait_sub_now, sub_pos]

variable (q : FinDist J) (y : J → ℝ)

/-- A mean-preserving spread raises the value of delay at every grant.
Different lotteries may have different report spaces. -/
theorem wait_le_of_spread (he : p.expect x = q.expect y)
    (hr : q.IncreasingConcaveLE y p x) (s : ℝ) :
    wait p x b c s ≤ wait q y b c s := by
  have h := mul_le_mul_of_nonneg_left (hr (-s)) b.coe_nonneg
  have e := wait_sub_now p x b c s
  rw [he] at e
  linarith only [h, e, wait_sub_now q y b c s]

/-- Conversely the entire family of delay prices detects the order at
equal means, provided the future receives strictly positive weight. -/
theorem wait_le_iff_order (hb : 0 < b) (he : p.expect x = q.expect y) :
    (∀ s, wait p x b c s ≤ wait q y b c s) ↔ q.IncreasingConcaveLE y p x := by
  refine ⟨?_, fun hr ↦ wait_le_of_spread p x b c q y he hr⟩
  intro h t
  have e := wait_sub_now p x b c (-t)
  have f := wait_sub_now q y b c (-t)
  rw [he, neg_neg] at e
  rw [neg_neg] at f
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < b from hb)
  linarith only [e, f, h (-t)]

/-- A spread can only raise the minimum subsidy for immediate adoption. -/
theorem grant_le_of_spread (hb : b < 1) (he : p.expect x = q.expect y)
    (hr : q.IncreasingConcaveLE y p x) :
    grant hb (p.expect x) (wait_lipschitz p x b c) ≤
      grant hb (q.expect y) (wait_lipschitz q y b c) := by
  rw [grant_le_iff, he]
  have h := (isLeast_grant hb (q.expect y) (wait_lipschitz q y b c)).1
  exact ⟨h.1, (max_le_max le_rfl (wait_le_of_spread p x b c q y he hr _)).trans h.2⟩

/-- More precise reports refine the coarse conditional means. The coarse
law is p, and K i gives the distribution of fine reports inside cell i.
Zero-mass cells impose no condition on their conditional means. -/
theorem refinement_order (K : I → FinDist J) (hx : ∀ i ∈ p.support, x i = (K i).expect y) :
    (p.finMixture K).IncreasingConcaveLE y p x := by
  intro t
  rw [FinDist.expect_finMixture]
  apply p.expect_mono_of_support
  intro i hi
  rw [hx i hi]
  apply max_le
  · have h := (K i).expect_mono (fun j ↦ t - y j) (fun j ↦ max (t - y j) 0)
      (fun _ ↦ le_max_left _ _)
    rwa [FinDist.expect_sub, FinDist.expect_const] at h
  · have h := (K i).expect_mono (fun _ ↦ (0 : ℝ)) (fun j ↦ max (t - y j) 0)
      (fun _ ↦ le_max_right _ _)
    rwa [FinDist.expect_const] at h

/-- The right to act on a finer report weakly increases the value of
waiting, at the same delay cost and discount. -/
theorem wait_le_of_refinement (K : I → FinDist J)
    (hx : ∀ i ∈ p.support, x i = (K i).expect y) (s : ℝ) :
    wait p x b c s ≤ wait (p.finMixture K) y b c s := by
  refine wait_le_of_spread p x b c _ y ?_ (refinement_order p x y K hx) s
  rw [FinDist.expect_finMixture]
  exact le_antisymm (p.expect_mono_of_support _ _ fun i hi ↦ (hx i hi).le)
    (p.expect_mono_of_support _ _ fun i hi ↦ (hx i hi).ge)

end MathEconLib.DynamicProgramming.InvestmentThreshold

end
