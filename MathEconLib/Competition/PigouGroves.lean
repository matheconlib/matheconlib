/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Pigou
public import MathEconLib.Mechanism.Groves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pigouvian welfare and Groves external-cost payments

A firm's private report specifies its benefit from its own emissions. Total emission damage
is fixed independently of reports; known shares of that damage add to one. The native
Pigou welfare objective then equals native quasilinear total value, with private values
conditional on the physical outcome.

A Groves external-cost payment decomposes into the displacement of opponents' private
benefits and the remaining share of environmental damage. Holding the others' actions
fixed removes the displacement term. An opponents-only baseline can be used in place of an
optimal removal market; the resulting payment differs from the Clarke pivot by an
opponents-only offset. Changing the offset leaves truthfulness intact, but rebates consume
revenue and need not preserve truthfulness if they depend on own reports.

The theorems concern price-taking supporting-charge responses at every report and an
explicit feasible outcome set; they do not assume that marginal taxes alone are truthful,
or that arbitrary report-dependent rebates are incentive compatible.

References: A. C. Pigou, *The Economics of Welfare*, Part II, ch. IX (1920/1932);
T. Groves, *Incentives in Teams* (1973); E. Clarke, *Multipart Pricing of Public Goods*
(1971); W. Vickrey, *Counterspeculation, Auctions, and Competitive Sealed Tenders* (1961).
The native Pigou and Groves modules are the mathematical foundations.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.PigouGroves

open Finset Set MathEconLib.Mechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} [Fintype I] [DecidableEq I]
variable (b : (i : I) → T i → ℝ → ℝ) (D : ℝ → ℝ) (share : I → ℝ)

/-- Each report determines a native Pigou problem, with the same physical damage function. -/
def reportedProblem (r : Profile T) : Pigou.Problem I where
  benefit i := b i (r i)
  damage := D

/-- Fixed physical damage shares in a native private-value environment. Transfers are separate.
A zero share means that the firm's emissions damage is wholly external to that firm. -/
def environment : QuasilinearEnvironment I T (I → ℝ) :=
  QuasilinearEnvironment.ofPrivate
    (fun i t e ↦ b i t (e i) - share i * D (∑ j, e j))

omit [DecidableEq I] in
/-- Summing private values recovers exactly the native Pigou welfare if all damage is allocated. -/
theorem totalValue_eq_welfare (hshare : ∑ i, share i = 1) (r : Profile T) (e : I → ℝ) :
    (environment b D share).totalValue r e = (reportedProblem b D r).welfare e := by
  change (∑ i, (b i (r i) (e i) - share i * D (∑ j, e j))) =
    (∑ i, b i (r i) (e i)) - D (∑ j, e j)
  rw [sum_sub_distrib, ← sum_mul, hshare, one_mul]

/-- Opponents' welfare is their private benefit less the part of total environmental damage
not already internalized by the specified firm. -/
theorem welfareExcl_eq (hshare : ∑ i, share i = 1) (i : I) (r : Profile T) (e : I → ℝ) :
    (environment b D share).welfareExcl i r e =
      (∑ j ∈ univ.erase i, b j (r j) (e j)) - (1 - share i) * D (∑ j, e j) := by
  have hs : ∑ j ∈ univ.erase i, share j = 1 - share i := by
    have h := sum_erase_add univ share (mem_univ i)
    rw [hshare] at h
    linarith
  change (∑ j ∈ univ.erase i, (b j (r j) (e j) - share j * D (∑ j, e j))) = _
  rw [sum_sub_distrib, ← sum_mul, hs]

variable (f : Profile T → (I → ℝ)) (c : I → Profile T → (I → ℝ))

/-- The Clarke payment, for a supplied counterfactual, accounts exactly for opponents' displaced
benefits plus the incremental environmental damage falling on those opponents. The supplied
counterfactual must be an opponents' welfare maximizer to be the Clarke pivot. -/
theorem payment_eq_external_cost (hshare : ∑ i, share i = 1) (i : I) (r : Profile T) :
    (clarkePivot (environment b D share) f c).payment i r =
      (∑ j ∈ univ.erase i, (b j (r j) (c i r j) - b j (r j) (f r j))) +
        (1 - share i) * (D (∑ j, f r j) - D (∑ j, c i r j)) := by
  rw [payment_clarkePivot, welfareExcl_eq b D share hshare,
    welfareExcl_eq b D share hshare, sum_sub_distrib]
  ring

/-- If the counterfactual leaves every opponent's action fixed, the displacement term vanishes:
the charge is exactly the change in the external part of physical damage. -/
theorem payment_eq_damage_of_fixed_opponents (hshare : ∑ i, share i = 1) (i : I)
    (r : Profile T) (hfixed : ∀ j ≠ i, c i r j = f r j) :
    (clarkePivot (environment b D share) f c).payment i r =
      (1 - share i) * (D (∑ j, f r j) - D (∑ j, c i r j)) := by
  rw [payment_eq_external_cost b D share f c hshare]
  have hz : (∑ j ∈ univ.erase i, (b j (r j) (c i r j) - b j (r j) (f r j))) = 0 :=
    sum_eq_zero fun j hj ↦ by rw [hfixed j (ne_of_mem_erase hj), sub_self]
  rw [hz, zero_add]

omit [DecidableEq I] in
/-- Native supporting-charge responses at every report yield a total-value maximizing outcome
rule on any fixed feasible outcome set that contains the selected responses. -/
theorem isTotalValueMaximizingOn_of_taxResponse (hshare : ∑ i, share i = 1)
    (M : DirectMechanism I T (I → ℝ)) (F : Set (I → ℝ))
    (hF : F ⊆ Pigou.feasibleProfiles I) (hmem : ∀ r, M.outcome r ∈ F)
    (τ : Profile T → ℝ)
    (hTax : ∀ r, (reportedProblem b D r).IsTaxResponse (τ r) (M.outcome r))
    (hSupport : ∀ r, (reportedProblem b D r).SupportsDamageAt (τ r) (∑ i, M.outcome r i)) :
    DirectMechanism.IsTotalValueMaximizingOn (environment b D share) M F := by
  rw [DirectMechanism.isTotalValueMaximizingOn_iff]
  intro r
  have hw := Pigou.Problem.mem_welfareMaximizers_of_isTaxResponse (hTax r) (hSupport r)
  have hmax := (Pigou.Problem.mem_welfareMaximizers_iff.mp hw).2
  refine ⟨hmem r, fun o ho ↦ ?_⟩
  rw [totalValue_eq_welfare b D share hshare, totalValue_eq_welfare b D share hshare]
  exact hmax (hF ho)

/-- A Clarke pivot implements native Pigou responses truthfully when counterfactuals
maximize opponents' welfare on fixed removal markets. No finite-outcome or differentiability
assumption is needed once the maxima and supporting responses are supplied. -/
theorem isDSIC_pivot_of_taxResponse (hshare : ∑ i, share i = 1)
    (F : Set (I → ℝ)) (C : I → Set (I → ℝ))
    (hF : F ⊆ Pigou.feasibleProfiles I) (hmem : ∀ r, f r ∈ F)
    (τ : Profile T → ℝ)
    (hTax : ∀ r, (reportedProblem b D r).IsTaxResponse (τ r) (f r))
    (hSupport : ∀ r, (reportedProblem b D r).SupportsDamageAt (τ r) (∑ i, f r i))
    (hc : ∀ i r, c i r ∈ MathEconLib.Choice.maximizers
      (Preferences.Preference.ofUtility ((environment b D share).welfareExcl i r)) (C i)) :
    DirectMechanism.IsDSIC (environment b D share) (clarkePivot (environment b D share) f c) := by
  apply isDSIC_clarkePivot (environment b D share) f c F C
    (QuasilinearEnvironment.isPrivateValues_ofPrivate _)
  · exact isTotalValueMaximizingOn_of_taxResponse b D share hshare _ F hF hmem τ hTax hSupport
  · exact hc

variable (base : I → Profile T → (I → ℝ))

/-- Comparing two external-cost normalizations, the selected allocation cancels. -/
theorem payment_gap (i : I) (r : Profile T) :
    (clarkePivot (environment b D share) f c).payment i r -
      (clarkePivot (environment b D share) f base).payment i r =
    (environment b D share).welfareExcl i r (c i r) -
      (environment b D share).welfareExcl i r (base i r) := by
  rw [payment_clarkePivot, payment_clarkePivot]
  ring

/-- A true pivot differs from an opponents-only physical baseline by an opponents-only offset.
Counterfactual maximizers may tie and change with the omitted report; their welfare cannot. -/
theorem payment_gap_update (C : I → Set (I → ℝ))
    (hc : ∀ i r, c i r ∈ MathEconLib.Choice.maximizers
      (Preferences.Preference.ofUtility ((environment b D share).welfareExcl i r)) (C i))
    (hb : ∀ i r (t : T i), base i (Function.update r i t) = base i r)
    (i : I) (r : Profile T) (t : T i) :
    (clarkePivot (environment b D share) f c).payment i (Function.update r i t) -
      (clarkePivot (environment b D share) f base).payment i (Function.update r i t) =
    (clarkePivot (environment b D share) f c).payment i r -
      (clarkePivot (environment b D share) f base).payment i r := by
  have hpriv : (environment b D share).IsPrivateValues :=
    QuasilinearEnvironment.isPrivateValues_ofPrivate _
  let s := Function.update r i t
  have hw : (environment b D share).welfareExcl i s =
      (environment b D share).welfareExcl i r :=
    funext ((environment b D share).welfareExcl_update hpriv i r t)
  have hs := hc i s
  rw [hw] at hs
  have htie := MathEconLib.Choice.indifferent_of_mem_maximizers _ hs (hc i r)
  rw [payment_gap, payment_gap]
  change (environment b D share).welfareExcl i s (c i s) -
      (environment b D share).welfareExcl i s (base i s) = _
  rw [hw, hb i r t, le_antisymm htie.1 htie.2]

/-- Rebating a baseline Groves charge is a change of its offset, not its allocation. -/
theorem payment_rebate (R : I → Profile T → ℝ) (i : I) (r : Profile T) :
    (groves (environment b D share) f
      (fun j s ↦ (environment b D share).welfareExcl j s (base j s) - R j s)).payment i r =
      (clarkePivot (environment b D share) f base).payment i r - R i r := by
  rw [payment_groves, payment_clarkePivot]
  ring

/-- Baseline charges and rebates preserve truthfulness when the baseline and rebate are
opponents-only and the selected allocation maximizes total value. -/
theorem isDSIC_rebate (R : I → Profile T → ℝ) (F : Set (I → ℝ))
    (hmax : DirectMechanism.IsTotalValueMaximizingOn (environment b D share)
      (clarkePivot (environment b D share) f base) F)
    (hb : ∀ i r (t : T i), base i (Function.update r i t) = base i r)
    (hR : ∀ i r (t : T i), R i (Function.update r i t) = R i r) :
    DirectMechanism.IsDSIC (environment b D share)
      (groves (environment b D share) f
        (fun j s ↦ (environment b D share).welfareExcl j s (base j s) - R j s)) := by
  have hpriv : (environment b D share).IsPrivateValues :=
    QuasilinearEnvironment.isPrivateValues_ofPrivate _
  apply isDSIC_groves _ _ _ F hpriv
  · exact hmax
  · intro i r t
    rw [hb i r t, (environment b D share).welfareExcl_update hpriv, hR i r t]

/-- The aggregate receipts decrease by exactly total rebates, even if those rebates are
report dependent. No incentive claim is made without the preceding invariance hypotheses. -/
theorem revenue_rebate (R : I → Profile T → ℝ) (r : Profile T) :
    (groves (environment b D share) f
      (fun j s ↦ (environment b D share).welfareExcl j s (base j s) - R j s)).revenue r =
      (clarkePivot (environment b D share) f base).revenue r - ∑ i, R i r := by
  rw [revenue_eq_sum_payment, revenue_eq_sum_payment, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ payment_rebate b D share f base R i r

/-- The exact no-deficit constraint for a rebate schedule. -/
theorem rebate_noDeficit_iff (R : I → Profile T → ℝ) :
    (groves (environment b D share) f
      (fun j s ↦ (environment b D share).welfareExcl j s (base j s) - R j s)).IsNoDeficit ↔
    ∀ r, (∑ i, R i r) ≤ (clarkePivot (environment b D share) f base).revenue r := by
  rw [isNoDeficit_iff_revenue_nonneg]
  simp only [revenue_rebate b D share f base, sub_nonneg]

end MathEconLib.Competition.PigouGroves
