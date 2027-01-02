/-
Copyright (c) 2026 Arthur Freitas Ramos, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Yuanhongde Wang
-/
module

public import MathEconLib.Mechanism.Choice
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Groves mechanisms and Clarke pivot payments

For finitely many agents, a Groves transfer pays each agent the other agents' reported welfare
at the selected outcome minus an offset. Suppose that the offset depends only on opponents'
reports, values are private and the rule selects a feasible total-value maximizer at every
report. Then truthful reporting is weakly dominant against arbitrary opposing reports.

Clarke pivot sets the offset to attained opponents' welfare. On a common feasible set `F`,
take `C i = F`. A removal market in the same outcome type can supply its own fixed feasible
set `C i` on which the remaining agents keep their original valuations.
Maximizers may tie and the counterfactual selection may change with the omitted agent's report.
The offset is invariant because all maximizers yield the same value.

## References

* Theodore Groves (1973), *Incentives in Teams*. [DOI](https://doi.org/10.2307/1914085).
* Edward H. Clarke (1971), *Multipart Pricing of Public Goods*.
  [DOI](https://doi.org/10.1007/BF01726210).
* Arthur Freitas Ramos (2026), [Palomar VCG formalization, v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-01-000009&version=1).
  The finite Clarke truthfulness proof in [VCG/Truthful.lean](https://github.com/Arthur742Ramos/vcg-mechanism-lean/blob/aad0c41b99053cf4657d91f7446279557f87ae18/VCG/Truthful.lean)
  motivates the welfare comparison on a general feasible set.
* Arthur Freitas Ramos, David Barros Hulak and Ruy J. G. B. de Queiroz (2026),
  [*Finite VCG and Groves Payments in Lean*](https://hexagonmath.org/2609.00150).
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
variable (E : QuasilinearEnvironment I T O) (f : Profile T → O)

/-- Select `f r` and transfer the other agents' reported welfare net of the offset `h i r`. -/
noncomputable def groves (h : I → Profile T → ℝ) : DirectMechanism I T O where
  outcome := f
  transfer i r := E.welfareExcl i r (f r) - h i r

/-- The payment charged by a Groves mechanism is the offset less opponents' reported welfare. -/
theorem payment_groves (h : I → Profile T → ℝ) (i : I) (r : Profile T) :
    (groves E f h).payment i r = h i r - E.welfareExcl i r (f r) := neg_sub _ _

/-- A feasible welfare-maximizing Groves rule is dominant-strategy incentive compatible when
values are private and changing one's own report leaves one's offset unchanged. -/
theorem isDSIC_groves (h : I → Profile T → ℝ) (F : Set O) (hpriv : E.IsPrivateValues)
    (hmax : IsTotalValueMaximizingOn E (groves E f h) F)
    (hoff : ∀ i r (t : T i), h i (Function.update r i t) = h i r) :
    IsDSIC E (groves E f h) := by
  intro i θ r
  let s := Function.update r i (θ i)
  have hv : E.value i θ = E.value i s := hpriv i θ s (Function.update_self ..).symm
  have hw (o : O) : E.welfareExcl i r o = E.welfareExcl i s o :=
    (E.welfareExcl_update hpriv i r (θ i) o).symm
  have hsel := (isTotalValueMaximizingOn_iff E _ F).mp hmax
  have hle : E.totalValue s (f r) ≤ E.totalValue s (f s) :=
    (hsel s).2 _ (hsel r).1
  change E.value i θ (f r) + (E.welfareExcl i r (f r) - h i r) ≤
    E.value i θ (f s) + (E.welfareExcl i s (f s) - h i s)
  rw [hv, hw, hoff i r (θ i), ← add_sub_assoc, ← add_sub_assoc,
    E.value_add_welfareExcl, E.value_add_welfareExcl]
  exact sub_le_sub_right hle _

/-- Under private values, evaluate the reported outcome at the profile obtained by correcting
only agent `i`'s report. Subtracting the offset at the original reports gives the agent's
utility, even when the offset depends on the agent's own report. -/
theorem utility_groves_eq_totalValue_sub (h : I → Profile T → ℝ) (hpriv : E.IsPrivateValues)
    (i : I) (θ r : Profile T) :
    E.utility (groves E f h) i θ r =
      E.totalValue (Function.update r i (θ i)) (f r) - h i r := by
  change E.value i θ (f r) + (E.welfareExcl i r (f r) - h i r) = _
  rw [← add_sub_assoc, ← E.value_add_welfareExcl i, E.welfareExcl_update hpriv,
    hpriv i θ (Function.update r i (θ i)) (Function.update_self ..).symm]

/-- With private values and own-report-invariant offsets, a Groves rule is DSIC exactly when
at every profile it maximizes total value over the outcomes each agent can induce alone.
Unlike `isDSIC_groves`, this requires no common feasible set: outcomes reachable only by
joint report changes need not enter any unilateral comparison at that profile. -/
theorem isDSIC_groves_iff_isMaxOn_range_update (h : I → Profile T → ℝ)
    (hpriv : E.IsPrivateValues)
    (hoff : ∀ i r (t : T i), h i (Function.update r i t) = h i r) :
    IsDSIC E (groves E f h) ↔ ∀ i (r : Profile T),
      IsMaxOn (E.totalValue r) (Set.range fun t : T i ↦ f (Function.update r i t)) (f r) := by
  simp only [IsDSIC, utility_groves_eq_totalValue_sub E f h hpriv, Function.update_idem,
    hoff, sub_le_sub_iff_right]
  constructor
  · intro hds i r
    refine isMaxOn_iff.mpr ?_
    rintro _ ⟨t, rfl⟩
    simpa only [Function.update_idem, Function.update_eq_self] using
      hds i r (Function.update r i t)
  · intro hmax i θ r
    apply isMaxOn_iff.mp (hmax i (Function.update r i (θ i)))
    exact ⟨r i, by simp⟩

/-- Use opponents' welfare at a supplied counterfactual outcome as the Groves offset. -/
noncomputable def clarkePivot (c : I → Profile T → O) : DirectMechanism I T O :=
  groves E f (fun i r ↦ E.welfareExcl i r (c i r))

/-- The payment uses opponents' welfare at the supplied counterfactual `c i r`. It measures
the externality on the other agents when `c i r` maximizes their welfare in the removal market. -/
theorem payment_clarkePivot (c : I → Profile T → O) (i : I) (r : Profile T) :
    (clarkePivot E f c).payment i r = E.welfareExcl i r (c i r) - E.welfareExcl i r (f r) :=
  payment_groves E f _ i r

/-- Clarke pivot specializes Groves when each counterfactual attains opponents' maximum on a
fixed domain. Actual and counterfactual allocations may use different tie rules. -/
theorem isDSIC_clarkePivot (c : I → Profile T → O) (F : Set O) (C : I → Set O)
    (hpriv : E.IsPrivateValues) (hmax : IsTotalValueMaximizingOn E (clarkePivot E f c) F)
    (hc : ∀ i r, c i r ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (E.welfareExcl i r)) (C i)) : IsDSIC E (clarkePivot E f c) := by
  apply isDSIC_groves E f _ F hpriv hmax
  intro i r t
  let s := Function.update r i t
  have hw : E.welfareExcl i s = E.welfareExcl i r :=
    funext (E.welfareExcl_update hpriv i r t)
  have hs := hc i s
  rw [hw] at hs
  have htie := Choice.indifferent_of_mem_maximizers _ hs (hc i r)
  change E.welfareExcl i s (c i s) = E.welfareExcl i r (c i r)
  rw [hw]
  exact le_antisymm htie.1 htie.2

/-- The payment is nonnegative if some removal-market outcome gives opponents at least their
reported welfare at the actual allocation. Removal may exclude the actual allocation. -/
theorem payment_clarkePivot_nonneg (c : I → Profile T → O) (C : Set O) (i : I) (r : Profile T)
    (hc : c i r ∈ Choice.maximizers (Preferences.Preference.ofUtility (E.welfareExcl i r)) C)
    (hcover : ∃ o ∈ C, E.welfareExcl i r (f r) ≤ E.welfareExcl i r o) :
    0 ≤ (clarkePivot E f c).payment i r := by
  obtain ⟨o, ho, hle⟩ := hcover
  rw [payment_clarkePivot]
  exact sub_nonneg.mpr (hle.trans (hc.2 ho))

/-- Summing nonnegative payments gives no deficit when each removal market can attain at least
the other agents' welfare at the actual allocation. -/
theorem isNoDeficit_clarkePivot (c : I → Profile T → O) (C : I → Set O)
    (hc : ∀ i r, c i r ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (E.welfareExcl i r)) (C i))
    (hcover : ∀ i r, ∃ o ∈ C i, E.welfareExcl i r (f r) ≤ E.welfareExcl i r o) :
    (clarkePivot E f c).IsNoDeficit := by
  intro r
  exact Finset.sum_nonpos fun i _ ↦
    neg_nonneg.mp (payment_clarkePivot_nonneg E f c (C i) i r (hc i r) (hcover i r))

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
