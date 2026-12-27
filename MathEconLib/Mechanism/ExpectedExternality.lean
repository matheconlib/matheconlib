/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Mechanism.Choice
public import MathEconLib.Mechanism.Core.BayesianIC
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Expected-externality (AGV) mechanisms

Agent `i`'s expected externality from report `r` is the expected reported welfare of the other
agents at the selected outcome, when they report truthfully and their types are drawn from the
unconditional opponent law. An expected Groves mechanism pays each agent its own expected
externality minus an offset that depends only on opponents' reports. With finite type spaces
whose singletons are measurable, independent types, private values and a rule that maximizes
total value on a feasible set at every profile, the expected Groves mechanism is Bayesian
incentive compatible.

The AGV (d'Aspremont–Gérard-Varet–Arrow) mechanism takes the offset to be an equal share of the
other agents' expected externalities. The redistribution `balancedTransfer` makes transfers sum to
zero at every report profile whenever there is not exactly one agent; with one agent all expected
externalities and AGV transfers are zero. So AGV is efficient on the feasible set, Bayesian
incentive compatible and ex post budget balanced. Interim individual rationality is not claimed:
the examples give a finite bilateral trade where it fails for these transfers.

The transfer definitions and the budget-balance results apply to arbitrary measurable type
spaces. `expectedExternality` uses Lean's totalized Bochner integral, which is `0` for a
non-integrable integrand, so it is the expected welfare of the other agents only when that welfare
is integrable. On general measurable type spaces, an expected Groves mechanism is Bayesian
incentive compatible on declared type and report sets when beliefs equal the unconditional
opponent law at every declared type, values are private, the rule maximizes total value on a
supplied feasible set, the integrability guards `ExpectedGrovesIntegrableOn` hold and the offset is
integrable. For AGV under independent types, the offset's integrability follows from integrability
of the other agents' truthful welfare under the prior. A finite measure on finite type spaces with
measurable singletons satisfies every guard, and the finite theorems are specializations. The
outcome space is arbitrary because the selection rule is supplied.

## Main definitions

* `DirectMechanism.Quasilinear.expectedExternality`: expected welfare of the other agents.
* `DirectMechanism.Quasilinear.expectedGroves`: expected externality minus an opponent offset.
* `DirectMechanism.Quasilinear.balancedTransfer`: equal-share redistribution of own-report
  receipts.
* `DirectMechanism.Quasilinear.agv`: the expected-externality (AGV) mechanism.
* `DirectMechanism.Quasilinear.ExpectedGrovesIntegrableOn`: integrability guards for own value and
  others' welfare on declared type and report sets.

## Main statements

* `DirectMechanism.Quasilinear.isBICOn_expectedGroves`: expected Groves mechanisms are BIC on
  declared sets under beliefs equal to the opponent law on those sets, private values, a total-value
  maximizer on the feasible set, the integrability guards and an integrable offset.
* `DirectMechanism.Quasilinear.integrable_expectedExternality`: under independence, integrable
  truthful welfare of the others makes the expected-externality receipt integrable under the
  own-type marginal.
* `DirectMechanism.Quasilinear.isBICOn_agv`: AGV is BIC on declared sets under independent types,
  private values, a total-value maximizer on the feasible set, the guards and integrable truthful
  welfare of the others.
* `DirectMechanism.Quasilinear.isBIC_expectedGroves`: expected Groves mechanisms are BIC under
  independent types on finite type spaces with measurable singletons.
* `DirectMechanism.Quasilinear.sum_balancedTransfer`: equal-share redistribution sums to zero
  when there is not exactly one agent.
* `DirectMechanism.Quasilinear.agv_eq_expectedGroves`: AGV is an expected Groves mechanism.
* `DirectMechanism.Quasilinear.isBudgetBalanced_agv`: AGV is ex post budget balanced.
* `DirectMechanism.Quasilinear.agv_theorem`: AGV is efficient on the feasible set, BIC and budget
  balanced.

## References

* Claude d'Aspremont and Louis-André Gérard-Varet (1979), *Incentives and Incomplete
  Information*. [DOI](https://doi.org/10.1016/0047-2727(79)90043-4).
* Kenneth J. Arrow (1979), *The Property Rights Doctrine and Demand Revelation under Incomplete
  Information*. In M. J. Boskin (ed.), *Economics and Human Welfare*, Academic Press, 23–39.
* Arthur Freitas Ramos, David Barros Hulak and Ruy Jose Guerra Barretto de Queiroz (2026),
  Palomar entry PALOMAR-2026-10-02-000006, v1, and its Lean source
  [`agv-mechanism-lean` at `4e1f6b3`](https://github.com/Arthur742Ramos/agv-mechanism-lean/tree/4e1f6b369836e6ec0a5443ea57424b5ed71b97d6).
  The budget-balance algebra in `sum_balancedTransfer` and the decomposition of interim utility
  into expected welfare minus a report-independent rebate in `interimUtility_expectedGroves` are
  adapted from `AGV/Defs.lean` there (`agv_budget_balanced` and `interimUtil_agv_eq`). That
  source is distributed under the following notice, which is retained for the adapted code:

  ```text
  BSD 3-Clause License

  Copyright (c) 2026, Arthur Freitas Ramos
  All rights reserved.

  Redistribution and use in source and binary forms, with or without
  modification, are permitted provided that the following conditions are met:

  1. Redistributions of source code must retain the above copyright notice, this
     list of conditions and the following disclaimer.

  2. Redistributions in binary form must reproduce the above copyright notice,
     this list of conditions and the following disclaimer in the documentation
     and/or other materials provided with the distribution.

  3. Neither the name of the copyright holder nor the names of its
     contributors may be used to endorse or promote products derived from
     this software without specific prior written permission.

  THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
  AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
  IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
  DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
  FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
  DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
  SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
  CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
  OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
  OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
  ```

## Tags

AGV mechanism, expected externality, Bayesian incentive compatibility, budget balance
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib.GameTheory.BayesianPrior

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]

section Transfers

/-- Each agent receives its own-report receipt and pays an equal share of the other agents'
receipts. The share is `1 / (n - 1)` for `n` agents; with one agent it is `1 / 0 = 0`. -/
def balancedTransfer (g : (i : I) → T i → ℝ) (i : I) (r : Profile T) : ℝ :=
  g i (r i) - (1 / ((Fintype.card I : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, g j (r j)

/-- Equal-share redistribution sums to zero at every report profile unless there is exactly one
agent, whose receipt is rebated to nobody. -/
theorem sum_balancedTransfer (g : (i : I) → T i → ℝ) (hI : Fintype.card I ≠ 1)
    (r : Profile T) : ∑ i, balancedTransfer g i r = 0 := by
  let x : I → ℝ := fun i ↦ g i (r i)
  have htotal : (∑ i, ∑ j ∈ Finset.univ.erase i, x j) =
      ((Fintype.card I : ℝ) - 1) * ∑ j, x j := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_mul, one_mul]
  have hne : (Fintype.card I : ℝ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hI
  change ∑ i, (x i - (1 / ((Fintype.card I : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase i, x j) = 0
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htotal, ← mul_assoc,
    div_mul_cancel₀ 1 hne, one_mul, sub_self]

/-- A mechanism using equal-share redistribution is budget balanced unless there is exactly one
agent. -/
theorem isBudgetBalanced_balancedTransfer (f : Profile T → O) (g : (i : I) → T i → ℝ)
    (hI : Fintype.card I ≠ 1) :
    Mechanism.IsBudgetBalanced (⟨f, balancedTransfer g⟩ : DirectMechanism I T O) :=
  sum_balancedTransfer g hI

end Transfers

variable [∀ i, MeasurableSpace (T i)]
variable (E : QuasilinearEnvironment I T O) (μ : Measure (Profile T)) (f : Profile T → O)

/-- Expected welfare of the other agents when `i` reports `r` and they report truthfully, under
the unconditional opponent law. The integral is totalized: it is `0` when the welfare is not
integrable, and is the expected welfare only under integrability. -/
def expectedExternality (i : I) (r : T i) : ℝ :=
  ∫ θo, E.welfareExcl i (insert i r θo) (f (insert i r θo)) ∂(μ.map (drop i))

/-- Expected Groves: select `f r` and pay the expected externality of one's own report, minus an
offset that depends only on the opponents' reports. -/
def expectedGroves (h : (i : I) → OpponentProfile T i → ℝ) : DirectMechanism I T O where
  outcome := f
  transfer i r := expectedExternality E μ f i (r i) - h i (drop i r)

/-- The expected-externality (AGV) mechanism: each agent receives its expected externality and
pays an equal share of the others'. -/
def agv : DirectMechanism I T O where
  outcome := f
  transfer := balancedTransfer (expectedExternality E μ f)

/-- The AGV rebate as an offset on the opponents' reports. -/
def agvRebate (i : I) (θo : OpponentProfile T i) : ℝ :=
  (1 / ((Fintype.card I : ℝ) - 1)) * ∑ j : {j // j ≠ i}, expectedExternality E μ f j (θo j)

/-- AGV is the expected Groves mechanism whose offset is the equal-share rebate. -/
theorem agv_eq_expectedGroves : agv E μ f = expectedGroves E μ f (agvRebate E μ f) := by
  refine Mechanism.ext rfl ?_
  funext i r
  change balancedTransfer _ i r = _ - _
  rw [balancedTransfer, agvRebate,
    Finset.sum_subtype (Finset.univ.erase i) (p := (· ≠ i)) (by simp)]
  rfl

/-- With one agent there are no other agents' values, so every expected externality is zero. -/
theorem expectedExternality_eq_zero_of_card_eq_one (hI : Fintype.card I = 1) (i : I) (r : T i) :
    expectedExternality E μ f i r = 0 := by
  have herase : Finset.univ.erase i = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      hI]
  simp [expectedExternality, herase]

/-- With one agent every AGV transfer is zero. -/
theorem transfer_agv_eq_zero_of_card_eq_one (hI : Fintype.card I = 1) (i : I) (r : Profile T) :
    (agv E μ f).transfer i r = 0 := by
  have herase : Finset.univ.erase i = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      hI]
  change balancedTransfer _ i r = 0
  simp [balancedTransfer, herase, expectedExternality_eq_zero_of_card_eq_one E μ f hI]

/-- AGV transfers sum to zero at every report profile, for any number of agents. -/
theorem isBudgetBalanced_agv : Mechanism.IsBudgetBalanced (agv E μ f) := by
  by_cases hI : Fintype.card I = 1
  · intro r
    simp [transfer_agv_eq_zero_of_card_eq_one E μ f hI]
  · exact sum_balancedTransfer _ hI

section Guarded

/-- Integrability guards for expected Groves mechanisms on declared type and report sets `D`,
under the unconditional opponent law. They concern the environment and the rule only: agent `i`'s
own value at true type `s` after report `r`, and the other agents' welfare after report `r`. -/
structure ExpectedGrovesIntegrableOn (D : ∀ i, Set (T i)) : Prop where
  /-- Own value at the true type, after any permitted report. -/
  value : ∀ i, ∀ s ∈ D i, ∀ r ∈ D i,
    Integrable (fun θo ↦ E.value i (insert i s θo) (f (insert i r θo))) (μ.map (drop i))
  /-- Other agents' welfare after any permitted report. -/
  welfareExcl : ∀ i, ∀ r ∈ D i,
    Integrable (fun θo ↦ E.welfareExcl i (insert i r θo) (f (insert i r θo))) (μ.map (drop i))

/-- A finite measure on finite type spaces with measurable singletons satisfies every guard. -/
theorem ExpectedGrovesIntegrableOn.of_finite [∀ i, Finite (T i)]
    [∀ i, MeasurableSingletonClass (T i)] [IsFiniteMeasure μ] (D : ∀ i, Set (T i)) :
    ExpectedGrovesIntegrableOn E μ f D :=
  ⟨fun _ _ _ _ _ ↦ Integrable.of_finite, fun _ _ _ ↦ Integrable.of_finite⟩

omit [∀ i, MeasurableSpace (T i)] in
/-- Under private values the welfare of the others after report `r` does not depend on the true
own type, so it equals the welfare slice at the true type. -/
private lemma welfareExcl_insert_eq (hpriv : E.IsPrivateValues) (i : I) (s r : T i)
    (θo : OpponentProfile T i) (o : O) :
    E.welfareExcl i (insert i r θo) o = E.welfareExcl i (insert i s θo) o := by
  rw [← update_insert i s r θo, E.welfareExcl_update hpriv]

/-- The expected Groves payoff from report `r` at true type `s`: own value at the true profile
plus the expected externality of `r`, minus the offset on the opponents' reports. -/
private lemma utility_update_expectedGroves (h : (i : I) → OpponentProfile T i → ℝ) (i : I)
    (s r : T i) (θo : OpponentProfile T i) :
    E.utility (expectedGroves E μ f h) i (insert i s θo) (Function.update (insert i s θo) i r) =
      E.value i (insert i s θo) (f (insert i r θo)) + (expectedExternality E μ f i r - h i θo) := by
  rw [update_insert, QuasilinearEnvironment.utility_eq_value_add_transfer]
  change E.value i (insert i s θo) (f (insert i r θo)) +
      (expectedExternality E μ f i (insert i r θo i) - h i (drop i (insert i r θo))) = _
  rw [insert_self, drop_insert]

/-- Guarded interim-utility identity: at a true type whose beliefs are the unconditional opponent
law, interim utility in an expected Groves mechanism is expected total value at the true type of
the outcome after report `r`, minus the expected offset. -/
theorem interimUtility_expectedGroves_of_integrable [IsProbabilityMeasure μ]
    (B : ConditionalBeliefs μ) (hpriv : E.IsPrivateValues)
    (h : (i : I) → OpponentProfile T i → ℝ) (i : I) (s r : T i)
    (hB : B.opponents i s = μ.map (drop i))
    (hv : Integrable (fun θo ↦ E.value i (insert i s θo) (f (insert i r θo))) (μ.map (drop i)))
    (hw : Integrable (fun θo ↦ E.welfareExcl i (insert i r θo) (f (insert i r θo)))
      (μ.map (drop i)))
    (hh : Integrable (h i) (μ.map (drop i))) :
    interimUtility E (expectedGroves E μ f h) μ B i s r =
      (∫ θo, E.totalValue (insert i s θo) (f (insert i r θo)) ∂(μ.map (drop i))) -
        ∫ θo, h i θo ∂(μ.map (drop i)) := by
  rw [interimUtility_eq_integral, hB]
  simp only [utility_update_expectedGroves]
  have hw' : Integrable (fun θo ↦ E.welfareExcl i (insert i s θo) (f (insert i r θo)))
      (μ.map (drop i)) := by
    simpa only [welfareExcl_insert_eq E hpriv i s r] using hw
  have hc : Integrable (fun θo ↦ expectedExternality E μ f i r - h i θo) (μ.map (drop i)) :=
    (integrable_const _).sub hh
  rw [integral_add hv hc, integral_sub (integrable_const _) hh,
    integral_const, probReal_univ, one_smul, expectedExternality]
  simp only [welfareExcl_insert_eq E hpriv i s r]
  rw [← add_sub_assoc, ← integral_add hv hw']
  simp only [E.value_add_welfareExcl]

/-- **Expected Groves on declared sets.** With beliefs equal to the unconditional opponent law at
every declared type, private values, the integrability guards on `D`, an integrable offset and a
rule that maximizes total value on `F`, an expected Groves mechanism is BIC on `D`. -/
theorem isBICOn_expectedGroves [IsProbabilityMeasure μ] (B : ConditionalBeliefs μ)
    (hpriv : E.IsPrivateValues) (h : (i : I) → OpponentProfile T i → ℝ) (D : ∀ i, Set (T i))
    (hB : ∀ i, OpponentBeliefsInvariantOn B i (D i))
    (hint : ExpectedGrovesIntegrableOn E μ f D) (hh : ∀ i, Integrable (h i) (μ.map (drop i)))
    (F : Set O) (hmax : IsTotalValueMaximizingOn E (expectedGroves E μ f h) F) :
    IsBICOn E (expectedGroves E μ f h) μ B D := by
  have htot : ∀ i, ∀ s ∈ D i, ∀ r ∈ D i, Integrable
      (fun θo ↦ E.totalValue (insert i s θo) (f (insert i r θo))) (μ.map (drop i)) := by
    intro i s hs r hr
    refine ((hint.value i s hs r hr).add (hint.welfareExcl i r hr)).congr
      (Filter.Eventually.of_forall fun θo ↦ ?_)
    simp only [Pi.add_apply, welfareExcl_insert_eq E hpriv i s r, E.value_add_welfareExcl]
  refine ⟨fun i s hs r hr ↦ ?_, fun i s hs r hr ↦ ?_⟩
  · rw [hB i s hs]
    simp only [utility_update_expectedGroves]
    exact (hint.value i s hs r hr).add ((integrable_const _).sub (hh i))
  · rw [interimUtility_expectedGroves_of_integrable E μ f B hpriv h i s r (hB i s hs)
        (hint.value i s hs r hr) (hint.welfareExcl i r hr) (hh i),
      interimUtility_expectedGroves_of_integrable E μ f B hpriv h i s s (hB i s hs)
        (hint.value i s hs s hs) (hint.welfareExcl i s hs) (hh i)]
    refine sub_le_sub_right (integral_mono (htot i s hs r hr) (htot i s hs s hs)
      fun θo ↦ ?_) _
    exact hmax.totalValue_le (insert i s θo) (hmax.outcome_mem (insert i r θo))

/-- **Receipt integrability from joint welfare.** Under independence, if the other agents'
welfare at the truthful profile is integrable under the prior, agent `j`'s expected-externality
receipt is integrable, hence a.e. strongly measurable, under `j`'s own-type marginal. The
underlying welfare slice is then integrable only for almost every report; the welfare guard in
`ExpectedGrovesIntegrableOn` is what makes the receipt at each declared report its expected
welfare. -/
theorem integrable_expectedExternality [IsProbabilityMeasure μ]
    (hind : IsIndependentOfOpponents μ) (j : I)
    (hW : Integrable (fun θ ↦ E.welfareExcl j θ (f θ)) μ) :
    Integrable (expectedExternality E μ f j) (μ.map (fun θ ↦ θ j)) := by
  set e : Profile T → T j × OpponentProfile T j := fun θ ↦ (θ j, drop j θ)
  set ins : T j × OpponentProfile T j → Profile T := fun p ↦ insert j p.1 p.2
  have he : Measurable e := (measurable_pi_apply j).prodMk (measurable_drop j)
  have hins : Measurable ins := measurable_insert j
  have hμ : (μ.map e).map ins = μ := by
    rw [Measure.map_map hins he]
    have : ins ∘ e = id := funext fun θ ↦ insert_drop j θ
    rw [this, Measure.map_id]
  have hprod : μ.map e = (μ.map (fun θ ↦ θ j)).prod (μ.map (drop j)) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
      (measurable_drop j).aemeasurable).mp (hind j)
  rw [← hμ] at hW
  have hF := hW.comp_measurable hins
  rw [hprod] at hF
  exact Integrable.integral_prod_left hF

/-- Integrable receipts make the AGV rebate integrable under each opponent law. -/
theorem integrable_agvRebate
    (hrec : ∀ j, Integrable (expectedExternality E μ f j) (μ.map (fun θ ↦ θ j))) (i : I) :
    Integrable (agvRebate E μ f i) (μ.map (drop i)) := by
  have hsum : Integrable (fun θo : OpponentProfile T i ↦
      ∑ j ∈ (Finset.univ : Finset {j // j ≠ i}), expectedExternality E μ f j (θo j))
      (μ.map (drop i)) := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hmap : (μ.map (drop i)).map (fun θo : OpponentProfile T i ↦ θo j) =
        μ.map (fun θ ↦ θ j.1) :=
      Measure.map_map (measurable_pi_apply j) (measurable_drop i)
    have := hrec j.1
    rw [← hmap] at this
    exact this.comp_measurable (measurable_pi_apply j)
  exact hsum.const_mul (1 / ((Fintype.card I : ℝ) - 1))

/-- **AGV on declared sets.** Under independent types, private values, the integrability guards
on `D` and integrable truthful welfare of the others, a rule that maximizes total value on `F`,
paired with AGV transfers, is BIC on `D`. -/
theorem isBICOn_agv [IsProbabilityMeasure μ] (hind : IsIndependentOfOpponents μ)
    (hpriv : E.IsPrivateValues) (D : ∀ i, Set (T i)) (hint : ExpectedGrovesIntegrableOn E μ f D)
    (hW : ∀ j, Integrable (fun θ ↦ E.welfareExcl j θ (f θ)) μ)
    (F : Set O) (hmax : IsTotalValueMaximizingOn E (agv E μ f) F) :
    IsBICOn E (agv E μ f) μ (independentBeliefs hind) D := by
  rw [agv_eq_expectedGroves] at hmax ⊢
  exact isBICOn_expectedGroves E μ f (independentBeliefs hind) hpriv _ D
    (fun i ↦ opponentBeliefsInvariantOn_independentBeliefs hind i _) hint
    (integrable_agvRebate E μ f fun j ↦ integrable_expectedExternality E μ f hind j (hW j)) F hmax

end Guarded

section BIC

variable [∀ i, Finite (T i)] [∀ i, MeasurableSingletonClass (T i)]

/-- Interim utility in an expected Groves mechanism is the expected total value at the true own
type of the outcome selected after report `r`, minus the expected offset. -/
theorem interimUtility_expectedGroves [IsProbabilityMeasure μ] (hind : IsIndependentOfOpponents μ)
    (hpriv : E.IsPrivateValues) (h : (i : I) → OpponentProfile T i → ℝ) (i : I) (s r : T i) :
    interimUtility E (expectedGroves E μ f h) μ (independentBeliefs hind) i s r =
      (∫ θo, E.totalValue (insert i s θo) (f (insert i r θo)) ∂(μ.map (drop i))) -
        ∫ θo, h i θo ∂(μ.map (drop i)) :=
  interimUtility_expectedGroves_of_integrable E μ f _ hpriv h i s r rfl Integrable.of_finite
    Integrable.of_finite Integrable.of_finite

/-- An expected Groves mechanism is Bayesian incentive compatible on finite type spaces with
measurable singletons, independent types and private values, when its rule maximizes total value
on a feasible set at every profile. -/
theorem isBIC_expectedGroves [IsProbabilityMeasure μ] (hind : IsIndependentOfOpponents μ)
    (hpriv : E.IsPrivateValues) (h : (i : I) → OpponentProfile T i → ℝ) (F : Set O)
    (hmax : IsTotalValueMaximizingOn E (expectedGroves E μ f h) F) :
    IsBIC E (expectedGroves E μ f h) μ (independentBeliefs hind) :=
  isBICOn_expectedGroves E μ f _ hpriv h _
    (fun i ↦ opponentBeliefsInvariantOn_independentBeliefs hind i _)
    (ExpectedGrovesIntegrableOn.of_finite E μ f _) (fun _ ↦ Integrable.of_finite) F hmax

/-- AGV is Bayesian incentive compatible on finite type spaces with measurable singletons,
independent types and private values. -/
theorem isBIC_agv [IsProbabilityMeasure μ] (hind : IsIndependentOfOpponents μ)
    (hpriv : E.IsPrivateValues) (F : Set O) (hmax : IsTotalValueMaximizingOn E (agv E μ f) F) :
    IsBIC E (agv E μ f) μ (independentBeliefs hind) := by
  rw [agv_eq_expectedGroves] at hmax ⊢
  exact isBIC_expectedGroves E μ f hind hpriv _ F hmax

/-- **AGV theorem.** On finite type spaces with measurable singletons, independent types and
private values, a rule that maximizes total value on the feasible set `F` at every profile,
paired with AGV transfers, is efficient on `F`, Bayesian incentive compatible and ex post budget
balanced. -/
theorem agv_theorem [IsProbabilityMeasure μ] (hind : IsIndependentOfOpponents μ)
    (hpriv : E.IsPrivateValues) (F : Set O) (hmax : IsTotalValueMaximizingOn E (agv E μ f) F) :
    IsTotalValueMaximizingOn E (agv E μ f) F ∧
      IsBIC E (agv E μ f) μ (independentBeliefs hind) ∧
      Mechanism.IsBudgetBalanced (agv E μ f) :=
  ⟨hmax, isBIC_agv E μ f hind hpriv F hmax, isBudgetBalanced_agv E μ f⟩

end BIC

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
