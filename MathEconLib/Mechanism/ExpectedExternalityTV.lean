/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.ExpectedExternality
public import MathEconLib.Probability.FinDist.Measure
public import MathEconLib.Probability.FinDist.TotalVariation

/-!
# Deviation gains for expected Groves transfers under correlation

Compare the unconditional opponent law used in the transfer with the selected
conditional law at the true type. The difference of expectations of the change
in others' welfare, less the expected efficiency loss, is exactly the deviation
gain. The finite total variation bound uses half the L¹ distance and a pairwise
span bound on that welfare change.

The conditional law is used at the same true type for both reports, including
when that type is null. The result concerns the supplied version of the beliefs.
-/

@[expose] public noncomputable section

open MeasureTheory MathEconLib.GameTheory.BayesianPrior MathEconLib.Probability

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
  (E : QuasilinearEnvironment I T O) (f : Profile T → O)

/-- Change in opponent welfare from reporting `r` instead of `s`, evaluated
at the true profile. -/
def externalityChange (i : I) (s r : T i) (θo : OpponentProfile T i) : ℝ :=
  E.welfareExcl i (insert i s θo) (f (insert i r θo)) -
    E.welfareExcl i (insert i s θo) (f (insert i s θo))

/-- Total welfare of the truthful outcome minus that of the deviating outcome,
evaluated at the true profile. -/
def welfareLoss (i : I) (s r : T i) (θo : OpponentProfile T i) : ℝ :=
  E.totalValue (insert i s θo) (f (insert i s θo)) -
    E.totalValue (insert i s θo) (f (insert i r θo))

/-- Feasible total-value maximization makes the deviation's welfare loss nonnegative. -/
theorem welfareLoss_nonneg (M : DirectMechanism I T O) {F : Set O}
    (hm : IsTotalValueMaximizingOn E M F) (i : I) (s r : T i) (θo : OpponentProfile T i) :
    0 ≤ welfareLoss E M.outcome i s r θo :=
  sub_nonneg.mpr (hm.totalValue_le _ (hm.outcome_mem (insert i r θo)))

variable [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)]
  (μ : Measure (Profile T)) [IsProbabilityMeasure μ]

/-- The finite distribution used to compute expected externalities. -/
def marginalOpponentDist (i : I) [Fintype (OpponentProfile T i)] : FinDist (OpponentProfile T i) :=
  FinDist.ofPMF (μ.map (drop i)).toPMF

/-- The selected finite conditional opponent distribution at the true type. -/
def conditionalOpponentDist (B : ConditionalBeliefs μ)
    (i : I) [Fintype (OpponentProfile T i)] (s : T i) : FinDist (OpponentProfile T i) :=
  FinDist.ofPMF (B.opponents i s).toPMF

private theorem expect_ofPMF_toPMF {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : Measure α) [IsProbabilityMeasure m] (u : α → ℝ) :
    (FinDist.ofPMF m.toPMF).expect u = ∫ a, u a ∂m := by
  rw [FinDist.expect_eq_integral, FinDist.toMeasure, FinDist.toPMF_ofPMF,
    Measure.toPMF_toMeasure]

private theorem externality_sub_eq (hpriv : E.IsPrivateValues)
    (i : I) [Fintype (OpponentProfile T i)] (s r : T i) :
    expectedExternality E μ f i r - expectedExternality E μ f i s =
      (marginalOpponentDist μ i).expect (externalityChange E f i s r) := by
  unfold marginalOpponentDist
  rw [expect_ofPMF_toPMF]
  unfold expectedExternality
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  congr 1
  funext θo
  rw [externalityChange, ← update_insert i s r θo, E.welfareExcl_update hpriv]

omit [∀ i, MeasurableSingletonClass (T i)] [IsProbabilityMeasure μ] in
private theorem utility_expectedGroves_insert (h : (i : I) → OpponentProfile T i → ℝ)
    (i : I) (s r : T i) (θo : OpponentProfile T i) :
    E.utility (expectedGroves E μ f h) i (insert i s θo) (insert i r θo) =
      E.value i (insert i s θo) (f (insert i r θo)) +
        (expectedExternality E μ f i r - h i θo) := by
  simp [QuasilinearEnvironment.utility_eq_value_add_transfer, expectedGroves, drop_insert]

variable (B : ConditionalBeliefs μ) (h : (i : I) → OpponentProfile T i → ℝ)

/-- The interim deviation gain is the difference between the marginal and
conditional expectations of the externality change, less conditional expected
welfare loss. Both utilities use the supplied beliefs at the true type. -/
theorem interimUtility_sub_expectedGroves_eq (hpriv : E.IsPrivateValues)
    (i : I) [Fintype (OpponentProfile T i)] (s r : T i) :
    interimUtility E (expectedGroves E μ f h) μ B i s r -
      interimUtility E (expectedGroves E μ f h) μ B i s s =
        (marginalOpponentDist μ i).expect (externalityChange E f i s r) -
          (conditionalOpponentDist μ B i s).expect (externalityChange E f i s r) -
          (conditionalOpponentDist μ B i s).expect (welfareLoss E f i s r) := by
  let p := conditionalOpponentDist μ B i s
  let q := marginalOpponentDist μ i
  let Δ := externalityChange E f i s r
  let W := welfareLoss E f i s r
  have hp (u : OpponentProfile T i → ℝ) : p.expect u = ∫ θo, u θo ∂(B.opponents i s) :=
    expect_ofPMF_toPMF _ _
  rw [interimUtility_eq_integral, interimUtility_eq_integral]
  simp only [update_insert]
  rw [← hp, ← hp, ← FinDist.expect_sub]
  have he (θo : OpponentProfile T i) :
      E.utility (expectedGroves E μ f h) i (insert i s θo) (insert i r θo) -
        E.utility (expectedGroves E μ f h) i (insert i s θo) (insert i s θo) =
          q.expect Δ - Δ θo - W θo := by
    rw [utility_expectedGroves_insert, utility_expectedGroves_insert]
    have hq : expectedExternality E μ f i r - expectedExternality E μ f i s = q.expect Δ :=
      externality_sub_eq E f μ hpriv i s r
    dsimp only [Δ, W, externalityChange, welfareLoss]
    rw [← E.value_add_welfareExcl i (insert i s θo) (f (insert i s θo)),
      ← E.value_add_welfareExcl i (insert i s θo) (f (insert i r θo))]
    dsimp only [Δ] at hq
    linarith only [hq]
  simp_rw [he, FinDist.expect_sub, FinDist.expect_const]
  rfl

/-- A one-sided total variation bound retaining the expected welfare loss. -/
theorem interimUtility_sub_expectedGroves_le_tv_sub_welfareLoss (hpriv : E.IsPrivateValues)
    (i : I) [Fintype (OpponentProfile T i)] (s r : T i) {d : ℝ}
    (hd : ∀ x y, externalityChange E f i s r x - externalityChange E f i s r y ≤ d) :
    interimUtility E (expectedGroves E μ f h) μ B i s r -
      interimUtility E (expectedGroves E μ f h) μ B i s s ≤
        (marginalOpponentDist μ i).tv (conditionalOpponentDist μ B i s) * d -
          (conditionalOpponentDist μ B i s).expect (welfareLoss E f i s r) := by
  rw [interimUtility_sub_expectedGroves_eq E f μ B h hpriv]
  exact sub_le_sub_right (FinDist.expect_sub_le_tv_mul_of_span_le _ _ _ hd) _

/-- Feasible efficiency lets us discard the nonnegative expected welfare loss
to obtain a total variation times span bound on the interim deviation gain. -/
theorem interimUtility_sub_expectedGroves_le_tv (hpriv : E.IsPrivateValues)
    {F : Set O} (hm : IsTotalValueMaximizingOn E (expectedGroves E μ f h) F)
    (i : I) [Fintype (OpponentProfile T i)] (s r : T i) {d : ℝ}
    (hd : ∀ x y, externalityChange E f i s r x - externalityChange E f i s r y ≤ d) :
    interimUtility E (expectedGroves E μ f h) μ B i s r -
      interimUtility E (expectedGroves E μ f h) μ B i s s ≤
        (marginalOpponentDist μ i).tv (conditionalOpponentDist μ B i s) * d :=
  (interimUtility_sub_expectedGroves_le_tv_sub_welfareLoss E f μ B h hpriv i s r hd).trans
    (sub_le_self _ (FinDist.expect_nonneg _ _ (welfareLoss_nonneg E _ hm i s r)))

end MathEconLib.Mechanism.DirectMechanism.Quasilinear
