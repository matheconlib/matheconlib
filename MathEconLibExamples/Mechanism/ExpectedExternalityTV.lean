/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.ExpectedExternalityTV
public import MathEconLibExamples.Mechanism.ExpectedExternality
import Mathlib.Tactic.NormNum

/-!
# Sharpness of the expected-externality incentive bound

In the existing binary example the externality change has span one. Perfect
correlation attains the TV bound. With probabilities 7/16 on each diagonal
profile and 1/16 on each off-diagonal profile, the gain is 1/4 and the TV term
is 3/8. The expected welfare loss is 1/8.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory MathEconLib.Mechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.GameTheory.BayesianPrior MathEconLib.Probability
open scoped ENNReal NNReal

namespace MathEconLib.Examples.Mechanism.ExpectedExternalityTV

open MathEconLib.Examples.Mechanism.ExpectedExternality

private abbrev Opp (i : Bool) := OpponentProfile (fun _ : Bool ↦ Bool) i

private def opponentIndex (i : Bool) : {j : Bool // j ≠ i} :=
  ⟨!i, by cases i <;> decide⟩

private def oppEquiv (i : Bool) : Opp i ≃ Bool where
  toFun o := o (opponentIndex i)
  invFun := opponents i
  left_inv o := by
    funext j
    obtain ⟨j, hj⟩ := j
    have he : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    rfl
  right_inv _ := rfl

private theorem opponents_eq_iff (i a b : Bool) : opponents i a = opponents i b ↔ a = b :=
  (oppEquiv i).symm.injective.eq_iff

private theorem sum_opp {V : Type*} [AddCommMonoid V] (i : Bool) (F : Opp i → V) :
    ∑ o, F o = F (opponents i false) + F (opponents i true) := by
  rw [← (oppEquiv i).symm.sum_comp F, Fintype.sum_bool]
  exact add_comm _ _

private theorem mass_ofPMF {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m : Measure α) [IsProbabilityMeasure m] (x : α) :
    FinDist.ofPMF m.toPMF x = (m {x}).toReal := rfl

private abbrev Δ (o : Opp false) :=
  externalityChange correlatedEnvironment correlatedRule false false true o

private abbrev W (o : Opp false) :=
  welfareLoss correlatedEnvironment correlatedRule false false true o

private theorem delta_opp (t : Bool) : Δ (opponents false t) = if t then 1 else 0 := by
  cases t <;>
    norm_num [externalityChange, welfareExcl_bool, correlatedEnvironment, correlatedValue,
      correlatedRule]

private theorem loss_opp (t : Bool) : W (opponents false t) = if t then 1 else 0 := by
  cases t <;> norm_num [welfareLoss, correlatedEnvironment, correlatedValue, correlatedRule]

/-- The externality change in the binary example has span one. -/
theorem span_one : ∀ x y,
    externalityChange correlatedEnvironment correlatedRule false false true x -
    externalityChange correlatedEnvironment correlatedRule false false true y ≤ 1 := by
  intro x y
  obtain ⟨a, rfl⟩ := (oppEquiv false).symm.surjective x
  obtain ⟨b, rfl⟩ := (oppEquiv false).symm.surjective y
  change Δ (opponents false a) - Δ (opponents false b) ≤ 1
  cases a <;> cases b <;> norm_num [delta_opp]

private theorem map_drop_correlated (i : Bool) :
    correlatedPrior.map (drop i) =
      (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (opponents i false) +
        (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (opponents i true) := by
  simp only [correlatedPrior, Measure.map_add _ _ (measurable_drop i),
    Measure.map_smul _ (measurable_drop i).aemeasurable, Measure.map_dirac' (measurable_drop i)]
  simp only [ENNReal.coe_div', ENNReal.coe_one, ENNReal.coe_ofNat]
  rfl

private theorem q_correlated (t : Bool) :
    marginalOpponentDist correlatedPrior false (opponents false t) = 1 / 2 := by
  rw [marginalOpponentDist, mass_ofPMF, map_drop_correlated]
  cases t <;>
    norm_num [add_apply, smul_apply,
      opponents_eq_iff, ← ENNReal.coe_mul, ← ENNReal.coe_add]

private theorem p_correlated (t : Bool) :
    conditionalOpponentDist correlatedPrior correlatedBeliefs false false (opponents false t) =
      if t then 0 else 1 := by
  rw [conditionalOpponentDist, mass_ofPMF]
  simp only [correlatedBeliefs, Kernel.deterministic_apply]
  cases t <;> norm_num [Measure.dirac_apply', opponents_eq_iff]

/-- The native total variation is one half in the perfectly correlated example. -/
theorem correlated_tv_eq_half :
    (marginalOpponentDist correlatedPrior false).tv
      (conditionalOpponentDist correlatedPrior correlatedBeliefs false false) = 1 / 2 := by
  rw [FinDist.tv, sum_opp]
  norm_num [q_correlated, p_correlated]

/-- Under perfect correlation, the actual gain equals the native TV bound with span one. -/
theorem correlated_gain_eq_tv :
    interimUtility correlatedEnvironment
        (agv correlatedEnvironment correlatedPrior correlatedRule)
        correlatedPrior correlatedBeliefs false false true -
      interimUtility correlatedEnvironment
        (agv correlatedEnvironment correlatedPrior correlatedRule)
        correlatedPrior correlatedBeliefs false false false =
      (marginalOpponentDist correlatedPrior false).tv
        (conditionalOpponentDist correlatedPrior correlatedBeliefs false false) := by
  rw [interimUtility_correlated_misreport, add_sub_cancel_left, correlated_tv_eq_half]

private def profile (s t : Bool) : Bool → Bool := fun i ↦ if i then t else s

private def fullWeight (s t : Bool) : ℝ≥0 := if s = t then 7 / 16 else 1 / 16

/-- The symmetric full-support binary prior with diagonal mass `7/16` and
off-diagonal mass `1/16` at each profile. -/
def fullPrior : Measure (Bool → Bool) :=
  (↑(fullWeight false false) : ℝ≥0∞) • Measure.dirac (profile false false) +
    (↑(fullWeight false true) : ℝ≥0∞) • Measure.dirac (profile false true) +
    (↑(fullWeight true false) : ℝ≥0∞) • Measure.dirac (profile true false) +
    (↑(fullWeight true true) : ℝ≥0∞) • Measure.dirac (profile true true)

instance : IsProbabilityMeasure fullPrior := ⟨by
  simp only [fullPrior, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one, ← ENNReal.coe_add]
  norm_num [fullWeight]⟩

private def fullRow (i s : Bool) : Measure (Opp i) :=
  (↑(7 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (opponents i s) +
    (↑(1 / 8 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (opponents i (!s))

private instance (i s : Bool) : IsProbabilityMeasure (fullRow i s) := ⟨by
  simp only [fullRow, add_apply, smul_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul, mul_one, ← ENNReal.coe_add]
  norm_num⟩

private def fullKernel (i : Bool) : Kernel Bool (Opp i) :=
  Kernel.boolKernel (fullRow i false) (fullRow i true)

private instance (i : Bool) : IsMarkovKernel (fullKernel i) := by
  unfold fullKernel
  infer_instance

private theorem fullKernel_apply (i s : Bool) : fullKernel i s = fullRow i s := by
  cases s <;> rfl

private theorem coin_eq : coin =
    (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
      (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true := by
  simp [coin]

private theorem half_sum : (7 / 16 : ℝ≥0∞) + 16⁻¹ = 2⁻¹ := by
  have he := congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
    (show (7 / 16 : ℝ≥0) + 16⁻¹ = 2⁻¹ by norm_num)
  have h16 : (16 : ℝ≥0) ≠ 0 := by norm_num
  change (↑((7 / 16 : ℝ≥0) + 16⁻¹) : ℝ≥0∞) = ↑(2⁻¹ : ℝ≥0) at he
  rw [ENNReal.coe_add, ENNReal.coe_div h16, ENNReal.coe_inv h16, ENNReal.coe_inv_two] at he
  simpa only [ENNReal.coe_ofNat] using he

private theorem marginalType_full (i : Bool) : marginalType fullPrior i = coin := by
  apply Measure.ext_of_singleton
  intro s
  rw [marginalType, coin_eq]
  simp only [fullPrior, Measure.map_add _ _ (measurable_pi_apply i),
    Measure.map_smul _ (measurable_pi_apply i).aemeasurable,
    Measure.map_dirac' (measurable_pi_apply i), add_apply, smul_apply,
    smul_eq_mul]
  cases i <;> cases s <;>
    norm_num [profile, fullWeight, Measure.dirac_apply', Set.indicator, half_sum,
      add_comm (16⁻¹ : ℝ≥0∞) (7 / 16), ← ENNReal.coe_add, ← ENNReal.coe_mul]

private theorem drop_profile_false (s t : Bool) : drop false (profile s t) = opponents false t := by
  funext ⟨j, hj⟩
  cases j <;> simp_all [drop, profile, opponents]

private theorem drop_profile_true (s t : Bool) : drop true (profile s t) = opponents true s := by
  funext ⟨j, hj⟩
  cases j
  · rfl
  · exact (hj rfl).elim

private theorem fullRow_singleton (i s t : Bool) :
    fullRow i s {opponents i t} = (↑(if s = t then 7 / 8 else 1 / 8 : ℝ≥0) : ℝ≥0∞) := by
  cases s <;> cases t <;>
    norm_num [fullRow, add_apply, smul_apply,
      Set.indicator, opponents_eq_iff]

private theorem full_joint (i s t : Bool) :
    (fullPrior.map (fun θ ↦ (θ i, drop i θ))) {(s, opponents i t)} = ↑(fullWeight s t) := by
  have hm := (measurable_pi_apply i).prodMk (measurable_drop (Θ := fun _ : Bool ↦ Bool) i)
  simp only [fullPrior, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm, add_apply, smul_apply]
  cases i <;> cases s <;> cases t <;>
    norm_num [profile, fullWeight, drop_profile_false, drop_profile_true, Set.indicator,
      opponents_eq_iff, ← ENNReal.coe_add, ← ENNReal.coe_mul]

/-- Every binary profile is an atom of positive mass. -/
theorem fullPrior_pos (θ : Bool → Bool) : 0 < fullPrior {θ} := by
  have hd : drop false θ = opponents false (θ true) := by
    funext ⟨j, hj⟩
    cases j
    · exact (hj rfl).elim
    · rfl
  have hpre : (fun x : Bool → Bool ↦ (x false, drop false x)) ⁻¹'
      {(θ false, drop false θ)} = {θ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hs, ht⟩
      funext i
      cases i
      · exact hs
      · exact congrFun ht ⟨true, by decide⟩
    · rintro rfl
      exact ⟨rfl, rfl⟩
  have hm := full_joint false (θ false) (θ true)
  rw [← hd, Measure.map_apply ((measurable_pi_apply false).prodMk (measurable_drop false))
    (measurableSet_singleton _), hpre] at hm
  rw [hm]
  unfold fullWeight
  split <;> positivity

private theorem coin_compProd_full (i s t : Bool) :
    (coin.compProd (fullKernel i)) {(s, opponents i t)} =
      (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) * fullRow i s {opponents i t} := by
  rw [coin_eq, Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left,
    add_apply, smul_apply, smul_apply,
    Measure.dirac_compProd_apply (measurableSet_singleton _),
    Measure.dirac_compProd_apply (measurableSet_singleton _), fullKernel_apply, fullKernel_apply]
  cases s
  · rw [show Prod.mk false ⁻¹' {(false, opponents i t)} = {opponents i t} by ext x; simp,
      show Prod.mk true ⁻¹' {(false, opponents i t)} = ∅ by ext x; simp]
    simp
  · rw [show Prod.mk false ⁻¹' {(true, opponents i t)} = ∅ by ext x; simp,
      show Prod.mk true ⁻¹' {(true, opponents i t)} = {opponents i t} by ext x; simp]
    simp

/-- At each type the opponent matches it with probability `7/8`. -/
def fullBeliefs : ConditionalBeliefs fullPrior where
  opponents := fullKernel
  isMarkov _ := inferInstance
  disintegrates i := by
    rw [marginalType_full]
    apply Measure.ext_of_singleton
    rintro ⟨s, o⟩
    obtain ⟨t, rfl⟩ := (oppEquiv i).symm.surjective o
    change (coin.compProd (fullKernel i)) {(s, opponents i t)} =
      (fullPrior.map (fun θ ↦ (θ i, drop i θ))) {(s, opponents i t)}
    rw [coin_compProd_full, full_joint, fullRow_singleton, ← ENNReal.coe_mul]
    cases s <;> cases t <;> norm_num [fullWeight]

private theorem full_marginal_singleton (t : Bool) :
    (fullPrior.map (drop false)) {opponents false t} = (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  simp only [fullPrior, Measure.map_add _ _ (measurable_drop false),
    Measure.map_smul _ (measurable_drop false).aemeasurable,
    Measure.map_dirac' (measurable_drop false), add_apply, smul_apply,
    smul_eq_mul]
  cases t <;>
    norm_num [profile, fullWeight, drop_profile_false, Measure.dirac_apply', Set.indicator,
      opponents_eq_iff, half_sum, add_comm (16⁻¹ : ℝ≥0∞) (7 / 16),
      ← ENNReal.coe_add, ← ENNReal.coe_mul]

private theorem q_full (t : Bool) :
    marginalOpponentDist fullPrior false (opponents false t) = 1 / 2 := by
  rw [marginalOpponentDist, mass_ofPMF, full_marginal_singleton]
  norm_num [ENNReal.coe_toReal]

private theorem p_full (t : Bool) :
    conditionalOpponentDist fullPrior fullBeliefs false false (opponents false t) =
      if t then 1 / 8 else 7 / 8 := by
  rw [conditionalOpponentDist, mass_ofPMF]
  change (fullKernel false false {opponents false t}).toReal = _
  rw [fullKernel_apply, fullRow_singleton]
  cases t <;> norm_num [ENNReal.coe_toReal]

/-- With all four profiles positive, the refined bound is attained and the
TV-only bound is strict. The three values are gain, TV, and expected welfare loss. -/
theorem full_support_gain_tv_loss :
    interimUtility correlatedEnvironment (agv correlatedEnvironment fullPrior correlatedRule)
        fullPrior fullBeliefs false false true -
      interimUtility correlatedEnvironment (agv correlatedEnvironment fullPrior correlatedRule)
        fullPrior fullBeliefs false false false = 1 / 4 ∧
    (marginalOpponentDist fullPrior false).tv
      (conditionalOpponentDist fullPrior fullBeliefs false false) = 3 / 8 ∧
    (conditionalOpponentDist fullPrior fullBeliefs false false).expect
      (welfareLoss correlatedEnvironment correlatedRule false false true) = 1 / 8 := by
  have hpriv : correlatedEnvironment.IsPrivateValues :=
    QuasilinearEnvironment.isPrivateValues_ofPrivate _
  rw [agv_eq_expectedGroves, interimUtility_sub_expectedGroves_eq _ _ _ _ _ hpriv,
    FinDist.tv, sum_opp]
  simp only [FinDist.expect_eq_sum, FinDist.pmf_eq_coe, sum_opp]
  norm_num [q_full, p_full, delta_opp, loss_opp, smul_eq_mul]

/-- The welfare-loss correction is strictly positive under the full-support prior. -/
theorem full_support_gain_lt_tv :
    interimUtility correlatedEnvironment (agv correlatedEnvironment fullPrior correlatedRule)
        fullPrior fullBeliefs false false true -
      interimUtility correlatedEnvironment (agv correlatedEnvironment fullPrior correlatedRule)
        fullPrior fullBeliefs false false false <
    (marginalOpponentDist fullPrior false).tv
      (conditionalOpponentDist fullPrior fullBeliefs false false) := by
  rw [full_support_gain_tv_loss.1, full_support_gain_tv_loss.2.1]
  norm_num

end MathEconLib.Examples.Mechanism.ExpectedExternalityTV
