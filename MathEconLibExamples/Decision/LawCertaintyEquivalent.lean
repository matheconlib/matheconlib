/-
Copyright (c) 2026 Siyang Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu
-/
module

public import MathEconLib.Decision.LawCertaintyEquivalent
public import MathEconLib.ValueDistribution.Uniform
public import MathEconLibExamples.Decision.CertaintyEquivalent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Certainty equivalents and risk premia of probability laws: worked examples

Checked applications of `IsLawCertaintyEquivalent` and `IsLawRiskPremium`.

A continuous law, the uniform distribution on `[0, 1]` under the square-root utility:

* its expected utility is `2/3` and its mean is `1/2`;
* its certainty equivalent is `4/9` and its risk premium is `1/18`;
* the general existence, uniqueness and sign results apply: `1/18` is its only risk premium, and
  every risk premium of it is nonnegative.

Finite lotteries, through their laws:

* the square-root coin of `MathEconLibExamples/Decision/CertaintyEquivalent.lean` keeps its
  certainty equivalent `9/4` and its risk premium `1/4`. The sign theorem applies on the unbounded
  domain `[0, ∞)`;
* a lottery with a repeated outcome: three equally likely labels with outcomes `1`, `4`, `4` have
  certainty equivalent `25/9`;
* an outcome of zero probability outside the interval does not affect the support condition, so
  the existence result for laws still applies;
* under linear utility, the fair lottery on `1/4` and `3/4` has certainty equivalent `1/2` in the
  open wealth domain `(0, 1)`.
-/

@[expose] public section

open MeasureTheory Set
open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.Decision.LawCertaintyEquivalentExamples

open CertaintyEquivalentExamples

/-! ### The uniform law on `[0, 1]` -/

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev unif : ProbabilityMeasure ℝ := ValueDistribution.uniformInterval 0 1 one_pos

private lemma unif_supported : ValueDistribution.IsSupportedOnInterval unif 0 1 :=
  ValueDistribution.uniformInterval_supported 0 1 one_pos

/-- An integral against the uniform law on `[0, 1]` is the interval integral over `[0, 1]`. -/
theorem integral_unif (f : ℝ → ℝ) : ∫ w, f w ∂(unif : Measure ℝ) = ∫ w in (0 : ℝ)..1, f w := by
  rw [ValueDistribution.toMeasure_uniformInterval, ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Icc, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp

/-- The uniform law on `[0, 1]` has mean `1/2`. -/
theorem unif_mean : ∫ w, w ∂(unif : Measure ℝ) = 1 / 2 := by
  rw [integral_unif, integral_id]
  norm_num

/-- Under the square-root utility the uniform law on `[0, 1]` has expected utility `2/3`. -/
theorem unif_expected_sqrt : ∫ w, Real.sqrt w ∂(unif : Measure ℝ) = 2 / 3 := by
  rw [integral_unif]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

private lemma sqrt_four_ninths : Real.sqrt (4 / 9) = 2 / 3 := by
  rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma continuousOn_sqrt {s : Set ℝ} : ContinuousOn Real.sqrt s :=
  Real.continuous_sqrt.continuousOn

private lemma strictMonoOn_sqrt_Icc {a b : ℝ} (ha : 0 ≤ a) : StrictMonoOn Real.sqrt (Icc a b) :=
  Real.strictMonoOn_sqrt.mono fun _ hw ↦ ha.trans hw.1

private lemma concaveOn_sqrt_Icc {a b : ℝ} (ha : 0 ≤ a) : ConcaveOn ℝ (Icc a b) Real.sqrt :=
  Real.strictConcaveOn_sqrt.concaveOn.subset (fun _ hw ↦ ha.trans hw.1) (convex_Icc a b)

/-- Continuous application. The certainty equivalent of the uniform law on `[0, 1]` under the
square-root utility is `4/9`, since `√(4/9) = 2/3`. -/
theorem unif_isLawCertaintyEquivalent :
    IsLawCertaintyEquivalent Real.sqrt (Icc 0 1) unif (4 / 9) :=
  ⟨by norm_num, unif_supported.integrable_of_continuousOn continuousOn_sqrt,
    by rw [sqrt_four_ninths, unif_expected_sqrt]⟩

/-- The uniform law on `[0, 1]` has risk premium `1/2 - 4/9 = 1/18`, obtained from its certainty
equivalent through the conversion. -/
theorem unif_isLawRiskPremium : IsLawRiskPremium Real.sqrt (Icc 0 1) unif (1 / 18) := by
  have h := unif_isLawCertaintyEquivalent.isLawRiskPremium unif_supported.integrable_id
  rwa [unif_mean, show (1 / 2 - 4 / 9 : ℝ) = 1 / 18 by norm_num] at h

/-- Application of the existence and uniqueness result: the square root is continuous and
injective on `[0, 1]`, so the uniform law has exactly one risk premium. -/
theorem unif_existsUnique_isLawRiskPremium :
    ∃! π, IsLawRiskPremium Real.sqrt (Icc 0 1) unif π :=
  existsUnique_isLawRiskPremium continuousOn_sqrt (strictMonoOn_sqrt_Icc le_rfl).injOn
    unif_supported

/-- Application of the uniqueness result: every risk premium of the uniform law equals `1/18`. -/
theorem unif_isLawRiskPremium_iff {π : ℝ} :
    IsLawRiskPremium Real.sqrt (Icc 0 1) unif π ↔ π = 1 / 18 :=
  ⟨fun h ↦ h.eq_of_injOn (strictMonoOn_sqrt_Icc le_rfl).injOn unif_isLawRiskPremium,
    fun h ↦ h ▸ unif_isLawRiskPremium⟩

/-- Application of the sign result: the square root is continuous, concave and strictly increasing
on `[0, 1]`, so every risk premium of the uniform law is nonnegative. -/
theorem unif_lawRiskPremium_nonneg {π : ℝ} (hπ : IsLawRiskPremium Real.sqrt (Icc 0 1) unif π) :
    0 ≤ π :=
  hπ.nonneg continuousOn_sqrt (concaveOn_sqrt_Icc le_rfl) (strictMonoOn_sqrt_Icc le_rfl)
    unif_supported

/-! ### Finite lotteries through their laws -/

/-- The law of the square-root coin has the coin's certainty equivalent `9/4`. -/
theorem coin_isLawCertaintyEquivalent :
    IsLawCertaintyEquivalent Real.sqrt (Ici 0) (coin.outcomeLaw ![1, 4]) (9 / 4) :=
  isLawCertaintyEquivalent_outcomeLaw_iff.mpr coin_isCertaintyEquivalent

/-- The law of the square-root coin has the coin's risk premium `1/4`. -/
theorem coin_isLawRiskPremium :
    IsLawRiskPremium Real.sqrt (Ici 0) (coin.outcomeLaw ![1, 4]) (1 / 4) :=
  isLawRiskPremium_outcomeLaw_iff.mpr coin_isRiskPremium

/-- The law of the square-root coin has a nonnegative risk premium on the nonnegative wealth
domain `[0, ∞)`. -/
theorem coin_lawRiskPremium_nonneg : (0 : ℝ) ≤ 1 / 4 := by
  refine coin_isLawRiskPremium.nonneg_of_isClosed continuousOn_sqrt
    Real.strictConcaveOn_sqrt.concaveOn Real.strictMonoOn_sqrt isClosed_Ici ?_
  exact (coin.ae_outcomeLaw_iff ![1, 4] (Ici 0)).mpr fun i _ ↦ by fin_cases i <;> norm_num

/-- Three equally likely labels, two of which give the same outcome `4`. -/
noncomputable abbrev triple : FinDist (Fin 3) := FinDist.uniform

/-- Repeated outcomes. The labels `1` and `2` both give outcome `4`, so the law puts mass `2/3`
there. The expected utility is `(1 + 2 + 2) / 3 = 5/3` and the certainty equivalent is `25/9`. -/
theorem triple_isLawCertaintyEquivalent :
    IsLawCertaintyEquivalent Real.sqrt (Icc 1 4) (triple.outcomeLaw ![1, 4, 4]) (25 / 9) := by
  refine isLawCertaintyEquivalent_outcomeLaw_iff.mpr ⟨by norm_num, ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h25 : Real.sqrt (25 / 9) = 5 / 3 := by
    rw [show (25 / 9 : ℝ) = (5 / 3) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h25]
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_three, h4]

/-- Application of the sign result for laws to a finite lottery with a repeated outcome: its
certainty equivalent `25/9` is at most its mean `3`. -/
theorem triple_certaintyEquivalent_le_mean :
    (25 / 9 : ℝ) ≤ ∫ w, w ∂(triple.outcomeLaw ![1, 4, 4] : Measure ℝ) :=
  triple_isLawCertaintyEquivalent.le_integral continuousOn_sqrt (concaveOn_sqrt_Icc zero_le_one)
    (strictMonoOn_sqrt_Icc zero_le_one)
    (isSupportedOnInterval_outcomeLaw_iff.mpr fun i _ ↦ by fin_cases i <;> norm_num)

/-- Support boundary: outcome `-5` has zero probability and lies outside `[0, 4]`. The law is still
carried by `[0, 4]`, so the existence result for laws applies. -/
theorem zero_prob_exists_isLawCertaintyEquivalent :
    ∃ c, IsLawCertaintyEquivalent Real.sqrt (Icc 0 4)
      ((FinDist.pure (0 : Fin 2)).outcomeLaw ![4, -5]) c := by
  refine exists_isLawCertaintyEquivalent continuousOn_sqrt
    (isSupportedOnInterval_outcomeLaw_iff.mpr fun i hi ↦ ?_)
  fin_cases i
  · norm_num
  · simp at hi

/-- Under linear utility on the open interval `(0, 1)`, the fair lottery on `1/4` and `3/4` has
certainty equivalent `1/2`. -/
theorem openInterval_coin_isLawCertaintyEquivalent :
    IsLawCertaintyEquivalent id (Ioo 0 1) (coin.outcomeLaw ![1 / 4, 3 / 4]) (1 / 2) := by
  have hμ := (coin.ae_outcomeLaw_iff ![1 / 4, 3 / 4] (Ioo 0 1)).mpr
    (fun i _ ↦ by fin_cases i <;> norm_num)
  obtain ⟨c, hc⟩ := exists_isLawCertaintyEquivalent_of_convex (convex_Ioo 0 1)
    continuousOn_id hμ (coin.integrable_outcomeLaw ![1 / 4, 3 / 4] id)
  have hmean : coin.expect (![1 / 4, 3 / 4] : Fin 2 → ℝ) = 1 / 2 := by
    norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two, coin]
  have hc' : c = 1 / 2 := by
    simpa only [id_eq, coin.integral_id_outcomeLaw, hmean] using hc.2.2
  exact hc' ▸ hc

end MathEconLib.Decision.LawCertaintyEquivalentExamples
