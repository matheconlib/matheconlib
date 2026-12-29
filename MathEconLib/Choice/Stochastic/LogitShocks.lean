/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Logit choice from independent shocks

For positive attractions b and independent unit exponential draws E, alternative
i has utility log bᵢ − log Eᵢ. The additive shocks −log Eᵢ have the type-I
extreme-value law. Maximizing utility amounts to minimizing Eᵢ / bᵢ. Conditional
on Eᵢ = t, alternative i wins exactly when all rival draws exceed t bⱼ / bᵢ.
Integrating their joint survival probability yields the logit formula.

The event refers to a unique maximizer under the utility preference. The choice
law uses strict wins, whose probabilities sum to one, so no tie-breaking is needed.
Ellison and Glaeser apply this choice rule to plant location.

Glenn Ellison and Edward L. Glaeser (1997), *Geographic Concentration in U.S. Manufacturing
Industries: A Dartboard Approach*, JPE 105(5), 889–927, Section II.A, equations (1)–(4).
[DOI: 10.1086/262098](https://doi.org/10.1086/262098).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
open MathEconLib.Probability MathEconLib.Preferences

namespace MathEconLib.Choice.Stochastic.LogitShocks

variable {R : Type*} [Fintype R]

/-- Independent unit exponential draws. -/
def shocks (R : Type*) [Fintype R] : Measure (R → ℝ) :=
  Measure.pi fun _ : R ↦ expMeasure 1

/-- Draws on the positive support for which i strictly beats every rival. -/
def wins (b : R → ℝ) (i : R) : Set (R → ℝ) :=
  {e | (∀ j, 0 < e j) ∧ ∀ j, j ≠ i → log (b j) - log (e j) < log (b i) - log (e i)}

omit [Fintype R] in
/-- The strict win event is equivalent to a singleton utility-maximizing choice set
on the positive support of the shocks. -/
theorem wins_iff_maximizers (b e : R → ℝ) (i : R) (he : ∀ j, 0 < e j) :
    e ∈ wins b i ↔
      maximizers (Preference.ofUtility (fun j ↦ log (b j) - log (e j))) univ = {i} := by
  let u := fun j ↦ log (b j) - log (e j)
  have hm (j : R) :
      j ∈ maximizers (Preference.ofUtility u) univ ↔ ∀ k, u k ≤ u j := by
    rw [mem_maximizers]
    exact ⟨fun h k ↦ h.2 k (mem_univ k), fun h ↦ ⟨mem_univ j, fun k _ ↦ h k⟩⟩
  constructor
  · rintro ⟨_, h⟩
    ext j
    rw [hm, mem_singleton_iff]
    refine ⟨fun hj ↦ Classical.byContradiction fun hji ↦ (h j hji).not_ge (hj i), ?_⟩
    rintro rfl k
    exact (eq_or_ne k j).elim (fun hk ↦ hk ▸ le_rfl) fun hk ↦ (h k hk).le
  · intro h
    have hi := (hm i).mp (by rw [h]; exact mem_singleton i)
    refine ⟨he, fun j hj ↦ lt_of_not_ge fun hij ↦ hj ?_⟩
    have hj' := (hm j).mpr fun k ↦ (hi k).trans hij
    rwa [h, mem_singleton_iff] at hj'

omit [Fintype R] in
private lemma wins_iff {b : R → ℝ} (hb : ∀ j, 0 < b j) (i : R) (e : R → ℝ) :
    e ∈ wins b i ↔ 0 < e i ∧ ∀ j, j ≠ i → e i / b i * b j < e j := by
  have h (he : ∀ j, 0 < e j) (j : R) :
      log (b j) - log (e j) < log (b i) - log (e i) ↔ e i / b i * b j < e j := by
    rw [← log_div (hb j).ne' (he j).ne', ← log_div (hb i).ne' (he i).ne',
      log_lt_log_iff (div_pos (hb j) (he j)) (div_pos (hb i) (he i)),
      div_lt_div_iff₀ (he j) (he i), div_mul_eq_mul_div, div_lt_iff₀ (hb i)]
    rw [mul_comm (b j), mul_comm (b i)]
  refine ⟨fun ⟨he, hm⟩ ↦ ⟨he i, fun j hj ↦ (h he j).mp (hm j hj)⟩, ?_⟩
  rintro ⟨hi, hr⟩
  have he (j : R) : 0 < e j := by
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    exact (mul_pos (div_pos hi (hb i)) (hb j)).trans (hr j hj)
  exact ⟨he, fun j hj ↦ (h he j).mpr (hr j hj)⟩

private lemma exp_tail {t : ℝ} (ht : 0 ≤ t) : (expMeasure 1).real (Ioi t) = exp (-t) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one, ite_eq_left ht, one_mul, probReal_univ, sub_sub_cancel]

section

variable [DecidableEq R]

private def insertDraw (i : R) (u : ℝ × (R → ℝ)) := Function.update u.2 i u.1

-- Separate the chosen coordinate without changing the law of the vector.
private lemma insert_preserving (i : R) :
    MeasurePreserving (insertDraw i) ((expMeasure 1).prod (shocks R)) (shocks R) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hm : Measurable (insertDraw i) := measurable_update'.comp measurable_swap
  refine ⟨hm, Eq.symm (Measure.pi_eq fun s hs ↦ ?_)⟩
  have he : insertDraw i ⁻¹' (univ.pi s) =
      s i ×ˢ ((↑(Finset.univ.erase i) : Set R).pi s) := by
    ext u
    simp only [mem_preimage, insertDraw, mem_prod, mem_pi, Finset.mem_coe,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      exact ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩
    · rintro ⟨hi, h⟩ j
      by_cases hj : j = i
      · subst j
        simpa using hi
      simpa [hj] using h j hj
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, shocks, Measure.prod_prod,
    Measure.pi_pi_finset, Finset.mul_prod_erase _ (fun j ↦ expMeasure 1 (s j)) (Finset.mem_univ i)]

private lemma win_section {b : R → ℝ} (hb : ∀ j, 0 < b j) (i : R) (t : ℝ) (ht : 0 < t) :
    (shocks R).real (Prod.mk t ⁻¹' (insertDraw i ⁻¹' wins b i)) =
      ∏ j ∈ Finset.univ.erase i, exp (-(t / b i * b j)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have he : Prod.mk t ⁻¹' (insertDraw i ⁻¹' wins b i) =
      (↑(Finset.univ.erase i) : Set R).pi (fun j ↦ Ioi (t / b i * b j)) := by
    ext e
    simp only [mem_preimage, wins_iff hb, insertDraw, Function.update_self, ht, true_and,
      mem_pi, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, mem_Ioi]
    exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [Function.update_of_ne hj]
  rw [he, Measure.real, shocks, Measure.pi_pi_finset, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ exp_tail (mul_pos (div_pos ht (hb i)) (hb j)).le

end

/-- The probability that i strictly maximizes utility under independent shocks. -/
theorem win_probability {b : R → ℝ} (hb : ∀ j, 0 < b j) (i : R) :
    (shocks R).real (wins b i) = b i / ∑ j, b j := by
  classical
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have : IsProbabilityMeasure (shocks R) := by
    unfold shocks
    infer_instance
  have hm : MeasurableSet (wins b i) := by
    rw [wins, ofPred_and]
    apply MeasurableSet.inter
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_const.sub (measurable_pi_apply j).log)
          (measurable_const.sub (measurable_pi_apply i).log)
  have hs := (insert_preserving i).measurable hm
  let g := fun t ↦ (shocks R).real (Prod.mk t ⁻¹' (insertDraw i ⁻¹' wins b i))
  have hh : (shocks R).real (wins b i) = ∫ t, g t ∂expMeasure 1 := by
    rw [Measure.real, ← (insert_preserving i).measure_preimage hm.nullMeasurableSet,
      Measure.prod_apply hs, ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
    rfl
  have hsum : 0 < ∑ j, b j :=
    Finset.sum_pos (fun j _ ↦ hb j) ⟨i, Finset.mem_univ i⟩
  rw [hh]
  change (∫ t, g t ∂volume.withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (exponentialPDF 1) from (measurable_exponentialPDFReal 1).ennreal_ofReal)
    (Filter.Eventually.of_forall fun t ↦ ENNReal.ofReal_lt_top) g]
  calc
    _ = ∫ t in Ioi (0 : ℝ), exp ((-((∑ j, b j) / b i)) * t) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by
        rw [ae_iff]
        simp] with t ht
      rcases lt_or_gt_of_ne ht with hn | hp
      · simp [exponentialPDF_of_neg hn, indicator, hn.not_gt]
      rw [indicator_of_mem hp, exponentialPDF_of_nonneg hp.le, one_mul, one_mul,
        ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, show g t = _ from win_section hb i t hp,
        ← Real.exp_sum, ← Real.exp_add]
      congr 1
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.add_sum_erase _ b
        (Finset.mem_univ i)]
      have hi := hb i
      field_simp
      ring
    _ = _ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (div_pos hsum (hb i)))]
      simp

/-- With utilities u, the choice probability is proportional to exp u. -/
theorem win_probability_exp (u : R → ℝ) (i : R) :
    (shocks R).real (wins (fun j ↦ exp (u j)) i) = exp (u i) / ∑ j, exp (u j) :=
  win_probability (fun j ↦ exp_pos (u j)) i

/-- Strict winning probabilities form a finite distribution.
In particular, the strict-winner events already exhaust probability one. -/
def choiceLaw [Nonempty R] (b : R → ℝ) (hb : ∀ i, 0 < b i) : FinDist R :=
  ⟨fun i ↦ (shocks R).real (wins b i), fun i ↦ measureReal_nonneg, by
    simp_rw [win_probability hb, ← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty).ne'⟩

variable {P : Type*} [Fintype P] {b : R → ℝ}

/-- The probability of a profile of strict maximizers factors across independent decision makers. -/
theorem profile_mass (v : P → R) :
    (Measure.pi (fun _ : P ↦ shocks R)).real (Set.univ.pi fun k ↦ wins b (v k)) =
      ∏ k, (shocks R).real (wins b (v k)) := by
  have := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have : IsProbabilityMeasure (shocks R) := by
    unfold shocks
    infer_instance
  rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

end MathEconLib.Choice.Stochastic.LogitShocks
