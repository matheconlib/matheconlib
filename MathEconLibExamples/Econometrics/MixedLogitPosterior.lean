/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.MixedLogit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Scalar posterior inversion for two mixed-logit types

The full finite menu includes the reference option `o`. Type shifts are `b j`
and `b j + log (c j)`, and the second type has population mass `w`. Observed
positive shares determine one positive scalar root, independently of menu size.
The root decodes the unique utility vector normalized at `o`.

The scalar `r` is the population-odds ratio times the ratio of conditional logit
normalizers. The posterior odds for option `j` are `c j * r`; in particular,
posterior odds at the reference option are `c o * r`, not necessarily `r`.
This result verifies the mathematical reduction. It makes no runtime or
floating-point error claim about an implementation of the scalar solver.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.MixedLogitPosterior

open MeasureTheory MathEconLib.Probability
open MathEconLib.Choice.Stochastic.MixedLogit
open scoped ENNReal BigOperators

variable {J : Type*} [Fintype J]

/-- Two taste types with strictly positive population masses. -/
noncomputable def typeLaw (w : Set.Ioo (0 : ℝ) 1) : Measure Bool :=
  ENNReal.ofReal (1 - w.val) • Measure.dirac false +
    ENNReal.ofReal w.val • Measure.dirac true

instance (w : Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (typeLaw w) where
  measure_univ := by
    simp [typeLaw, ← ENNReal.ofReal_add (sub_nonneg.mpr w.property.2.le) w.property.1.le]

private theorem integral_typeLaw (w : Set.Ioo (0 : ℝ) 1) (f : Bool → ℝ) :
    ∫ t, f t ∂typeLaw w = (1 - w.val) * f false + w.val * f true := by
  rw [typeLaw, integral_add_measure ((integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top) ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr w.property.2.le),
    ENNReal.toReal_ofReal w.property.1.le]

/-- The second type has an option-specific additive log premium. -/
noncomputable def typeTastes (b c : J → ℝ) (t : Bool) (j : J) : ℝ :=
  if t then b j + Real.log (c j) else b j

/-- Population mass obtained by averaging posterior type probabilities over all options. -/
noncomputable def posteriorMass (s c : J → ℝ) (r : ℝ) : ℝ :=
  ∑ j, s j * (c j * r / (1 + c j * r))

/-- Utility decoder, normalized at the offered reference option. -/
noncomputable def posteriorUtility (o : J) (s b c : J → ℝ) (r : ℝ) (j : J) : ℝ :=
  Real.log (s j / s o) - (b j - b o) +
    Real.log (1 + c o * r) - Real.log (1 + c j * r)

/-- Positive shares and taste ratios make the scalar equation strictly increasing. -/
theorem posteriorMass_strictMonoOn (o : J) (s c : J → ℝ)
    (hs : ∀ j, 0 < s j) (hc : ∀ j, 0 < c j) :
    StrictMonoOn (posteriorMass s c) (Set.Ioi 0) := by
  intro r hr t ht hrt
  have hterm (j : J) : s j * (c j * r / (1 + c j * r)) <
      s j * (c j * t / (1 + c j * t)) := by
    apply mul_lt_mul_of_pos_left _ (hs j)
    have hcr := mul_pos (hc j) hr
    have hct := mul_pos (hc j) ht
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith [mul_lt_mul_of_pos_left hrt (hc j)]
  exact Finset.sum_lt_sum (fun j _ ↦ (hterm j).le) ⟨o, Finset.mem_univ o, hterm o⟩

omit [Fintype J] in
private theorem recover_at_odds (o : J) {s b c u : J → ℝ} {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : ∀ j, 0 < c j) (hu : u o = 0)
    (hi : ∀ j, s j = a * Real.exp (u j + b j) * (1 + c j * r)) :
    u = posteriorUtility o s b c r := by
  funext j
  have hj := hc j
  have ho := hc o
  unfold posteriorUtility
  rw [hi j, hi o, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp, hu]
  ring

/-- Existence of a positive scalar root and its decoded normalized utility.
The general mixed-logit inverse supplies existence; the remaining steps are accounting. -/
theorem exists_posterior_inverse (w : Set.Ioo (0 : ℝ) 1) (b c : J → ℝ)
    (hc : ∀ j, 0 < c j) (o : J) (s : FinDist J) (hs : ∀ j, 0 < s.pmf j) :
    ∃ r, 0 < r ∧ posteriorMass s.pmf c r = w.val ∧
      posteriorUtility o s.pmf b c r o = 0 ∧
      share (typeLaw w) (typeTastes b c) (posteriorUtility o s.pmf b c r) = s.pmf := by
  obtain ⟨u, ⟨hu, hF⟩, _⟩ := existsUnique_utility (typeLaw w) (typeTastes b c)
    (fun _ ↦ (measurable_of_finite _).aemeasurable) o s hs
  let x (j : J) := Real.exp (u j + b j)
  have hx (j : J) : 0 < x j := Real.exp_pos _
  have hz : 0 < ∑ j, x j :=
    Finset.sum_pos' (fun j _ ↦ (hx j).le) ⟨o, Finset.mem_univ o, hx o⟩
  have ht : 0 < ∑ j, x j * c j :=
    Finset.sum_pos' (fun j _ ↦ (mul_pos (hx j) (hc j)).le)
      ⟨o, Finset.mem_univ o, mul_pos (hx o) (hc o)⟩
  let a := (1 - w.val) / (∑ j, x j)
  let d := w.val / (∑ j, x j * c j)
  let r := d / a
  have ha : 0 < a := div_pos (sub_pos.mpr w.property.2) hz
  have hd : 0 < d := div_pos w.property.1 ht
  have hr : 0 < r := div_pos hd ha
  have har : a * r = d := mul_div_cancel₀ _ ha.ne'
  have h₁ : d * (∑ j, x j * c j) = w.val := div_mul_cancel₀ _ ht.ne'
  have he (j : J) : Real.exp (u j + (b j + Real.log (c j))) = x j * c j := by
    rw [← add_assoc, Real.exp_add, Real.exp_log (hc j)]
  have hshares (j : J) : s.pmf j = a * x j + d * (x j * c j) := by
    rw [← congrFun hF j, share, integral_typeLaw]
    simp only [conditionalShare, typeTastes, Bool.false_eq_true, ↓reduceIte, he]
    unfold a d x
    ring
  have hi (j : J) : s.pmf j = a * x j * (1 + c j * r) := by
    rw [hshares, ← har]
    ring
  have hmass : posteriorMass s.pmf c r = w.val := by
    have hin (j : J) : s.pmf j * (c j * r / (1 + c j * r)) =
        a * r * (x j * c j) := by
      have hj := hc j
      rw [hi]
      field_simp
    simp only [posteriorMass, hin, ← Finset.mul_sum, har, h₁]
  have hdecode : u = posteriorUtility o s.pmf b c r :=
    recover_at_odds o ha hr hc hu hi
  exact ⟨r, hr, hmass, hdecode ▸ hu, hdecode ▸ hF⟩

/-- The scalar posterior equation has exactly one strictly positive root. -/
theorem existsUnique_posterior_root (w : Set.Ioo (0 : ℝ) 1) (c : J → ℝ)
    (hc : ∀ j, 0 < c j) (o : J) (s : FinDist J) (hs : ∀ j, 0 < s.pmf j) :
    ∃! r, 0 < r ∧ posteriorMass s.pmf c r = w.val := by
  obtain ⟨r, hr, he, _⟩ := exists_posterior_inverse w (fun _ ↦ 0) c hc o s hs
  refine ⟨r, ⟨hr, he⟩, ?_⟩
  intro t ht
  exact (posteriorMass_strictMonoOn o s.pmf c hs hc).injOn ht.1 hr (ht.2.trans he.symm)

/-- Any positive root decodes the unique normalized utility reproducing the observed shares. -/
theorem posteriorUtility_unique (w : Set.Ioo (0 : ℝ) 1) (b c : J → ℝ)
    (hc : ∀ j, 0 < c j) (o : J) (s : FinDist J) (hs : ∀ j, 0 < s.pmf j)
    {r : ℝ} (hr : 0 < r) (he : posteriorMass s.pmf c r = w.val) :
    (posteriorUtility o s.pmf b c r o = 0 ∧
      share (typeLaw w) (typeTastes b c) (posteriorUtility o s.pmf b c r) = s.pmf) ∧
    ∀ u, u o = 0 ∧ share (typeLaw w) (typeTastes b c) u = s.pmf →
      u = posteriorUtility o s.pmf b c r := by
  obtain ⟨t, ht, hte, hnorm, hshare⟩ := exists_posterior_inverse w b c hc o s hs
  have htr := (posteriorMass_strictMonoOn o s.pmf c hs hc).injOn ht hr (hte.trans he.symm)
  subst t
  refine ⟨⟨hnorm, hshare⟩, ?_⟩
  obtain ⟨u₀, hu₀, huniq⟩ := existsUnique_utility (typeLaw w) (typeTastes b c)
    (fun _ ↦ (measurable_of_finite _).aemeasurable) o s hs
  intro u hu
  exact (huniq u hu).trans (huniq _ ⟨hnorm, hshare⟩).symm

private theorem log_correction_bounds {a d c : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) (had : a ≤ d) :
    0 ≤ Real.log (1 + c * d) - Real.log (1 + c * a) ∧
      Real.log (1 + c * d) - Real.log (1 + c * a) ≤ Real.log d - Real.log a := by
  have hca : 0 < 1 + c * a := by positivity
  have hcd : 0 < 1 + c * d := by positivity
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hca (by nlinarith))
  · have hratio : (1 + c * d) / (1 + c * a) ≤ d / a := by
      apply (div_le_div_iff₀ hca ha).mpr
      nlinarith
    have hlog := Real.log_le_log (div_pos hcd hca) hratio
    rwa [Real.log_div hcd.ne' hca.ne', Real.log_div hd.ne' ha.ne'] at hlog

omit [Fintype J] in
private theorem posteriorUtility_ordered_error (o : J) (s b c : J → ℝ)
    (hc : ∀ j, 0 < c j) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (had : a ≤ d)
    (j : J) :
    |posteriorUtility o s b c d j - posteriorUtility o s b c a j| ≤
      Real.log d - Real.log a := by
  have ho := log_correction_bounds ha hd (hc o) had
  have hj := log_correction_bounds ha hd (hc j) had
  unfold posteriorUtility
  apply abs_le.mpr
  constructor <;> linarith [ho.1, ho.2, hj.1, hj.2]

/-- A scalar solver bracket gives a uniform coordinate error bound for the decoded utility.
Both log corrections increase by an amount between zero and the log width; their
 difference therefore costs one log width, rather than twice that width. The exact
 normalized inverse exists and is unique by `posteriorUtility_unique` and
 `existsUnique_posterior_root`. -/
theorem posteriorUtility_bracket_error (w : Set.Ioo (0 : ℝ) 1) (b c : J → ℝ)
    (hc : ∀ j, 0 < c j) (o : J) (s : FinDist J) (hs : ∀ j, 0 < s.pmf j)
    {lo hi r : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hlow : posteriorMass s.pmf c lo ≤ w.val)
    (hupp : w.val ≤ posteriorMass s.pmf c hi) (hr : r ∈ Set.Icc lo hi)
    (u : J → ℝ) (hu : u o = 0 ∧ share (typeLaw w) (typeTastes b c) u = s.pmf)
    (j : J) :
    |posteriorUtility o s.pmf b c r j - u j| ≤ Real.log hi - Real.log lo := by
  obtain ⟨t, ⟨ht, he⟩, _⟩ := existsUnique_posterior_root w c hc o s hs
  have hm := posteriorMass_strictMonoOn o s.pmf c hs hc
  have hlt : lo ≤ t := by
    by_contra h
    have hstrict := hm ht hlo (lt_of_not_ge h)
    linarith
  have hth : t ≤ hi := by
    by_contra h
    have hstrict := hm hhi ht (lt_of_not_ge h)
    linarith
  rw [(posteriorUtility_unique w b c hc o s hs ht he).2 u hu]
  have hrpos : 0 < r := lt_of_lt_of_le hlo hr.1
  rcases le_total r t with hrt | htr
  · have herr := posteriorUtility_ordered_error o s.pmf b c hc hrpos ht hrt j
    rw [abs_sub_comm] at herr
    have hupper := Real.log_le_log ht hth
    have hlower := Real.log_le_log hlo hr.1
    exact herr.trans (by linarith)
  · have herr := posteriorUtility_ordered_error o s.pmf b c hc ht hrpos htr j
    have hupper := Real.log_le_log hrpos hr.2
    have hlower := Real.log_le_log hlo hlt
    exact herr.trans (by linarith)

end MathEconLib.Examples.Econometrics.MixedLogitPosterior
