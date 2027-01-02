/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.Calendar
public import MathEconLibExamples.Econometrics.StaggeredDiD.Panel
public import MathEconLibExamples.Econometrics.DiDStrata
public import MathEconLibExamples.Econometrics.DiDAdjustment

/-!
# Covariate-adjusted group-time comparisons

A comparison uses an adoption cohort and a pool of eligible controls. For instance,
`notYet t a` includes never-treated units and every cohort outside its anticipation
window at follow-up. Conditioning the original panel law on the two arms determines
the covariate distributions, including the relative masses of the pooled controls.

This is a finite-panel version of Baker, Callaway, Cunningham, Goodman-Bacon and
Sant'Anna (2026), [Difference-in-Differences Designs: A Practitioner's Guide](https://psantanna.com/files/DiD_JEL.pdf),
Sections 4 and 5.2.5, pp. 546–547 for the staggered formulas. We allow a safe earlier
baseline and impose conditional parallel trends for the chosen long difference
against the chosen pool. We require control support wherever target mass is positive.
The panel law may already encode fixed population weights. The researcher must
justify that the chosen covariates are measured before treatment.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω X : Type*} [Fintype Ω] [Fintype X] {D : Panel Ω}

/-- A prespecified cohort-date comparison with a positive-mass, calendar-eligible control pool. -/
structure Comparison (D : Panel Ω) where
  g : ℤ
  b : ℤ
  t : ℤ
  a : ℕ
  pool : Option ℤ → Bool
  before : b + a < g
  after : g ≤ t
  safe : ∀ k, pool (some k) = true → t + a < k
  hg : 0 < D.law.probEvent {i | D.cohort i = some g}
  hc : 0 < D.law.probEvent {i | pool (D.cohort i) = true}

namespace Comparison

open Strata Adjustment

/-- Recover the original one-control comparison, including never-treated controls. -/
def single (w : Window)
    (hg : 0 < D.law.probEvent {i | D.cohort i = some w.g})
    (hc : 0 < D.law.probEvent {i | D.cohort i = w.control}) : Comparison D where
  g := w.g
  b := w.b
  t := w.t
  a := w.a
  pool c := decide (c = w.control)
  before := w.before
  after := w.after
  safe k h := w.safe k (of_decide_eq_true h).symm
  hg := hg
  hc := by simpa using hc

variable (C : Comparison D)

/-- The target arm is drawn from the original panel conditional on adoption at `g`. -/
def target : FinDist Ω := D.law.conditionalOn {i | D.cohort i = some C.g} C.hg

/-- The original law restricted to the eligible control pool. -/
def controls : FinDist Ω := D.law.conditionalOn {i | C.pool (D.cohort i) = true} C.hc

private theorem conditionalOn_congr (d : FinDist Ω) {e f : Set Ω}
    [ie : DecidablePred (· ∈ e)] [jf : DecidablePred (· ∈ f)]
    (he : 0 < d.probEvent e) (hf : 0 < d.probEvent f) (hef : e = f) :
    d.conditionalOn e he = d.conditionalOn f hf := by
  subst f
  have hd : ie = jf := Subsingleton.elim _ _
  cases hd
  rfl

/-- Selecting one cohort by its Boolean membership test gives the original cohort law. -/
theorem single_controls (w : Window)
    (hg : 0 < D.law.probEvent {i | D.cohort i = some w.g})
    (hc : 0 < D.law.probEvent {i | D.cohort i = w.control}) :
    (single (D := D) w hg hc).controls = D.law.conditionalOn {i | D.cohort i = w.control} hc := by
  unfold controls
  apply conditionalOn_congr
  ext i
  exact decide_eq_true_iff

/-- The within-unit long difference in observed outcomes. -/
def change : Ω → ℝ := D.observed C.t - D.observed C.b

/-- The same difference under never adopting. -/
def untreated : Ω → ℝ := D.potential none C.t - D.potential none C.b

/-- The group-time effect, averaging over the actual target cohort. -/
def att : ℝ := effect D (some C.g) C.hg C.t

variable (x : Ω → X)

/-- Mean change among controls at each value of the pre-treatment covariates. -/
def regression : X → ℝ := condMean C.controls x C.change

/-- Identification assumptions for this comparison. Parallel trends is required
only on target support. The observed calendar alone cannot establish these assumptions. -/
structure Valid : Prop where
  consistent : ∀ s, s = C.b ∨ s = C.t → ∀ i, D.observed s i = D.potential (D.cohort i) s i
  anticipation : ∀ s k i, D.cohort i = some k → s + C.a < k →
    D.potential (some k) s i = D.potential none s i
  overlap : Overlap (marginal C.target x) (marginal C.controls x)
  parallel : ∀ s, 0 < marginal C.target x s →
    condMean C.target x C.untreated s = condMean C.controls x C.untreated s

/-- Reweighting the control regression to the treated population recovers
the mean untreated change of that population. -/
theorem transport (h : C.Valid x) :
    (marginal C.target x).expect (C.regression x) = C.target.expect C.untreated := by
  have clean : C.regression x = condMean C.controls x C.untreated := by
    apply condMean_congr
    intro i hi
    have member : C.pool (D.cohort i) = true := by
      by_contra hn
      rw [controls, FinDist.conditionalOn_apply,
        FinDist.condProb_eq_zero_of_notMem _ _ hn] at hi
      exact lt_irrefl _ hi
    have obs (s : ℤ) (hs : s = C.b ∨ s = C.t) : D.observed s i = D.potential none s i := by
      rw [h.consistent s hs]
      cases hi' : D.cohort i with
      | none => rfl
      | some k =>
        rw [hi'] at member
        have hk := C.safe k member
        have hb := C.before
        have ht := C.after
        exact h.anticipation s k i hi' (by omega)
    simp only [change, untreated, Pi.sub_apply, obs C.b (.inl rfl), obs C.t (.inr rfl)]
  rw [clean, ← expect_condMean C.target x C.untreated,
    FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
  apply Finset.sum_congr rfl
  intro s hs
  rw [h.parallel s (Finset.mem_filter.mp hs).2]

/-- Regression adjustment identifies the ATT by averaging over target covariates. -/
theorem ra_eq_att (h : C.Valid x) :
    C.target.expect C.change - (marginal C.target x).expect (C.regression x) = C.att := by
  have base := effect_eq_zero D (some C.g) C.hg C.b
    (fun i hi ↦ h.anticipation _ _ _ hi C.before)
  rw [C.transport x h]
  change mean D (some C.g) C.hg (D.observed C.t - D.observed C.b) -
    mean D (some C.g) C.hg (D.potential none C.t - D.potential none C.b) = _
  rw [change_eq D _ C.hg _ _ h.consistent, base, sub_zero, add_sub_cancel_left]
  rfl

/-- Population score computed directly on panel units with fixed regression and
density-ratio functions. A zero regression and a unit ratio give raw DiD. -/
def adjusted (r ρ : X → ℝ) : ℝ :=
  C.target.expect (fun i ↦ C.change i - r (x i)) -
    C.controls.expect (fun i ↦ ρ (x i) * (C.change i - r (x i)))

omit [Fintype X] in
/-- Zero regression and a unit density ratio recover the two cohort means for any covariates. -/
theorem single_raw (w : Window)
    (hg : 0 < D.law.probEvent {i | D.cohort i = some w.g})
    (hc : 0 < D.law.probEvent {i | D.cohort i = w.control}) (cov : Ω → X) :
    (single (D := D) w hg hc).adjusted cov 0 1 =
      mean D (some w.g) hg (D.observed w.t - D.observed w.b) -
        mean D w.control hc (D.observed w.t - D.observed w.b) := by
  rw [adjusted, single_controls]
  simp only [Pi.zero_apply, Pi.one_apply, sub_zero, one_mul]
  rfl

/-- The exact discrepancy is the product of covariate imbalance and regression error,
summed across covariate values. -/
theorem adjusted_eq (h : C.Valid x) (r ρ : X → ℝ) :
    C.adjusted x r ρ = C.att +
      remainder (marginal C.target x) (marginal C.controls x) (C.regression x) r ρ := by
  have ht := weighted_residual C.target x C.change r (fun _ ↦ 1)
  simp only [one_mul] at ht
  rw [adjusted, ht, weighted_residual]
  change score (marginal C.target x) (marginal C.controls x)
      (condMean C.target x C.change) (C.regression x) r ρ = _
  rw [score_eq, ← C.ra_eq_att x h, ← expect_condMean C.target x C.change,
    ← regressionAdjustment_eq]

/-- The adjusted comparison identifies the ATT if every stratum has balanced weights or a
correct control regression. The choice may vary across strata. -/
theorem dr_eq_att_of_stratum (h : C.Valid x) (r ρ : X → ℝ)
    (correct : ∀ s, marginal C.controls x s * ρ s = marginal C.target x s ∨
      r s = C.regression x s) :
    C.adjusted x r ρ = C.att := by
  rw [C.adjusted_eq x h, remainder_zero_of_stratum _ _ _ _ _ correct, add_zero]

/-- A regression correct on positive control mass identifies the ATT for any weights.
By overlap, a stratum without controls also has zero target mass. -/
theorem dr_eq_att_of_regression_on_support (h : C.Valid x) (r ρ : X → ℝ)
    (correct : ∀ s, 0 < marginal C.controls x s → r s = C.regression x s) :
    C.adjusted x r ρ = C.att := by
  apply C.dr_eq_att_of_stratum x h
  intro s
  rcases eq_or_lt_of_le ((marginal C.controls x).nonneg s) with hs | hs
  · left
    change 0 = marginal C.controls x s at hs
    simpa only [← hs, zero_mul] using balance _ _ h.overlap s
  · exact .inr (correct s hs)

/-- A correct control regression or exact balance of the covariate masses suffices. -/
theorem dr_eq_att (h : C.Valid x) (r ρ : X → ℝ)
    (correct : r = C.regression x ∨
      ∀ s, marginal C.controls x s * ρ s = marginal C.target x s) :
    C.adjusted x r ρ = C.att := by
  apply C.dr_eq_att_of_stratum x h
  intro s
  exact correct.elim (fun hr ↦ .inr (congrFun hr s)) (fun hρ ↦ .inl (hρ s))

/-- Inverse weighting is the zero-regression case with the true covariate ratio. -/
theorem ipw_eq_att (h : C.Valid x) :
    C.adjusted x 0 (ratio (marginal C.target x) (marginal C.controls x)) = C.att :=
  C.dr_eq_att x h _ _ (.inr (balance _ _ h.overlap))

end Comparison

end MathEconLib.Examples.Econometrics.StaggeredDiD
