/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Probability.FinDist.ConfidenceCover
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confidence regions with a separate failure budget for each law

`ConfidenceCover` characterizes the regions whose average failure over two hypotheses is small. A
confidence region usually has to be reliable under each law separately. This file characterizes the
probabilities `x z` of returning both targets that are compatible with failure at most `α₁` under
`p` and at most `α₂` under `q`.

## Main results

* `separate_coverage_iff`: such a region exists exactly when, for every weight `l` in `[0, 1]`, the
  least weighted error `weightedError p q x l` is at most `l * α₁ + (1 - l) * α₂`.
* `separate_coverage_iff_breakpoints`: it suffices that the budgets are nonnegative and that the
  inequality holds at the weights `q z / (p z + q z)` with `0 < p z + q z`.
* `separate_coverage_width_iff_breakpoints`: with a budget on the mean width, feasibility is a
  finite system of linear inequalities in `x`.
* `separate_budget_example`: with equal budgets, the least common failure can be larger than the
  least average failure.
* `separate_width_example`: in the same example, separate budgets can require a larger mean width
  than an average budget.

## Implementation notes

The necessity of the criterion is the optimality of the Bayes classifier at each weight. The
sufficiency separates the compact convex set of attainable pairs of failure probabilities from the
pairs within the budgets. As a function of the weight, each summand of the least weighted error is
affine on both sides of its breakpoint, which gives the finite check.

The results are the finite two-hypothesis case of classical statistical decision theory. No novelty
is claimed.
-/

@[expose] public noncomputable section

open Set

namespace MathEconLib.Probability.FinDist.ConfidenceCover

variable {Z : Type*} [Fintype Z]

/-- Least error, weighted by `l` under `p` and by `1 - l` under `q`, among the regions that return
both targets with probability `x`. The value `l = 1 / 2` gives the average criterion. -/
def weightedError (p q : FinDist Z) (x : Z → unitInterval) (l : ℝ) : ℝ :=
  ∑ z, (1 - (x z : ℝ)) * min (l * p.pmf z) ((1 - l) * q.pmf z)

/-- At weight `1 / 2` the least weighted error is the least mean failure. -/
theorem weightedError_half (p q : FinDist Z) (x : Z → unitInterval) :
    weightedError p q x (1 / 2) = (1 - p.tv q) / 2 - coverGain p q x := by
  rw [← meanFailure_bayesRule_eq, ← sub_eq_zero, meanFailure_bayesRule_eq, ← sum_errorMass_eq_tv,
    coverGain, weightedError, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_min_of_nonneg _ _ (by norm_num), errorMass]
  ring

private theorem pmf_sum (d : FinDist (Fin 3)) : d.pmf 0 + d.pmf 1 = 1 - d.pmf 2 := by
  have h := d.sum_one
  rw [Fin.sum_univ_three] at h
  linarith

/-- No region has a smaller weighted error than the Bayes classifier at the same weight. -/
theorem weightedError_le (p q : FinDist Z) (D : Z → FinDist (Fin 3)) (l : ℝ) :
    weightedError p q (wideFraction D) l ≤ l * leftFailure p D + (1 - l) * rightFailure q D := by
  rw [leftFailure, rightFailure, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  change (1 - (D z).pmf 2) * _ ≤ _
  rw [← pmf_sum]
  nlinarith [mul_le_mul_of_nonneg_left (min_le_left (l * p.pmf z) ((1 - l) * q.pmf z))
      ((D z).nonneg 1),
    mul_le_mul_of_nonneg_left (min_le_right (l * p.pmf z) ((1 - l) * q.pmf z)) ((D z).nonneg 0)]

section RealFunctions

variable {p q w : Z → ℝ} {α₁ α₂ : ℝ}

/-- The criterion at weight `l` for real functions. Here `w` is the probability of a singleton. -/
private def Crit (p q w : Z → ℝ) (α₁ α₂ l : ℝ) : Prop :=
  ∑ z, w z * min (l * p z) ((1 - l) * q z) ≤ l * α₁ + (1 - l) * α₂

/-- The pair of failure probabilities when the first target is missed with probabilities `u`. -/
private def errs (p q w : Z → ℝ) (u : Z → ℝ) : ℝ × ℝ := (∑ z, p z * u z, ∑ z, q z * (w z - u z))

private theorem exists_of_crit (hw : ∀ z, 0 ≤ w z)
    (h : ∀ l, 0 ≤ l → l ≤ 1 → ∑ z, w z * min (l * p z) ((1 - l) * q z) ≤ l * α₁ + (1 - l) * α₂) :
    ∃ u ∈ Set.Icc 0 w, ∑ z, p z * u z ≤ α₁ ∧ ∑ z, q z * (w z - u z) ≤ α₂ := by
  by_contra hF
  let S : Set (ℝ × ℝ) := errs p q w '' Set.Icc 0 w
  have hcont : Continuous (errs p q w) := by unfold errs; fun_prop
  have hSc : IsCompact S := isCompact_Icc.image hcont
  have hSv : Convex ℝ S := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ a b ha hb hab
    refine ⟨a • u + b • u', convex_Icc 0 w hu hu' ha hb hab, ?_⟩
    ext
    · simp only [errs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    · simp only [errs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_add, Prod.smul_snd,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by linear_combination (-(q z * w z)) * hab
  have hdisj : Disjoint (Set.Iic (α₁, α₂)) S := by
    rw [Set.disjoint_left]
    rintro _ hle ⟨u, hu, rfl⟩
    exact hF ⟨u, hu, hle.1, hle.2⟩
  obtain ⟨f, s, t, hs, hst, ht⟩ :=
    geometric_hahn_banach_closed_compact
      (by rw [← Set.Iic_prod_Iic]; exact (convex_Iic α₁).prod (convex_Iic α₂))
      isClosed_Iic hSv hSc hdisj
  have hf (a b : ℝ) : f (a, b) = a * f (1, 0) + b * f (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  set c := f (1, 0)
  set d := f (0, 1)
  have key (a b : ℝ) (ha : a ≤ α₁) (hb : b ≤ α₂) : a * c + b * d < s := by
    rw [← hf]; exact hs _ ⟨ha, hb⟩
  have hc : 0 ≤ c := by
    by_contra hc
    push Not at hc
    have h1 := key (α₁ - (|s - (α₁ * c + α₂ * d)|) / (-c)) α₂
      (by have := div_nonneg (abs_nonneg (s - (α₁ * c + α₂ * d))) (neg_nonneg.mpr hc.le); linarith)
      le_rfl
    have h2 : |s - (α₁ * c + α₂ * d)| / (-c) * c = -|s - (α₁ * c + α₂ * d)| := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hc.ne]
    nlinarith [le_abs_self (s - (α₁ * c + α₂ * d))]
  have hd : 0 ≤ d := by
    by_contra hd
    push Not at hd
    have h1 := key α₁ (α₂ - (|s - (α₁ * c + α₂ * d)|) / (-d)) le_rfl
      (by have := div_nonneg (abs_nonneg (s - (α₁ * c + α₂ * d))) (neg_nonneg.mpr hd.le); linarith)
    have h2 : |s - (α₁ * c + α₂ * d)| / (-d) * d = -|s - (α₁ * c + α₂ * d)| := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hd.ne]
    nlinarith [le_abs_self (s - (α₁ * c + α₂ * d))]
  -- the Bayes choice minimizes the weighted error
  let u : Z → ℝ := fun z ↦ if c * p z ≤ d * q z then w z else 0
  have hu : u ∈ Set.Icc 0 w := by
    refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩ <;> by_cases hz : c * p z ≤ d * q z <;> simp [u, hz, hw z]
  have hbayes : (∑ z, p z * u z) * c + (∑ z, q z * (w z - u z)) * d =
      ∑ z, w z * min (c * p z) (d * q z) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : c * p z ≤ d * q z
    · simp only [u, ite_eq_left hz, min_eq_left hz]; ring
    · simp only [u, ite_eq_right hz, min_eq_right (not_le.mp hz).le]; ring
  have h1 := ht _ ⟨u, hu, rfl⟩
  have h2 := key α₁ α₂ le_rfl le_rfl
  simp only [errs] at h1
  rw [hf, hbayes] at h1
  have hcd : 0 < c + d := by
    rcases (add_nonneg hc hd).lt_or_eq with h | h
    · exact h
    · have hc0 : c = 0 := by linarith
      have hd0 : d = 0 := by linarith
      simp [hc0, hd0] at h1 h2
      linarith
  have h3 := h (c / (c + d)) (by positivity) ((div_le_one hcd).mpr (by linarith))
  have h4 : 1 - c / (c + d) = d / (c + d) := by field_simp; ring
  rw [h4] at h3
  have h5 : ∑ z, w z * min (c / (c + d) * p z) (d / (c + d) * q z) =
      (∑ z, w z * min (c * p z) (d * q z)) / (c + d) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, min_div_div_right hcd.le, mul_div_assoc]
  rw [h5, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hcd] at h3
  linarith

/-- Between two consecutive breakpoints the criterion is affine, so only the finitely many
breakpoints `q z / (p z + q z)`, `0`, and `1` need to be checked. -/
private theorem crit_of_breakpoints (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (h0 : Crit p q w α₁ α₂ 0) (h1 : Crit p q w α₁ α₂ 1)
    (hz : ∀ z, Crit p q w α₁ α₂ (q z / (p z + q z))) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Crit p q w α₁ α₂ l := by
  classical
  let F : Finset ℝ := insert 0 (insert 1 (Finset.univ.image fun z ↦ q z / (p z + q z)))
  have hF : ∀ m ∈ F, Crit p q w α₁ α₂ m := by
    intro m hm
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with rfl | rfl | ⟨z, rfl⟩
    exacts [h0, h1, hz z]
  obtain ⟨a, ha, hamax⟩ := (F.filter (· ≤ l)).exists_max_image id ⟨0, by simp [F, hl0]⟩
  obtain ⟨b, hb, hbmin⟩ := (F.filter (l ≤ ·)).exists_min_image id ⟨1, by simp [F, hl1]⟩
  simp only [Finset.mem_filter, id] at ha hb hamax hbmin
  obtain ⟨s, t, hs, ht, hst, hcomb⟩ : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ s * a + t * b = l := by
    have : l ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.2.trans hb.2)]; exact ⟨ha.2, hb.2⟩
    simpa [segment] using this
  have haff (z : Z) : min (l * p z) ((1 - l) * q z) =
      s * min (a * p z) ((1 - a) * q z) + t * min (b * p z) ((1 - b) * q z) := by
    rcases (add_nonneg (hp z) (hq z)).eq_or_lt with h | h
    · have h1 : p z = 0 := by linarith [hp z, hq z]
      have h2 : q z = 0 := by linarith [hp z, hq z]
      simp [h1, h2]
    have hmem : q z / (p z + q z) ∈ F := by simp [F]
    have hside (m : ℝ) : (1 - m) * q z ≤ m * p z ↔ q z / (p z + q z) ≤ m := by
      rw [div_le_iff₀ h]; constructor <;> intro <;> nlinarith
    have hside' (m : ℝ) : m * p z ≤ (1 - m) * q z ↔ m ≤ q z / (p z + q z) := by
      rw [le_div_iff₀ h]; constructor <;> intro <;> nlinarith
    rcases le_total (q z / (p z + q z)) l with hl | hl
    · have h1 := hamax _ ⟨hmem, hl⟩
      rw [min_eq_right ((hside l).mpr hl), min_eq_right ((hside a).mpr h1),
        min_eq_right ((hside b).mpr (h1.trans (ha.2.trans hb.2))), ← hcomb]
      linear_combination (-(q z)) * hst
    · have h1 := hbmin _ ⟨hmem, hl⟩
      rw [min_eq_left ((hside' l).mpr hl), min_eq_left ((hside' b).mpr h1),
        min_eq_left ((hside' a).mpr ((ha.2.trans hb.2).trans h1)), ← hcomb]
      ring
  have hA := mul_le_mul_of_nonneg_left (hF a ha.1) hs
  have hB := mul_le_mul_of_nonneg_left (hF b hb.1) ht
  unfold Crit
  calc _ = s * (∑ z, w z * min (a * p z) ((1 - a) * q z)) +
        t * ∑ z, w z * min (b * p z) ((1 - b) * q z) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [haff z]; ring
    _ ≤ _ := add_le_add hA hB
    _ = _ := by rw [← hcomb]; linear_combination α₂ * hst

end RealFunctions

/-- A region that returns both targets with probability `x` and fails with probability at most `α₁`
under `p` and at most `α₂` under `q` exists exactly when the least weighted error is within the
weighted budget at every weight. -/
theorem separate_coverage_iff (p q : FinDist Z) (x : Z → unitInterval) (α₁ α₂ : ℝ) :
    (∃ D : Z → FinDist (Fin 3), wideFraction D = x ∧ leftFailure p D ≤ α₁ ∧
        rightFailure q D ≤ α₂) ↔
      ∀ l ∈ Icc (0 : ℝ) 1, weightedError p q x l ≤ l * α₁ + (1 - l) * α₂ := by
  constructor
  · rintro ⟨D, rfl, h₁, h₂⟩ l ⟨h0, h1⟩
    exact (weightedError_le p q D l).trans (add_le_add (mul_le_mul_of_nonneg_left h₁ h0)
      (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h1)))
  · intro h
    obtain ⟨u, hu, h₁, h₂⟩ := exists_of_crit (p := p.pmf) (q := q.pmf)
      (w := fun z ↦ 1 - (x z : ℝ)) (fun z ↦ sub_nonneg.mpr (x z).2.2) fun l h0 h1 ↦ h l ⟨h0, h1⟩
    let D (z : Z) : FinDist (Fin 3) :=
      ⟨![1 - (x z : ℝ) - u z, u z, x z],
        by simpa [Fin.forall_fin_succ] using ⟨hu.2 z, hu.1 z, (x z).2.1⟩,
        by simp [Fin.sum_univ_three]⟩
    exact ⟨D, funext fun z ↦ Subtype.ext rfl, h₁, h₂⟩

/-- Only finitely many weights need to be checked: the two endpoints, which say that the budgets are
nonnegative, and the weight at which each observation of positive probability is a tie. -/
theorem separate_coverage_iff_breakpoints (p q : FinDist Z) (x : Z → unitInterval) (α₁ α₂ : ℝ) :
    (∃ D : Z → FinDist (Fin 3), wideFraction D = x ∧ leftFailure p D ≤ α₁ ∧
        rightFailure q D ≤ α₂) ↔
      0 ≤ α₁ ∧ 0 ≤ α₂ ∧ ∀ z, 0 < p.pmf z + q.pmf z →
        weightedError p q x (q.pmf z / (p.pmf z + q.pmf z)) ≤
          q.pmf z / (p.pmf z + q.pmf z) * α₁ + (1 - q.pmf z / (p.pmf z + q.pmf z)) * α₂ := by
  rw [separate_coverage_iff]
  have e0 : weightedError p q x 0 = 0 := by simp [weightedError]
  have e1 : weightedError p q x 1 = 0 := by simp [weightedError]
  constructor
  · intro h
    refine ⟨by simpa [e1] using h 1 (by simp), by simpa [e0] using h 0 (by simp), fun z hz ↦
      h _ ⟨div_nonneg (q.nonneg z) hz.le, (div_le_one hz).mpr ?_⟩⟩
    linarith [p.nonneg z]
  · rintro ⟨h₁, h₂, h⟩ l ⟨h0, h1⟩
    have c0 : Crit p.pmf q.pmf (fun z ↦ 1 - (x z : ℝ)) α₁ α₂ 0 :=
      show weightedError p q x 0 ≤ 0 * α₁ + (1 - 0) * α₂ by simpa [e0]
    have c1 : Crit p.pmf q.pmf (fun z ↦ 1 - (x z : ℝ)) α₁ α₂ 1 :=
      show weightedError p q x 1 ≤ 1 * α₁ + (1 - 1) * α₂ by simpa [e1]
    refine crit_of_breakpoints p.nonneg q.nonneg c0 c1 (fun z ↦ ?_) h0 h1
    rcases (add_nonneg (p.nonneg z) (q.nonneg z)).eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact c0
    · exact h z hz

/-- With a budget `K` on the mean width as well, feasibility is a finite system of linear
inequalities in the probabilities `x` of returning both targets. -/
theorem separate_coverage_width_iff_breakpoints (p q : FinDist Z) (α₁ α₂ K : ℝ) :
    (∃ D : Z → FinDist (Fin 3), leftFailure p D ≤ α₁ ∧ rightFailure q D ≤ α₂ ∧
        wideCost p q (wideFraction D) ≤ K) ↔
      ∃ x : Z → unitInterval, (0 ≤ α₁ ∧ 0 ≤ α₂ ∧ ∀ z, 0 < p.pmf z + q.pmf z →
        weightedError p q x (q.pmf z / (p.pmf z + q.pmf z)) ≤
          q.pmf z / (p.pmf z + q.pmf z) * α₁ + (1 - q.pmf z / (p.pmf z + q.pmf z)) * α₂) ∧
        wideCost p q x ≤ K := by
  simp only [← separate_coverage_iff_breakpoints]
  constructor
  · rintro ⟨D, h₁, h₂, hK⟩
    exact ⟨_, ⟨D, rfl, h₁, h₂⟩, hK⟩
  · rintro ⟨_, ⟨D, rfl, h₁, h₂⟩, hK⟩
    exact ⟨D, h₁, h₂, hK⟩

section Examples

/-- The first law of the example puts all mass on the first outcome. -/
def pC : FinDist (Fin 2) := FinDist.pure 0

/-- The second law of the example puts equal mass on both outcomes. -/
def qC : FinDist (Fin 2) :=
  ⟨![1 / 2, 1 / 2], by norm_num [Fin.forall_fin_two], by norm_num [Fin.sum_univ_two]⟩

private theorem qC_apply (z : Fin 2) : qC z = 1 / 2 := by
  fin_cases z <;> rfl

/-- Suppose the region never contains both targets. The least failure probability that can be
guaranteed under each law is `1 / 3`, but the least average failure is `1 / 4`. The average
criterion is therefore too optimistic even when the two budgets are equal. -/
theorem separate_budget_example (α : ℝ) :
    ((∃ D : Fin 2 → FinDist (Fin 3), wideFraction D = 0 ∧ leftFailure pC D ≤ α ∧
        rightFailure qC D ≤ α) ↔ 1 / 3 ≤ α) ∧
    ((∃ D : Fin 2 → FinDist (Fin 3), wideFraction D = 0 ∧ meanFailure pC qC D ≤ α) ↔
      1 / 4 ≤ α) := by
  have hm : meanFailure pC qC (bayesRule pC qC 0) = 1 / 4 := by
    rw [meanFailure_bayesRule_eq, ← weightedError_half]
    norm_num [weightedError, pC, qC_apply, FinDist.pure_pmf, Fin.sum_univ_two]
  constructor
  · rw [separate_coverage_iff_breakpoints]
    norm_num [weightedError, pC, qC_apply, FinDist.pure_pmf, Fin.sum_univ_two, Fin.forall_fin_two]
    constructor
    · rintro ⟨h0, h1⟩
      linarith
    · intro h
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · constructor
    · rintro ⟨D, hD, h⟩
      have h' := meanFailure_ge_cover pC qC D
      rw [hD, ← meanFailure_bayesRule_eq, hm] at h'
      exact h'.trans h
    · exact fun h ↦ ⟨_, bayesRule_wideFraction pC qC 0, hm.le.trans h⟩

private theorem wideCost_example (x : Fin 2 → unitInterval) :
    wideCost pC qC x = 3 / 4 * (x 0 : ℝ) + 1 / 4 * (x 1 : ℝ) := by
  norm_num [wideCost, obsMass, pC, qC_apply, FinDist.pure_pmf, Fin.sum_univ_two]

/-- The profile that returns both targets with probability `max 0 (1 - r)` at the shared outcome and
never at the revealing one. -/
private def profile (r : ℝ) (hr : 0 ≤ r) : Fin 2 → unitInterval :=
  ![⟨max 0 (1 - r), le_max_left _ _, max_le zero_le_one (by linarith)⟩, 0]

/-- In the same example, the least mean width with failure at most `α` under each law is
`3 / 4 * max 0 (1 - 3 * α)`. With average failure at most `α` it is `3 / 4 * max 0 (1 - 4 * α)`. -/
theorem separate_width_example {α : ℝ} (hα : 0 ≤ α) :
    IsLeast {c : ℝ | ∃ D : Fin 2 → FinDist (Fin 3), leftFailure pC D ≤ α ∧
      rightFailure qC D ≤ α ∧ wideCost pC qC (wideFraction D) = c}
      (3 / 4 * max 0 (1 - 3 * α)) ∧
    IsLeast {c : ℝ | ∃ D : Fin 2 → FinDist (Fin 3), meanFailure pC qC D ≤ α ∧
      wideCost pC qC (wideFraction D) = c} (3 / 4 * max 0 (1 - 4 * α)) := by
  have hsep (x : Fin 2 → unitInterval) :
      (∃ D : Fin 2 → FinDist (Fin 3), wideFraction D = x ∧ leftFailure pC D ≤ α ∧
        rightFailure qC D ≤ α) ↔ 1 - 3 * α ≤ (x 0 : ℝ) := by
    rw [separate_coverage_iff_breakpoints]
    norm_num [weightedError, pC, qC_apply, FinDist.pure_pmf, Fin.sum_univ_two, Fin.forall_fin_two]
    constructor
    · rintro ⟨-, h, -⟩
      linarith
    · intro h
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hmean (x : Fin 2 → unitInterval) :
      meanFailure pC qC (bayesRule pC qC x) = (1 - (x 0 : ℝ)) / 4 := by
    rw [meanFailure_bayesRule_eq, ← weightedError_half]
    norm_num [weightedError, pC, qC_apply, FinDist.pure_pmf, Fin.sum_univ_two]
    ring
  have hlow (x : Fin 2 → unitInterval) {r : ℝ} (h : r ≤ (x 0 : ℝ)) :
      3 / 4 * max 0 r ≤ wideCost pC qC x := by
    rw [wideCost_example]
    linarith [max_le (x 0).2.1 h, (x 1).2.1]
  have hprof (r : ℝ) (hr : 0 ≤ r) : wideCost pC qC (profile r hr) = 3 / 4 * max 0 (1 - r) := by
    simp [wideCost_example, profile]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨D, hD, h₁, h₂⟩ := (hsep (profile (3 * α) (by positivity))).mpr (le_max_right _ _)
    exact ⟨D, h₁, h₂, by rw [hD, hprof]⟩
  · rintro _ ⟨D, h₁, h₂, rfl⟩
    exact hlow _ ((hsep _).mp ⟨D, rfl, h₁, h₂⟩)
  · refine ⟨bayesRule pC qC (profile (4 * α) (by positivity)), ?_, by
      rw [bayesRule_wideFraction, hprof]⟩
    rw [hmean]
    linarith [show 1 - 4 * α ≤ (profile (4 * α) (by positivity) 0 : ℝ) from le_max_right _ _]
  · rintro _ ⟨D, h, rfl⟩
    have h' := meanFailure_ge_cover pC qC D
    rw [← meanFailure_bayesRule_eq, hmean] at h'
    exact hlow _ (by linarith)

end Examples

end MathEconLib.Probability.FinDist.ConfidenceCover
