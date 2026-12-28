/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appending one point to a tilted law: the variance update identity

For nonnegative weights `w` on a finite type and a payoff `y`, write `S`, `μ`, `v` for the total
mass, the weighted mean and the weighted variance of `y`. Append one more point at location `c`
with weight `a ≥ 0`, and let `p = a / (S + a)` be its share of the new mass. Then

* `wVar_add` (two-component mixture, the law of total variance):
  `Var(w₁ + w₂) = (S₁/S) Var(w₁) + (S₂/S) Var(w₂) + (S₁ S₂ / S²) (μ₁ - μ₂)²`;
* `wVar_append`: the new variance is `(1 - p) v + p (1 - p) (μ - c)²`;
* `wVar_append_sub_wVar` (**variance update identity**): the change is
  `p ((1 - p) (μ - c)² - v)`;
* `wVar_append_sub_wVar_numerator`: cleared of denominators,
  `S² (S + a)² · (change) = a ((2S + a) A² - S (S + a) B)`, where
  `A = Σ w (y - c)` and `B = Σ w (y - c)²`.

Now tilt every weight by `exp (t y)` (and the new one by `exp (t c)`). The log-partition function
`t ↦ log Σ w exp (t y)` is the cumulant generating function of `y`: its first derivative is the
tilted mean and its second derivative the tilted variance (`hasDerivAt_logPart`,
`hasDerivAt_tiltMean`). Hence for the log-partition ratio
`appendLogRatio t = log (Z_new(t) / Z_old(t))`:

* `hasDerivAt_appendLogRatio`, `hasDerivAt_appendLogSlope`: its curvature is the difference of the
  two tilted variances, which by the update identity is `p_t ((1 - p_t)(μ_t - c)² - v_t)`;
* `convexOn_appendLogRatio_iff`: the ratio is convex on `ℝ` exactly when appending the point never
  lowers the tilted variance, and `convexOn_appendLogRatio_iff_numerator` says the same through the
  sign of the cleared numerator at every tilt.

**Falsifier** (`not_convexOn_appendLogRatio_example`): convexity is not automatic. With unit weights
on `0, 10` and a new unit point at `11`, the variance drops from `25` to `74/3`, so the log ratio
has curvature `-1/3` at `t = 0` and is not convex. Monotonicity of the variance under appending is
therefore a property of the particular family, never of arbitrary laws.

The calculus facts are the classical convexity of the log-partition (cumulant generating) function,
whose second derivative is the variance under the exponential tilt; the mixture formula is the law
of total variance. The append-one-point form with the numerator `(1 + 2S) A² - S (1 + S) B`
(`a = 1`), the sharp `0, 10, 11` counterexample, and its use for ratios of power sums
`Σ_{k ≤ n+1} k^x / Σ_{k ≤ n} k^x` (unit weights, `y_k = log k`, `c = log (n + 1)`) are from
V. Hornung, *Log-convexity of ratios of power sums*,
https://github.com/muhuuh/power-sum-ratios-lean (commit `ef5e9a6`, Apache-2.0). This file restates
the identity for arbitrary finite weights and locations, with no claim about power sums.
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.TiltedVariance

variable {ι : Type*} [Fintype ι]

/-! ### Weighted moments -/

/-- Total mass `Σ w`. -/
def wMass (w : ι → ℝ) : ℝ := ∑ i, w i

/-- First moment sum `Σ w y`. -/
def wMoment1 (w y : ι → ℝ) : ℝ := ∑ i, w i * y i

/-- Second moment sum `Σ w y²`. -/
def wMoment2 (w y : ι → ℝ) : ℝ := ∑ i, w i * y i ^ 2

/-- Weighted mean `Σ w y / Σ w`. -/
noncomputable def wMean (w y : ι → ℝ) : ℝ := wMoment1 w y / wMass w

/-- Weighted variance `Σ w y² / Σ w - (Σ w y / Σ w)²`. -/
noncomputable def wVar (w y : ι → ℝ) : ℝ := wMoment2 w y / wMass w - wMean w y ^ 2

lemma wMass_add (w₁ w₂ : ι → ℝ) : wMass (w₁ + w₂) = wMass w₁ + wMass w₂ := by
  simp [wMass, Finset.sum_add_distrib]

lemma wMoment1_add (w₁ w₂ y : ι → ℝ) :
    wMoment1 (w₁ + w₂) y = wMoment1 w₁ y + wMoment1 w₂ y := by
  simp [wMoment1, add_mul, Finset.sum_add_distrib]

lemma wMoment2_add (w₁ w₂ y : ι → ℝ) :
    wMoment2 (w₁ + w₂) y = wMoment2 w₁ y + wMoment2 w₂ y := by
  simp [wMoment2, add_mul, Finset.sum_add_distrib]

/-- **Two-component mixture (law of total variance).** -/
theorem wVar_add (w₁ w₂ y : ι → ℝ) (h₁ : wMass w₁ ≠ 0) (h₂ : wMass w₂ ≠ 0)
    (h : wMass w₁ + wMass w₂ ≠ 0) :
    wVar (w₁ + w₂) y =
      wMass w₁ / (wMass w₁ + wMass w₂) * wVar w₁ y +
        wMass w₂ / (wMass w₁ + wMass w₂) * wVar w₂ y +
          wMass w₁ * wMass w₂ / (wMass w₁ + wMass w₂) ^ 2 * (wMean w₁ y - wMean w₂ y) ^ 2 := by
  simp only [wVar, wMean, wMass_add, wMoment1_add, wMoment2_add]
  field_simp
  ring

/-! ### Appending one point -/

/-- Weights with one extra point of weight `a` (the `none` slot). -/
def appendW (w : ι → ℝ) (a : ℝ) : Option ι → ℝ := fun o ↦ o.elim a w

/-- Payoff with one extra point at location `c` (the `none` slot). -/
def appendY (y : ι → ℝ) (c : ℝ) : Option ι → ℝ := fun o ↦ o.elim c y

/-- Share `a / (S + a)` of the appended point in the new mass. -/
noncomputable def appendShare (w : ι → ℝ) (a : ℝ) : ℝ := a / (wMass w + a)

lemma wMass_append (w : ι → ℝ) (a : ℝ) : wMass (appendW w a) = wMass w + a := by
  simp [wMass, appendW, Fintype.sum_option, add_comm]

lemma wMoment1_append (w y : ι → ℝ) (a c : ℝ) :
    wMoment1 (appendW w a) (appendY y c) = wMoment1 w y + a * c := by
  simp [wMoment1, appendW, appendY, Fintype.sum_option, add_comm]

lemma wMoment2_append (w y : ι → ℝ) (a c : ℝ) :
    wMoment2 (appendW w a) (appendY y c) = wMoment2 w y + a * c ^ 2 := by
  simp [wMoment2, appendW, appendY, Fintype.sum_option, add_comm]

/-- **Variance after appending a point.** With `p = a / (S + a)`,
`Var_new = (1 - p) v + p (1 - p) (μ - c)²`. -/
theorem wVar_append (w y : ι → ℝ) (a c : ℝ) (hS : wMass w ≠ 0) (hSa : wMass w + a ≠ 0) :
    wVar (appendW w a) (appendY y c) =
      (1 - appendShare w a) * wVar w y +
        appendShare w a * (1 - appendShare w a) * (wMean w y - c) ^ 2 := by
  simp only [wVar, wMean, appendShare, wMass_append, wMoment1_append, wMoment2_append]
  field_simp
  ring

/-- **Variance update identity.** Appending a point at `c` with share `p` changes the variance by
`p ((1 - p) (μ - c)² - v)`. -/
theorem wVar_append_sub_wVar (w y : ι → ℝ) (a c : ℝ) (hS : wMass w ≠ 0)
    (hSa : wMass w + a ≠ 0) :
    wVar (appendW w a) (appendY y c) - wVar w y =
      appendShare w a * ((1 - appendShare w a) * (wMean w y - c) ^ 2 - wVar w y) := by
  rw [wVar_append w y a c hS hSa]
  ring

/-- **Cleared numerator of the update.** With `A = Σ w (y - c)` and `B = Σ w (y - c)²`,
`S² (S + a)² (Var_new - Var_old) = a ((2S + a) A² - S (S + a) B)`. For `a = 1` the bracket is
`(1 + 2S) A² - S (1 + S) B`. -/
theorem wVar_append_sub_wVar_numerator (w y : ι → ℝ) (a c : ℝ) (hS : wMass w ≠ 0)
    (hSa : wMass w + a ≠ 0) :
    wMass w ^ 2 * (wMass w + a) ^ 2 * (wVar (appendW w a) (appendY y c) - wVar w y) =
      a * ((2 * wMass w + a) * (∑ i, w i * (y i - c)) ^ 2 -
        wMass w * (wMass w + a) * ∑ i, w i * (y i - c) ^ 2) := by
  have hA : ∑ i, w i * (y i - c) = wMoment1 w y - c * wMass w := by
    simp only [wMoment1, wMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hB : ∑ i, w i * (y i - c) ^ 2 =
      wMoment2 w y - 2 * c * wMoment1 w y + c ^ 2 * wMass w := by
    simp only [wMoment1, wMoment2, wMass, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hA, hB]
  simp only [wVar, wMean, wMass_append, wMoment1_append, wMoment2_append]
  field_simp
  ring

/-- Appending raises the variance exactly when `v ≤ (1 - p) (μ - c)²` (for a positive share). -/
theorem wVar_le_wVar_append_iff (w y : ι → ℝ) (a c : ℝ) (hS : wMass w ≠ 0)
    (hSa : wMass w + a ≠ 0) (hp : 0 < appendShare w a) :
    wVar w y ≤ wVar (appendW w a) (appendY y c) ↔
      wVar w y ≤ (1 - appendShare w a) * (wMean w y - c) ^ 2 := by
  have h := wVar_append_sub_wVar w y a c hS hSa
  constructor
  · intro hle
    have h0 : 0 ≤ appendShare w a * ((1 - appendShare w a) * (wMean w y - c) ^ 2 - wVar w y) := by
      linarith
    have := nonneg_of_mul_nonneg_right (by linarith [h0] : 0 ≤ appendShare w a *
      ((1 - appendShare w a) * (wMean w y - c) ^ 2 - wVar w y)) hp
    linarith
  · intro hle
    have : 0 ≤ appendShare w a * ((1 - appendShare w a) * (wMean w y - c) ^ 2 - wVar w y) :=
      mul_nonneg hp.le (by linarith)
    linarith

/-! ### Exponential tilt and the log-partition function -/

/-- Tilted weights `w · exp (t y)`. -/
noncomputable def tiltW (w y : ι → ℝ) (t : ℝ) : ι → ℝ := fun i ↦ w i * Real.exp (t * y i)

/-- Log-partition (cumulant generating) function `t ↦ log Σ w exp (t y)`. -/
noncomputable def logPart (w y : ι → ℝ) (t : ℝ) : ℝ := Real.log (wMass (tiltW w y t))

lemma wMass_tiltW_pos {w : ι → ℝ} (y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hS : 0 < wMass w) (t : ℝ) :
    0 < wMass (tiltW w y t) := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have : wMass w ≤ 0 := Finset.sum_nonpos fun i _ ↦ hcon i
    linarith
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (Real.exp_pos _)⟩

lemma hasDerivAt_wMass_tiltW (w y : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ wMass (tiltW w y s)) (wMoment1 (tiltW w y t) y) t := by
  have h := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    (((hasDerivAt_id t).mul_const (y i)).exp).const_mul (w i)
  convert h using 1
  · funext s
    simp [wMass, tiltW, Finset.sum_apply]
  · simp only [wMoment1, tiltW, id]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma hasDerivAt_wMoment1_tiltW (w y : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ wMoment1 (tiltW w y s) y) (wMoment2 (tiltW w y t) y) t := by
  have h := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    ((((hasDerivAt_id t).mul_const (y i)).exp).const_mul (w i)).mul_const (y i)
  convert h using 1
  · funext s
    simp [wMoment1, tiltW, Finset.sum_apply]
  · simp only [wMoment2, tiltW, id]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The derivative of the log-partition function is the tilted mean. -/
theorem hasDerivAt_logPart {w : ι → ℝ} (y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hS : 0 < wMass w)
    (t : ℝ) : HasDerivAt (logPart w y) (wMean (tiltW w y t) y) t :=
  (hasDerivAt_wMass_tiltW w y t).log (wMass_tiltW_pos y hw hS t).ne'

/-- The derivative of the tilted mean is the tilted variance. -/
theorem hasDerivAt_tiltMean {w : ι → ℝ} (y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hS : 0 < wMass w)
    (t : ℝ) : HasDerivAt (fun s ↦ wMean (tiltW w y s) y) (wVar (tiltW w y t) y) t := by
  have hZ := (wMass_tiltW_pos y hw hS t).ne'
  have h := (hasDerivAt_wMoment1_tiltW w y t).div (hasDerivAt_wMass_tiltW w y t) hZ
  have heq : (fun s ↦ wMean (tiltW w y s) y) =
      (fun s ↦ wMoment1 (tiltW w y s) y) / fun s ↦ wMass (tiltW w y s) := rfl
  rw [heq]
  convert h using 1
  simp only [wVar, wMean]
  field_simp

/-! ### The log-partition ratio after appending a point -/

/-- `log (Z_new(t) / Z_old(t))`, where `Z_new` carries the appended point. -/
noncomputable def appendLogRatio (w y : ι → ℝ) (a c t : ℝ) : ℝ :=
  Real.log (wMass (tiltW (appendW w a) (appendY y c) t) / wMass (tiltW w y t))

/-- Its slope: the new tilted mean minus the old one. -/
noncomputable def appendLogSlope (w y : ι → ℝ) (a c t : ℝ) : ℝ :=
  wMean (tiltW (appendW w a) (appendY y c) t) (appendY y c) - wMean (tiltW w y t) y

/-- Its curvature: the new tilted variance minus the old one. -/
noncomputable def appendCurvature (w y : ι → ℝ) (a c t : ℝ) : ℝ :=
  wVar (tiltW (appendW w a) (appendY y c) t) (appendY y c) - wVar (tiltW w y t) y

omit [Fintype ι] in
lemma tiltW_append (w y : ι → ℝ) (a c t : ℝ) :
    tiltW (appendW w a) (appendY y c) t = appendW (tiltW w y t) (a * Real.exp (t * c)) := by
  funext o
  cases o <;> rfl

omit [Fintype ι] in
lemma appendW_nonneg {w : ι → ℝ} {a : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 0 ≤ a) :
    ∀ o, 0 ≤ appendW w a o := by
  intro o
  cases o
  · exact ha
  · exact hw _

lemma wMass_appendW_pos {w : ι → ℝ} {a : ℝ} (hS : 0 < wMass w) (ha : 0 ≤ a) :
    0 < wMass (appendW w a) := by
  rw [wMass_append]
  linarith

lemma appendLogRatio_eq {w : ι → ℝ} (y : ι → ℝ) {a : ℝ} (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < wMass w) (ha : 0 ≤ a) (t : ℝ) :
    appendLogRatio w y a c t = logPart (appendW w a) (appendY y c) t - logPart w y t :=
  Real.log_div (wMass_tiltW_pos _ (appendW_nonneg hw ha) (wMass_appendW_pos hS ha) t).ne'
    (wMass_tiltW_pos y hw hS t).ne'

/-- The slope of the log-partition ratio is the difference of tilted means. -/
theorem hasDerivAt_appendLogRatio {w : ι → ℝ} (y : ι → ℝ) {a : ℝ} (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < wMass w) (ha : 0 ≤ a) (t : ℝ) :
    HasDerivAt (appendLogRatio w y a c) (appendLogSlope w y a c t) t := by
  have h := (hasDerivAt_logPart (appendY y c) (appendW_nonneg hw ha)
    (wMass_appendW_pos hS ha) t).sub (hasDerivAt_logPart y hw hS t)
  convert h using 1
  · funext s
    exact appendLogRatio_eq y c hw hS ha s
  · rfl

/-- The curvature of the log-partition ratio is the difference of tilted variances. -/
theorem hasDerivAt_appendLogSlope {w : ι → ℝ} (y : ι → ℝ) {a : ℝ} (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < wMass w) (ha : 0 ≤ a) (t : ℝ) :
    HasDerivAt (appendLogSlope w y a c) (appendCurvature w y a c t) t :=
  (hasDerivAt_tiltMean (appendY y c) (appendW_nonneg hw ha) (wMass_appendW_pos hS ha) t).sub
    (hasDerivAt_tiltMean y hw hS t)

/-- **Curvature as a variance update.** With the tilted share `p_t = a e^{tc} / Z_new(t)`,
the curvature of the log-partition ratio is `p_t ((1 - p_t)(μ_t - c)² - v_t)`. -/
theorem appendCurvature_eq {w : ι → ℝ} (y : ι → ℝ) {a : ℝ} (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < wMass w) (ha : 0 ≤ a) (t : ℝ) :
    appendCurvature w y a c t =
      appendShare (tiltW w y t) (a * Real.exp (t * c)) *
        ((1 - appendShare (tiltW w y t) (a * Real.exp (t * c))) *
            (wMean (tiltW w y t) y - c) ^ 2 - wVar (tiltW w y t) y) := by
  have hZ := wMass_tiltW_pos y hw hS t
  have hZa : wMass (tiltW w y t) + a * Real.exp (t * c) ≠ 0 := by
    have := mul_nonneg ha (Real.exp_pos (t * c)).le
    linarith
  rw [appendCurvature, tiltW_append]
  exact wVar_append_sub_wVar _ _ _ _ hZ.ne' hZa

lemma deriv_appendLogRatio {w : ι → ℝ} (y : ι → ℝ) {a : ℝ} (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < wMass w) (ha : 0 ≤ a) :
    deriv (appendLogRatio w y a c) = appendLogSlope w y a c :=
  funext fun t ↦ (hasDerivAt_appendLogRatio y c hw hS ha t).deriv

/-- **Exact convexity criterion.** The log-partition ratio is convex on `ℝ` if and only if
appending the point never lowers the tilted variance. -/
theorem convexOn_appendLogRatio_iff {w : ι → ℝ} (y : ι → ℝ) {a : ℝ} (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < wMass w) (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (appendLogRatio w y a c) ↔ ∀ t, 0 ≤ appendCurvature w y a c t := by
  have hd := deriv_appendLogRatio y c hw hS ha
  constructor
  · intro hconv t
    have hmono : MonotoneOn (deriv (appendLogRatio w y a c)) Set.univ :=
      hconv.monotoneOn_deriv fun s _ ↦ (hasDerivAt_appendLogRatio y c hw hS ha s).differentiableAt
    rw [hd] at hmono
    exact (hasDerivAt_appendLogSlope y c hw hS ha t).nonneg_of_monotone
      (fun s u hsu ↦ hmono (Set.mem_univ s) (Set.mem_univ u) hsu)
  · intro hcurv
    refine convexOn_univ_of_deriv2_nonneg
      (fun t ↦ (hasDerivAt_appendLogRatio y c hw hS ha t).differentiableAt) ?_ ?_
    · rw [hd]
      exact fun t ↦ (hasDerivAt_appendLogSlope y c hw hS ha t).differentiableAt
    · intro t
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      rw [hd, (hasDerivAt_appendLogSlope y c hw hS ha t).deriv]
      exact hcurv t

/-- The convexity criterion through the cleared numerator: the ratio is convex exactly when
`(2 S_t + a_t) A_t² - S_t (S_t + a_t) B_t ≥ 0` at every tilt, where `S_t`, `A_t`, `B_t` are the
tilted mass and the tilted first and second moments of `y - c`, and `a_t = a e^{tc} > 0`. -/
theorem convexOn_appendLogRatio_iff_numerator {w : ι → ℝ} (y : ι → ℝ) {a : ℝ} (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hS : 0 < wMass w) (ha : 0 < a) :
    ConvexOn ℝ Set.univ (appendLogRatio w y a c) ↔
      ∀ t, 0 ≤ (2 * wMass (tiltW w y t) + a * Real.exp (t * c)) *
          (∑ i, tiltW w y t i * (y i - c)) ^ 2 -
        wMass (tiltW w y t) * (wMass (tiltW w y t) + a * Real.exp (t * c)) *
          ∑ i, tiltW w y t i * (y i - c) ^ 2 := by
  rw [convexOn_appendLogRatio_iff y c hw hS ha.le]
  refine forall_congr' fun t ↦ ?_
  have hZ := wMass_tiltW_pos y hw hS t
  have hat : 0 < a * Real.exp (t * c) := mul_pos ha (Real.exp_pos _)
  have hZa : 0 < wMass (tiltW w y t) + a * Real.exp (t * c) := by linarith
  have hnum := wVar_append_sub_wVar_numerator (tiltW w y t) y (a * Real.exp (t * c)) c
    hZ.ne' hZa.ne'
  rw [← tiltW_append] at hnum
  rw [appendCurvature]
  have hD : 0 < wMass (tiltW w y t) ^ 2 * (wMass (tiltW w y t) + a * Real.exp (t * c)) ^ 2 := by
    positivity
  constructor
  · intro h
    have h1 := mul_nonneg hD.le h
    rw [hnum] at h1
    exact nonneg_of_mul_nonneg_right (by linarith) hat
  · intro h
    have h1 : 0 ≤ wMass (tiltW w y t) ^ 2 * (wMass (tiltW w y t) + a * Real.exp (t * c)) ^ 2 *
        (wVar (tiltW (appendW w a) (appendY y c) t) (appendY y c) - wVar (tiltW w y t) y) := by
      rw [hnum]
      exact mul_nonneg hat.le h
    exact nonneg_of_mul_nonneg_right (by linarith) hD

/-! ### Falsifier: appending a point can lower the variance -/

/-- Unit weights on two points. -/
def twoUnit : Fin 2 → ℝ := fun _ ↦ 1

/-- Locations `0` and `10`. -/
def zeroTen : Fin 2 → ℝ := ![0, 10]

lemma wVar_zeroTen : wVar twoUnit zeroTen = 25 := by
  simp [wVar, wMean, wMoment1, wMoment2, wMass, twoUnit, zeroTen, Fin.sum_univ_two]
  norm_num

lemma wVar_zeroTen_append : wVar (appendW twoUnit 1) (appendY zeroTen 11) = 74 / 3 := by
  simp only [wVar, wMean, wMass_append, wMoment1_append, wMoment2_append]
  simp [wMoment1, wMoment2, wMass, twoUnit, zeroTen, Fin.sum_univ_two]
  norm_num

/-- **Falsifier.** Appending a unit point at `11` to unit points at `0, 10` lowers the variance
from `25` to `74/3`. -/
theorem wVar_append_lt_example :
    wVar (appendW twoUnit 1) (appendY zeroTen 11) < wVar twoUnit zeroTen := by
  rw [wVar_zeroTen, wVar_zeroTen_append]
  norm_num

/-- Appending a point does not raise the variance for arbitrary weights and locations. -/
theorem not_forall_wVar_le_wVar_append :
    ¬ ∀ (w y : Fin 2 → ℝ) (a c : ℝ), 0 < a → wVar w y ≤ wVar (appendW w a) (appendY y c) := by
  intro h
  have := h twoUnit zeroTen 1 11 one_pos
  linarith [wVar_append_lt_example]

omit [Fintype ι] in
lemma tiltW_zero (w y : ι → ℝ) : tiltW w y 0 = w := by
  funext i
  simp [tiltW]

/-- The curvature of the example's log-partition ratio at `t = 0` is `-1/3`. -/
theorem appendCurvature_example_zero :
    appendCurvature twoUnit zeroTen 1 11 0 = -1 / 3 := by
  rw [appendCurvature, tiltW_zero, tiltW_zero, wVar_zeroTen, wVar_zeroTen_append]
  norm_num

/-- **Falsifier.** The log-partition ratio `log ((1 + e^{10t} + e^{11t}) / (1 + e^{10t}))` is not
convex on `ℝ`. -/
theorem not_convexOn_appendLogRatio_example :
    ¬ ConvexOn ℝ Set.univ (appendLogRatio twoUnit zeroTen 1 11) := by
  have hw : ∀ i, 0 ≤ twoUnit i := fun _ ↦ zero_le_one
  have hS : 0 < wMass twoUnit := by simp [wMass, twoUnit]
  rw [convexOn_appendLogRatio_iff zeroTen 11 hw hS zero_le_one]
  intro h
  have := h 0
  rw [appendCurvature_example_zero] at this
  norm_num at this


/-- The weighted-law carrier specializes to the existing finite-distribution API. -/
theorem wMass_pmf {α : Type*} [Fintype α] (d : FinDist α) :
    wMass d.pmf = 1 := d.sum_one

theorem wMean_pmf {α : Type*} [Fintype α] (d : FinDist α) (y : α → ℝ) :
    wMean d.pmf y = d.expect y := by
  rw [wMean, wMass_pmf, div_one]
  simp [wMoment1, FinDist.expect, smul_eq_mul]

theorem wVar_pmf {α : Type*} [Fintype α] (d : FinDist α) (y : α → ℝ) :
    wVar d.pmf y = d.expect (fun i ↦ y i ^ 2) - (d.expect y) ^ 2 := by
  rw [wVar, wMass_pmf, div_one, wMean_pmf]
  simp [wMoment2, FinDist.expect, smul_eq_mul]

/-- The mean of an exponentially tilted finite payoff law is the marginal
log-partition value. No separate normalized probability structure is needed. -/
theorem hasDerivAt_logPart_pmf {α : Type*} [Fintype α] (d : FinDist α)
    (y : α → ℝ) (t : ℝ) :
    HasDerivAt (logPart d.pmf y) (wMean (tiltW d.pmf y t) y) t :=
  hasDerivAt_logPart y d.nonneg (by rw [wMass_pmf]; norm_num) t

end MathEconLib.Probability.TiltedVariance
