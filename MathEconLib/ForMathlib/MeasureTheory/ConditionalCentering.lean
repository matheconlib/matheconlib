/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import MathEconLib.ForMathlib.MeasureTheory.MeasurableClusterPoint
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# A strictly positive conditional centering weight

On a finite measure space let `X` be a finite-dimensional random vector. Suppose that for every
position `θ` measurable with respect to earlier information, a nonnegative gain `⟪θ, X⟫` must
vanish almost everywhere. Then a measurable weight `Z` in `(0,1]` makes `Z • X` integrate to zero
against every bounded scalar instrument measurable with respect to that information.

The construction uses the conditional law of `X / (1 + ‖X‖)`. For each law minimize the expected
softplus loss plus a vanishing quadratic penalty. Bounded minimizers yield a limit with zero
gradient. On paths where minimizers escape, normalized directions would generate a nonnegative
gain, strictly positive on an event of positive measure. Excluding such positions gives an
almost everywhere solution. The weight need not have conditional mean one.

## References

* R. C. Dalang, A. Morton and W. Willinger (1990),
  [Equivalent martingale measures and no-arbitrage in stochastic securities market models](https://doi.org/10.1080/17442509008833613).
  This is the conditional one-step argument for the finite-horizon result.
* Adapted from Raphael Coelho (2026), formal-mathfin, in particular
  [the potential](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/FTAPOnePeriodVector.lean),
  [regularization](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/TikhonovPotential.lean),
  [measurable selection](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/ConditionalFibre.lean),
  [conditional laws](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Probability/Analysis/CondDistribSub.lean)
  and [the conditional weight](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/ConditionalOnePeriod.lean).
  Only the conditional centering theorem is public in this file.
-/

namespace MeasureTheory

namespace ConditionalCentering

section Potential

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (Y : Ω → F)

/-! ### A differentiable potential with bounded derivative -/

/-- Softplus penalty `log(1 + eᵘ)`. -/
noncomputable def softplus (u : ℝ) : ℝ := Real.log (1 + Real.exp u)

/-- Logistic function `eᵘ/(1 + eᵘ) = σ(u)`, the derivative of `softplus`. -/
noncomputable def logistic (u : ℝ) : ℝ := Real.exp u / (1 + Real.exp u)

lemma logistic_pos (u : ℝ) : 0 < logistic u := by rw [logistic]; positivity

lemma logistic_lt_one (u : ℝ) : logistic u < 1 := by
  rw [logistic, div_lt_one (by positivity)]; linarith [Real.exp_pos u]

lemma softplus_nonneg (u : ℝ) : 0 ≤ softplus u := by
  rw [softplus]; exact Real.log_nonneg (by linarith [Real.exp_pos u])

lemma self_le_softplus (u : ℝ) : u ≤ softplus u := by
  rw [softplus]
  calc u = Real.log (Real.exp u) := (Real.log_exp u).symm
    _ ≤ Real.log (1 + Real.exp u) :=
        Real.log_le_log (Real.exp_pos u) (by linarith [Real.exp_pos u])

/-- `u⁺ = max u 0 ≤ softplus u`: the lower bound powering coercivity of the potential. -/
lemma posPart_le_softplus (u : ℝ) : max u 0 ≤ softplus u :=
  max_le (self_le_softplus u) (softplus_nonneg u)

/-- `softplus u ≤ |u| + log 2`: the linear-growth upper bound giving `L¹`-integrability. -/
lemma softplus_le (u : ℝ) : softplus u ≤ |u| + Real.log 2 := by
  rw [softplus]
  have hb : 1 + Real.exp u ≤ 2 * Real.exp |u| := by
    have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
    have h2 : (1 : ℝ) ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    linarith
  calc Real.log (1 + Real.exp u) ≤ Real.log (2 * Real.exp |u|) :=
        Real.log_le_log (by positivity) hb
    _ = |u| + Real.log 2 := by
        rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]; ring

/-- `softplus` is differentiable with derivative the logistic `σ`. -/
lemma hasDerivAt_softplus (u : ℝ) : HasDerivAt softplus (logistic u) u := by
  have h2 : (1 : ℝ) + Real.exp u ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v ↦ 1 + Real.exp v) (Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_add 1
  have h3 := (Real.hasDerivAt_log h2).comp u h1
  rw [show logistic u = (1 + Real.exp u)⁻¹ * Real.exp u from by rw [logistic, div_eq_inv_mul]]
  exact h3

lemma continuous_softplus : Continuous softplus := by
  have hpos : ∀ u : ℝ, (0 : ℝ) < 1 + Real.exp u := fun u ↦ by positivity
  exact (continuous_const.add Real.continuous_exp).log (fun u ↦ (hpos u).ne')

lemma continuous_logistic : Continuous logistic := by
  have hpos : ∀ u : ℝ, (0 : ℝ) < 1 + Real.exp u := fun u ↦ by positivity
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) (fun u ↦ (hpos u).ne')

/-- The softplus potential integrated against the increment law. -/
noncomputable def potential (θ : F) : ℝ :=
  ∫ ω, softplus (inner ℝ θ (Y ω)) ∂P

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- `softplus⟪θ,Y⟫` is `P`-integrable, dominated by `‖θ‖‖Y‖ + log 2`. -/
lemma integrable_softplus_inner (hYint : Integrable Y P) (θ : F) :
    Integrable (fun ω ↦ softplus (inner ℝ θ (Y ω))) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ softplus (inner ℝ θ (Y ω))) P :=
    continuous_softplus.comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hYint.aestronglyMeasurable)
  refine Integrable.mono' (g := fun ω ↦ ‖θ‖ * ‖Y ω‖ + Real.log 2) ?_ hmeas ?_
  · exact (hYint.norm.const_mul ‖θ‖).add (integrable_const _)
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (softplus_nonneg _)]
    exact (softplus_le _).trans (by gcongr; exact abs_real_inner_le_norm _ _)

/-- **Directional derivative of the potential**. For `Y ∈ L¹`, `t ↦ f(θ + t•u)` is
differentiable at `0` with derivative `∫ σ⟪θ,Y⟫ · ⟪u,Y⟫ ∂P` — differentiation under the
integral, dominated by `‖u‖‖Y‖` since `σ ∈ (0,1)`. -/
lemma hasDerivAt_potential_dir (hY : Measurable Y) (hYint : Integrable Y P) (θ u : F) :
    HasDerivAt (fun t : ℝ ↦ potential P Y (θ + t • u))
      (∫ ω, logistic (inner ℝ θ (Y ω)) * inner ℝ u (Y ω) ∂P) 0 := by
  have hbmeas : Measurable (fun ω ↦ inner ℝ u (Y ω)) := measurable_const.inner hY
  have hexp : ∀ (t : ℝ) (ω : Ω),
      inner ℝ (θ + t • u) (Y ω) = inner ℝ θ (Y ω) + t * inner ℝ u (Y ω) := fun t ω ↦ by
    rw [inner_add_left, real_inner_smul_left]
  set Φ : ℝ → Ω → ℝ :=
    fun t ω ↦ softplus (inner ℝ θ (Y ω) + t * inner ℝ u (Y ω)) with hΦ
  set Φ' : ℝ → Ω → ℝ :=
    fun t ω ↦ logistic (inner ℝ θ (Y ω) + t * inner ℝ u (Y ω)) * inner ℝ u (Y ω) with hΦ'
  have hmeas_arg : ∀ t : ℝ, AEStronglyMeasurable
      (fun ω ↦ inner ℝ θ (Y ω) + t * inner ℝ u (Y ω)) P :=
    fun t ↦ ((measurable_const.inner hY).add (hbmeas.const_mul t)).aestronglyMeasurable
  have hΦ_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (Φ t) P :=
    Filter.Eventually.of_forall fun t ↦
      continuous_softplus.comp_aestronglyMeasurable (hmeas_arg t)
  have hΦ_int : Integrable (Φ 0) P := by
    simp only [hΦ, zero_mul, add_zero]; exact integrable_softplus_inner P Y hYint θ
  have hΦ'_meas : AEStronglyMeasurable (Φ' 0) P :=
    (continuous_logistic.comp_aestronglyMeasurable (hmeas_arg 0)).mul hbmeas.aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ x ∈ (Set.univ : Set ℝ), ‖Φ' x ω‖ ≤ ‖u‖ * ‖Y ω‖ := by
    filter_upwards with ω x _
    rw [hΦ', Real.norm_eq_abs, abs_mul]
    have h1 : |logistic (inner ℝ θ (Y ω) + x * inner ℝ u (Y ω))| ≤ 1 := by
      rw [abs_of_pos (logistic_pos _)]; exact (logistic_lt_one _).le
    have h2 : |inner ℝ u (Y ω)| ≤ ‖u‖ * ‖Y ω‖ := abs_real_inner_le_norm u (Y ω)
    calc |logistic (inner ℝ θ (Y ω) + x * inner ℝ u (Y ω))| * |inner ℝ u (Y ω)|
        ≤ 1 * (‖u‖ * ‖Y ω‖) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = ‖u‖ * ‖Y ω‖ := one_mul _
  have h_diff : ∀ᵐ ω ∂P, ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun t ↦ Φ t ω) (Φ' x ω) x := by
    filter_upwards with ω x _
    have haff : HasDerivAt (fun t : ℝ ↦ inner ℝ θ (Y ω) + t * inner ℝ u (Y ω))
        (inner ℝ u (Y ω)) x := by
      simpa using ((hasDerivAt_id x).mul_const (inner ℝ u (Y ω))).const_add (inner ℝ θ (Y ω))
    have hc := (hasDerivAt_softplus _).comp x haff
    simpa only [hΦ, hΦ', Function.comp_def] using hc
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (bound := fun ω ↦ ‖u‖ * ‖Y ω‖) Filter.univ_mem hΦ_meas hΦ_int hΦ'_meas h_bound
    (hYint.norm.const_mul ‖u‖) h_diff
  have hpot : (fun t : ℝ ↦ potential P Y (θ + t • u)) = fun t ↦ ∫ ω, Φ t ω ∂P := by
    funext t; simp only [potential, hΦ]
    exact integral_congr_ae (by filter_upwards with ω; rw [hexp t ω])
  have hval : (∫ ω, Φ' 0 ω ∂P) = ∫ ω, logistic (inner ℝ θ (Y ω)) * inner ℝ u (Y ω) ∂P := by
    refine integral_congr_ae ?_; filter_upwards with ω; simp only [hΦ', zero_mul, add_zero]
  rw [hpot, ← hval]; exact hderiv

/-- `softplus` is `1`-Lipschitz (its derivative `σ` lies in `(0,1)`). -/
lemma lipschitzWith_softplus : LipschitzWith 1 softplus := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_softplus x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_softplus x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_eq_abs, abs_of_pos (logistic_pos x)]
  exact (logistic_lt_one x).le

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- For a `1`-Lipschitz `φ`, the averaged map `θ ↦ ∫ φ⟪θ,Y⟫ ∂P` is `(∫‖Y‖)`-Lipschitz
(`φ` is `1`-Lipschitz and `θ ↦ ⟪θ,Y ω⟫` is `‖Y ω‖`-Lipschitz, by Cauchy–Schwarz). -/
lemma lipschitzWith_integral_inner {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    (hint : ∀ θ : F, Integrable (fun ω ↦ φ (inner ℝ θ (Y ω))) P)
    (hYint : Integrable Y P) :
    LipschitzWith (∫ ω, ‖Y ω‖ ∂P).toNNReal (fun θ ↦ ∫ ω, φ (inner ℝ θ (Y ω)) ∂P) := by
  have hnn : 0 ≤ ∫ ω, ‖Y ω‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg _
  refine LipschitzWith.of_dist_le_mul fun θ θ' ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ hnn, ← integral_sub (hint θ) (hint θ'), dist_eq_norm]
  have hbound : ∀ ω, ‖φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))‖ ≤ ‖Y ω‖ * ‖θ - θ'‖ := by
    intro ω
    have h1 := hφ.dist_le_mul (inner ℝ θ (Y ω)) (inner ℝ θ' (Y ω))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
    calc ‖φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))‖
        = |φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))| := Real.norm_eq_abs _
      _ ≤ |inner ℝ θ (Y ω) - inner ℝ θ' (Y ω)| := h1
      _ = |inner ℝ (θ - θ') (Y ω)| := by rw [inner_sub_left]
      _ ≤ ‖Y ω‖ * ‖θ - θ'‖ := by rw [mul_comm]; exact abs_real_inner_le_norm (θ - θ') (Y ω)
  calc |∫ ω, (φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))) ∂P|
      ≤ ∫ ω, ‖φ (inner ℝ θ (Y ω)) - φ (inner ℝ θ' (Y ω))‖ ∂P := abs_integral_le_integral_abs ..
    _ ≤ ∫ ω, ‖Y ω‖ * ‖θ - θ'‖ ∂P :=
        integral_mono_ae ((hint θ).sub (hint θ')).norm (hYint.norm.mul_const _)
          (Filter.Eventually.of_forall hbound)
    _ = (∫ ω, ‖Y ω‖ ∂P) * ‖θ - θ'‖ := integral_mul_const _ _

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The potential is continuous. -/
lemma continuous_potential (hYint : Integrable Y P) : Continuous (potential P Y) :=
  (lipschitzWith_integral_inner P Y lipschitzWith_softplus
    (integrable_softplus_inner P Y hYint) hYint).continuous

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- `max⟪θ,Y⟫ 0` is `P`-integrable (dominated by `‖θ‖‖Y‖`). -/
lemma integrable_posPart_inner (hYint : Integrable Y P) (θ : F) :
    Integrable (fun ω ↦ max (inner ℝ θ (Y ω)) 0) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (inner ℝ θ (Y ω)) 0) P :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hYint.aestronglyMeasurable)
  refine Integrable.mono' (hYint.norm.const_mul ‖θ‖) hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
  exact ⟨(le_abs_self _).trans (abs_real_inner_le_norm θ (Y ω)), by positivity⟩

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The positive-gain average `g(θ) = ∫⟪θ,Y⟫⁺ ∂P` is continuous. It lower-bounds the
potential (`softplus s ≥ s⁺`) and drives the coercivity argument. -/
lemma continuous_gainsPos (hYint : Integrable Y P) :
    Continuous (fun θ ↦ ∫ ω, max (inner ℝ θ (Y ω)) 0 ∂P) :=
  (lipschitzWith_integral_inner P Y Lp.lipschitzWith_pos_part
    (integrable_posPart_inner P Y hYint) hYint).continuous

end Potential

/-! ### First-order conditions with a vanishing quadratic penalty -/

open Filter Topology

section Pointwise

/-- `σ(u) u ≥ -1`: the logistic weight cannot push a negative gain below `-1`. -/
lemma neg_one_le_logistic_mul (u : ℝ) : -1 ≤ logistic u * u := by
  rcases le_or_gt 0 u with hu | hu
  · exact (neg_one_lt_zero.le).trans (mul_nonneg (logistic_pos u).le hu)
  · have he := Real.exp_pos u
    have h1 := Real.add_one_le_exp (-u)
    have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    rw [logistic, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos he (Real.exp_pos (-u))]

/-- `u⁺ ≤ 2 (σ(u) u + 1)`: a positive gain is paid for by the logistic weight at least half. -/
lemma max_le_two_mul_logistic_mul_add_one (u : ℝ) : max u 0 ≤ 2 * (logistic u * u + 1) := by
  rcases le_or_gt 0 u with hu | hu
  · have hσ : 1 / 2 ≤ logistic u := by
      rw [logistic, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.one_le_exp hu]
    rw [max_eq_left hu]
    nlinarith [neg_one_le_logistic_mul u, mul_le_mul_of_nonneg_right hσ hu]
  · rw [max_eq_right hu.le]
    linarith [neg_one_le_logistic_mul u]

end Pointwise

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] (ρ : Measure F) [IsProbabilityMeasure ρ]

/-- The **Tikhonov-regularised softplus potential** of a law `ρ`:
`θ ↦ ∫ softplus ⟪θ, x⟫ ∂ρ + ε / 2 * ‖θ‖ ^ 2`. -/
noncomputable def tikhonovPotential (ε : ℝ) (θ : F) : ℝ :=
  potential ρ (fun x : F ↦ x) θ + ε / 2 * ‖θ‖ ^ 2

variable {ρ}

omit [FiniteDimensional ℝ F] [BorelSpace F] in
lemma continuous_tikhonovPotential (hρ : Integrable (fun x : F ↦ x) ρ) (ε : ℝ) :
    Continuous (tikhonovPotential ρ ε) :=
  (continuous_potential ρ (fun x : F ↦ x) hρ).add (continuous_const.mul (continuous_norm.pow 2))

omit [BorelSpace F] [IsProbabilityMeasure ρ] in
/-- **Coercivity**: for `ε > 0` the regularised potential tends to `∞` at infinity, whatever the
law. -/
lemma tendsto_tikhonovPotential_cocompact {ε : ℝ} (hε : 0 < ε) :
    Tendsto (tikhonovPotential ρ ε) (cocompact F) atTop := by
  have h1 : Tendsto (fun θ : F ↦ ε / 2 * ‖θ‖ ^ 2) (cocompact F) atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop).const_mul_atTop
      (by positivity)
  exact tendsto_atTop_mono (fun θ ↦ le_add_of_nonneg_left
    (by unfold potential; exact integral_nonneg fun x ↦ softplus_nonneg _)) h1

lemma hasDerivAt_tikhonovPotential_dir (hρ : Integrable (fun x : F ↦ x) ρ) (ε : ℝ) (θ u : F) :
    HasDerivAt (fun t : ℝ ↦ tikhonovPotential ρ ε (θ + t • u))
      ((∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ) + ε * inner ℝ θ u) 0 := by
  have hq : HasDerivAt (fun t : ℝ ↦ ε / 2 * ‖θ + t • u‖ ^ 2) (ε * inner ℝ θ u) 0 := by
    have hfun : (fun t : ℝ ↦ ε / 2 * ‖θ + t • u‖ ^ 2) =
        fun t : ℝ ↦ ε / 2 * (‖θ‖ ^ 2 + 2 * inner ℝ θ u * t + ‖u‖ ^ 2 * t ^ 2) := by
      funext t
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * inner ℝ θ u * t) (2 * inner ℝ θ u) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ θ u)
    have h2 : HasDerivAt (fun t : ℝ ↦ ‖u‖ ^ 2 * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖u‖ ^ 2)
    have h3 := (((hasDerivAt_const (0 : ℝ) (‖θ‖ ^ 2)).add h1).add h2).const_mul (ε / 2)
    convert h3 using 1
    ring
  exact (hasDerivAt_potential_dir ρ (fun x : F ↦ x) measurable_id hρ θ u).add hq

/-- **First-order condition** at a minimiser of the regularised potential, scalar form: for every
direction `u`, `∫ σ⟪θ, x⟫ ⟪u, x⟫ ∂ρ + ε ⟪θ, u⟫ = 0`. -/
lemma integral_logistic_mul_inner_add_eq_zero (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') (u : F) :
    (∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ) + ε * inner ℝ θ u = 0 := by
  have hmin0 : IsLocalMin (fun t : ℝ ↦ tikhonovPotential ρ ε (θ + t • u)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simp only [zero_smul, add_zero]; exact hmin _
  exact hmin0.hasDerivAt_eq_zero (hasDerivAt_tikhonovPotential_dir hρ ε θ u)

omit [FiniteDimensional ℝ F] [BorelSpace F] [IsProbabilityMeasure ρ] in
lemma integrable_logistic_smul (hρ : Integrable (fun x : F ↦ x) ρ) (θ : F) :
    Integrable (fun x : F ↦ logistic (inner ℝ θ x) • x) ρ := by
  refine Integrable.mono' hρ.norm
    ((continuous_logistic.comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
        hρ.aestronglyMeasurable)).smul hρ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (logistic_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (logistic_lt_one _).le

omit [FiniteDimensional ℝ F] [BorelSpace F] [IsProbabilityMeasure ρ] in
lemma integrable_logistic_mul_inner (hρ : Integrable (fun x : F ↦ x) ρ) (θ u : F) :
    Integrable (fun x : F ↦ logistic (inner ℝ θ x) * inner ℝ u x) ρ := by
  have hm : AEStronglyMeasurable (fun x : F ↦ inner ℝ u x) ρ :=
    (continuous_const.inner continuous_id).comp_aestronglyMeasurable hρ.aestronglyMeasurable
  refine Integrable.mono' (hρ.norm.const_mul ‖u‖)
    ((continuous_logistic.comp_aestronglyMeasurable
      ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
        hρ.aestronglyMeasurable)).mul hm)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (logistic_pos _)]
  calc logistic (inner ℝ θ x) * |inner ℝ u x| ≤ 1 * (‖u‖ * ‖x‖) :=
        mul_le_mul (logistic_lt_one _).le (abs_real_inner_le_norm u x) (abs_nonneg _) zero_le_one
    _ = ‖u‖ * ‖x‖ := one_mul _

/-- **First-order condition** at a minimiser of the regularised potential, vector form:
`∫ σ⟪θ, x⟫ • x ∂ρ + ε • θ = 0`. -/
theorem integral_logistic_smul_add_smul_eq_zero (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') :
    ∫ x, logistic (inner ℝ θ x) • x ∂ρ + ε • θ = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  have hG := integrable_logistic_smul hρ θ
  have hu (u : F) : inner ℝ (∫ x, logistic (inner ℝ θ x) • x ∂ρ + ε • θ) u = 0 := by
    have h1 : inner ℝ (∫ x, logistic (inner ℝ θ x) • x ∂ρ) u =
        ∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ := by
      rw [real_inner_comm u, ← integral_inner (𝕜 := ℝ) hG u]
      simp_rw [real_inner_smul_right]
    rw [inner_add_left, h1, real_inner_smul_left]
    exact integral_logistic_mul_inner_add_eq_zero hρ hmin u
  exact hu _

/-- **`ε ‖θ_ε‖² ≤ 1`** at a minimiser: the regularisation weight times the squared norm of the
minimiser stays bounded, so `ε θ_ε → 0` with `ε`, with no arbitrage hypothesis. -/
theorem mul_norm_sq_le_one (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') :
    ε * ‖θ‖ ^ 2 ≤ 1 := by
  have h := integral_logistic_mul_inner_add_eq_zero hρ hmin θ
  rw [real_inner_self_eq_norm_sq] at h
  have hint := integrable_logistic_mul_inner hρ θ θ
  have : -1 ≤ ∫ x, logistic (inner ℝ θ x) * inner ℝ θ x ∂ρ := by
    calc (-1 : ℝ) = ∫ _ : F, (-1 : ℝ) ∂ρ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint fun x ↦ neg_one_le_logistic_mul _
  linarith

/-- **The gain of an escaping minimiser has bounded positive part**: `∫ ⟪θ_ε, x⟫⁺ ∂ρ ≤ 2`. -/
theorem integral_posPart_inner_le_two (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ} (hε : 0 ≤ ε)
    {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ') :
    ∫ x, max (inner ℝ θ x) 0 ∂ρ ≤ 2 := by
  have h := integral_logistic_mul_inner_add_eq_zero hρ hmin θ
  rw [real_inner_self_eq_norm_sq] at h
  have hint := integrable_logistic_mul_inner hρ θ θ
  have hle : ∫ x, max (inner ℝ θ x) 0 ∂ρ ≤
      ∫ x, 2 * (logistic (inner ℝ θ x) * inner ℝ θ x + 1) ∂ρ :=
    integral_mono (integrable_posPart_inner ρ (fun x : F ↦ x) hρ θ)
      ((hint.add (integrable_const _)).const_mul 2) fun x ↦ max_le_two_mul_logistic_mul_add_one _
  rw [integral_const_mul, integral_add hint (integrable_const _)] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  nlinarith [mul_nonneg hε (sq_nonneg ‖θ‖)]

/-- **A minimiser is orthogonal to the redundant directions**: if `⟪u, x⟫ = 0` `ρ`-almost surely
then `⟪θ_ε, u⟫ = 0`, so `θ_ε` lies in the orthogonal complement of the gains kernel. -/
theorem inner_eq_zero_of_inner_ae_eq_zero (hρ : Integrable (fun x : F ↦ x) ρ) {ε : ℝ}
    (hε : 0 < ε) {θ : F} (hmin : ∀ θ', tikhonovPotential ρ ε θ ≤ tikhonovPotential ρ ε θ')
    {u : F} (hu : ∀ᵐ x ∂ρ, inner ℝ u x = (0 : ℝ)) : inner ℝ θ u = 0 := by
  have h := integral_logistic_mul_inner_add_eq_zero hρ hmin u
  have h0 : ∫ x, logistic (inner ℝ θ x) * inner ℝ u x ∂ρ = 0 :=
    integral_eq_zero_of_ae (by filter_upwards [hu] with x hx; simp [hx])
  rw [h0, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hε.ne'

end ConditionalCentering

namespace ConditionalCentering

/-! ### Choosing directions and minimizers measurably -/

open ProbabilityTheory Filter Topology

/-- A cluster value of a sequence that tends to a limit is that limit. -/
lemma eq_of_mapClusterPt_of_tendsto {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {u : α → β} {x c : β} (hx : MapClusterPt x l u) (hu : Tendsto u l (𝓝 c)) :
    x = c :=
  eq_of_nhds_neBot (ClusterPt.mono hx hu)

/-- The regularisation weights `ε_n = 1 / (n + 1)`. -/
noncomputable def tikhonovWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma tikhonovWeight_pos (n : ℕ) : 0 < tikhonovWeight n := by
  unfold tikhonovWeight; positivity

lemma tendsto_tikhonovWeight : Tendsto tikhonovWeight atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] [BorelSpace F] in
/-- The first-order map `θ ↦ ∫ σ⟪θ, y⟫ • y ∂ρ` is continuous. -/
lemma continuous_integral_logistic_smul {ρ : Measure F}
    (hρ : Integrable (fun y : F ↦ y) ρ) :
    Continuous fun θ : F ↦ ∫ y, logistic (inner ℝ θ y) • y ∂ρ :=
  continuous_of_dominated (bound := fun y ↦ ‖y‖)
    (fun θ ↦ (integrable_logistic_smul hρ θ).aestronglyMeasurable)
    (fun θ ↦ Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (logistic_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (logistic_lt_one _).le)
    hρ.norm
    (Filter.Eventually.of_forall fun y ↦
      (continuous_logistic.comp (continuous_id.inner continuous_const)).smul continuous_const)

section Fibre

variable {Ω : Type*} {m : MeasurableSpace Ω} (κ : Kernel Ω F) [IsMarkovKernel κ]

/-- `θ n ω` minimises the regularised softplus potential of the fibre `κ ω` with weight
`ε_n`, for every `n` and `ω`. -/
def IsTikhonovMinimiser (θ : ℕ → Ω → F) : Prop :=
  ∀ n ω θ', tikhonovPotential (κ ω) (tikhonovWeight n) (θ n ω) ≤
    tikhonovPotential (κ ω) (tikhonovWeight n) θ'

variable {κ}

/-- **Escape.** Off the measurable set `A` where `‖θ n ω‖` is unbounded the sequence is bounded;
on `A` there is a measurable unit vector `η` whose fibres satisfy `⟪η, y⟫ ≤ 0` almost surely but
not `⟪η, y⟫ = 0` almost surely, so that `-η` is a one-period arbitrage of the fibre. -/
theorem exists_escape_direction (hκ : ∀ ω, ∀ᵐ y ∂κ ω, ‖y‖ ≤ 1) {θ : ℕ → Ω → F}
    (hθm : ∀ n, Measurable (θ n)) (hθ : IsTikhonovMinimiser κ θ) :
    ∃ (A : Set Ω) (η : Ω → F), MeasurableSet A ∧ Measurable η ∧
      (∀ ω, ω ∉ A → ∃ K : ℝ, ∀ n, ‖θ n ω‖ ≤ K) ∧
      ∀ ω ∈ A, ‖η ω‖ = 1 ∧ (∀ᵐ y ∂κ ω, inner ℝ (η ω) y ≤ (0 : ℝ)) ∧
        ¬ ∀ᵐ y ∂κ ω, inner ℝ (η ω) y = (0 : ℝ) := by
  classical
  have hint ω : Integrable (fun y : F ↦ y) (κ ω) :=
    Integrable.of_bound aestronglyMeasurable_id 1 (hκ ω)
  obtain ⟨A, hAdef⟩ : ∃ A : Set Ω, A = {ω | ∀ K : ℕ, ∃ n, (K : ℝ) < ‖θ n ω‖} := ⟨_, rfl⟩
  have hA : MeasurableSet A := by
    have : A = ⋂ K : ℕ, ⋃ n, {ω | (K : ℝ) < ‖θ n ω‖} := by ext ω; simp [hAdef]
    rw [this]
    exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_lt measurable_const (hθm n).norm
  choose T hTm hTs using fun k : ℕ ↦ exists_measurable_nat_find
    (fun ω n ↦ (k : ℝ) < ‖θ n ω‖) fun i ↦ measurableSet_lt measurable_const (hθm i).norm
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℕ → Ω → F, ∀ k ω, ϑ k ω = θ (T k ω) ω := ⟨_, fun _ _ ↦ rfl⟩
  have hϑm k : Measurable (ϑ k) := by
    have : ϑ k = fun ω ↦ θ (T k ω) ω := funext (hϑ k)
    rw [this]
    exact (measurable_from_prod_countable_right (f := fun p : ℕ × Ω ↦ θ p.1 p.2) hθm).comp
      ((hTm k).prodMk measurable_id)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Ω → F, ∀ k ω, u k ω = (‖ϑ k ω‖)⁻¹ • ϑ k ω := ⟨_, fun _ _ ↦ rfl⟩
  have hum k : Measurable (u k) := by
    have : u k = fun ω ↦ (‖ϑ k ω‖)⁻¹ • ϑ k ω := funext (hu k)
    rw [this]
    exact ((hϑm k).norm.inv).smul (hϑm k)
  have hub ω : Bornology.IsBounded (Set.range fun k ↦ u k ω) := by
    refine (Metric.isBounded_closedBall (x := (0 : F)) (r := 1)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖u k ω‖ ≤ 1
    rw [hu k ω, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖ϑ k ω‖ 0 with h | h
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  obtain ⟨η, hηm, hηc⟩ := exists_measurable_mapClusterPt u hum hub
  refine ⟨A, η, hA, hηm, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [hAdef] at hω
    simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at hω
    obtain ⟨K, hK⟩ := hω
    exact ⟨K, hK⟩
  · have hω' : ∀ K : ℕ, ∃ n, (K : ℝ) < ‖θ n ω‖ := by rw [hAdef] at hω; exact hω
    have hbig (k : ℕ) : (k : ℝ) < ‖ϑ k ω‖ := by rw [hϑ]; exact hTs k ω (hω' k)
    have hne k : ‖ϑ k ω‖ ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg k) (hbig k)).ne'
    have hnorm k : ‖u k ω‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne k)]
    have h1 : ‖η ω‖ = 1 :=
      eq_of_mapClusterPt_of_tendsto ((hηc ω).continuousAt_comp continuous_norm.continuousAt)
        (by simp only [Function.comp_def, hnorm]; exact tendsto_const_nhds)
    -- the positive-gain average of the directions tends to `0`
    have hcont := continuous_gainsPos (κ ω) (fun y : F ↦ y) (hint ω)
    have hscale (c : ℝ) (hc : 0 ≤ c) (v : F) :
        ∫ y, max (inner ℝ (c • v) y) 0 ∂κ ω = c * ∫ y, max (inner ℝ v y) 0 ∂κ ω := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [real_inner_smul_left]
      rw [mul_max_of_nonneg _ _ hc, mul_zero]
    have hgp_le k : ∫ y, max (inner ℝ (u k ω) y) 0 ∂κ ω ≤ 2 / ‖ϑ k ω‖ := by
      have h2 := integral_posPart_inner_le_two (hint ω) (tikhonovWeight_pos (T k ω)).le
        (hθ (T k ω) ω)
      rw [← hϑ k ω] at h2
      rw [hu, hscale _ (inv_nonneg.2 (norm_nonneg _))]
      calc (‖ϑ k ω‖)⁻¹ * ∫ y, max (inner ℝ (ϑ k ω) y) 0 ∂κ ω ≤ (‖ϑ k ω‖)⁻¹ * 2 :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (norm_nonneg _))
        _ = 2 / ‖ϑ k ω‖ := by ring
    have hlim : Tendsto (fun k ↦ ∫ y, max (inner ℝ (u k ω) y) 0 ∂κ ω) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
        (Filter.Eventually.of_forall fun k ↦ integral_nonneg fun y ↦ le_max_right _ _)
        (eventually_atTop.2 ⟨1, fun k hk ↦ (hgp_le k).trans ?_⟩)
      exact div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast hk : (0 : ℝ) < k) (hbig k).le
    have h2 : ∫ y, max (inner ℝ (η ω) y) 0 ∂κ ω = 0 :=
      eq_of_mapClusterPt_of_tendsto
        ((hηc ω).continuousAt_comp (f := fun θ' : F ↦ ∫ y, max (inner ℝ θ' y) 0 ∂κ ω)
          hcont.continuousAt) hlim
    have hmaxint := integrable_posPart_inner (κ ω) (fun y : F ↦ y) (hint ω) (η ω)
    have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ le_max_right _ _) hmaxint).1 h2
    refine ⟨h1, ?_, fun H ↦ ?_⟩
    · filter_upwards [hae] with y hy
      exact (le_max_left _ _).trans (le_of_eq hy)
    · -- a redundant direction cannot be a limit of minimisers, which are orthogonal to it
      have horth k : inner ℝ (u k ω) (η ω) = (0 : ℝ) := by
        have := inner_eq_zero_of_inner_ae_eq_zero (hint ω) (tikhonovWeight_pos (T k ω))
          (hθ (T k ω) ω) H
        rw [hu, real_inner_smul_left, hϑ, this, mul_zero]
      have h3 : inner ℝ (η ω) (η ω) = (0 : ℝ) :=
        eq_of_mapClusterPt_of_tendsto
          ((hηc ω).continuousAt_comp (f := fun v : F ↦ inner ℝ v (η ω))
            (continuous_id.inner continuous_const :
              Continuous fun v : F ↦ inner ℝ v (η ω)).continuousAt)
          (by simp only [Function.comp_def, horth]; exact tendsto_const_nhds)
      rw [real_inner_self_eq_norm_sq, h1] at h3
      norm_num at h3

/-- **Limit.** If `θ n ω` stays bounded off `A`, a measurable `θ₀` solves the unregularised
first-order condition `∫ σ⟪θ₀ ω, y⟫ • y ∂κ ω = 0` at every `ω` off `A`: it is a cluster point
of `θ n ω`, and `ε_n θ n ω → 0` along a bounded sequence. -/
theorem exists_measurable_integral_logistic_eq_zero (hκ : ∀ ω, ∀ᵐ y ∂κ ω, ‖y‖ ≤ 1)
    {θ : ℕ → Ω → F} (hθm : ∀ n, Measurable (θ n)) (hθ : IsTikhonovMinimiser κ θ)
    {A : Set Ω} (hA : MeasurableSet A) (hb : ∀ ω, ω ∉ A → ∃ K : ℝ, ∀ n, ‖θ n ω‖ ≤ K) :
    ∃ θ₀ : Ω → F, Measurable θ₀ ∧ ∀ ω, ω ∉ A → ∫ y, logistic (inner ℝ (θ₀ ω) y) • y ∂κ ω = 0 := by
  classical
  have hint ω : Integrable (fun y : F ↦ y) (κ ω) :=
    Integrable.of_bound aestronglyMeasurable_id 1 (hκ ω)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Ω → F, ∀ n ω, u n ω = if ω ∈ A then 0 else θ n ω :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hum n : Measurable (u n) := by
    have : u n = fun ω ↦ if ω ∈ A then 0 else θ n ω := funext (hu n)
    rw [this]
    exact Measurable.ite hA measurable_const (hθm n)
  have hub ω : Bornology.IsBounded (Set.range fun n ↦ u n ω) := by
    by_cases hω : ω ∈ A
    · simp [hu, hω]
    · obtain ⟨K, hK⟩ := hb ω hω
      refine (Metric.isBounded_closedBall (x := (0 : F)) (r := K)).subset ?_
      rintro _ ⟨n, rfl⟩
      simpa [hu, hω] using hK n
  obtain ⟨θ₀, hθ₀m, hθ₀c⟩ := exists_measurable_mapClusterPt u hum hub
  refine ⟨θ₀, hθ₀m, fun ω hω ↦ ?_⟩
  obtain ⟨K, hK⟩ := hb ω hω
  have hfoc n : ∫ y, logistic (inner ℝ (u n ω) y) • y ∂κ ω = -(tikhonovWeight n • θ n ω) := by
    have := integral_logistic_smul_add_smul_eq_zero (hint ω) (hθ n ω)
    rw [hu, ite_eq_right hω]
    exact eq_neg_of_add_eq_zero_left this
  have hlim : Tendsto (fun n ↦ ∫ y, logistic (inner ℝ (u n ω) y) • y ∂κ ω) atTop (𝓝 0) := by
    simp only [hfoc]
    refine squeeze_zero_norm (a := fun n ↦ tikhonovWeight n * K) (fun n ↦ ?_) ?_
    · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (tikhonovWeight_pos n)]
      exact mul_le_mul_of_nonneg_left (hK n) (tikhonovWeight_pos n).le
    · simpa using tendsto_tikhonovWeight.mul_const K
  exact eq_of_mapClusterPt_of_tendsto
    ((hθ₀c ω).continuousAt_comp
      (f := fun θ' : F ↦ ∫ y, logistic (inner ℝ θ' y) • y ∂κ ω)
      (continuous_integral_logistic_smul (hint ω)).continuousAt) hlim

/-- The regularised potential of the fibres is measurable in the base point. -/
lemma measurable_tikhonovPotential (ε : ℝ) (θ : F) :
    Measurable fun ω ↦ tikhonovPotential (κ ω) ε θ := by
  have h : Measurable fun p : Ω × F ↦ softplus (inner ℝ θ p.2) :=
    continuous_softplus.measurable.comp (measurable_const.inner measurable_snd)
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
    h.stronglyMeasurable).measurable.add measurable_const

/-- **Measurable minimisers.** The regularised potentials of fibres in the unit ball have
minimisers `θ n ω` that are measurable in `ω`. -/
theorem exists_tikhonovMinimiser (hκ : ∀ ω, ∀ᵐ y ∂κ ω, ‖y‖ ≤ 1) :
    ∃ θ : ℕ → Ω → F, (∀ n, Measurable (θ n)) ∧ IsTikhonovMinimiser κ θ := by
  have hint ω : Integrable (fun y : F ↦ y) (κ ω) :=
    Integrable.of_bound aestronglyMeasurable_id 1 (hκ ω)
  choose θ hθm hθ using fun n : ℕ ↦ exists_measurable_isMinOn
    (f := fun ω θ ↦ tikhonovPotential (κ ω) (tikhonovWeight n) θ)
    (fun θ ↦ measurable_tikhonovPotential (tikhonovWeight n) θ)
    (fun ω ↦ continuous_tikhonovPotential (hint ω) _)
    (fun ω ↦ tendsto_tikhonovPotential_cocompact (tikhonovWeight_pos n))
  exact ⟨θ, hθm, fun n ω θ' ↦ isMinOn_univ_iff.mp (hθ n ω) θ'⟩

open Classical in
/-- The integrand `ω, y ↦ 1_A(ω) φ⟪η ω, y⟫` is jointly measurable. -/
lemma stronglyMeasurable_uncurry_ite {A : Set Ω} (hA : MeasurableSet A) {η : Ω → F}
    (hη : Measurable η) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    StronglyMeasurable (Function.uncurry fun ω y ↦
      if ω ∈ A then φ (inner ℝ (η ω) y) else 0) :=
  (Measurable.ite (measurable_fst hA) (hφ.comp ((hη.comp measurable_fst).inner measurable_snd))
    measurable_const).stronglyMeasurable

/-- The integrand `ω, y ↦ g ω • σ⟪θ₀ ω, y⟫ • y` is jointly measurable. -/
lemma stronglyMeasurable_uncurry_logistic {g : Ω → ℝ} (hg : Measurable g) {θ₀ : Ω → F}
    (hθ₀ : Measurable θ₀) :
    StronglyMeasurable (Function.uncurry fun ω y ↦
      g ω • (logistic (inner ℝ (θ₀ ω) y) • y)) :=
  ((hg.comp measurable_fst).smul
    ((continuous_logistic.measurable.comp ((hθ₀.comp measurable_fst).inner measurable_snd)).smul
      measurable_snd)).stronglyMeasurable

end Fibre

end ConditionalCentering

namespace ConditionalCentering

open ProbabilityTheory

/-! ### Conditional laws given an arbitrary sub-σ-algebra -/

/-- The sample space `Ω` carrying the σ-algebra `m`: the target of the identity map whose
generated σ-algebra is `m`. -/
def SubSigma {Ω : Type*} (_ : MeasurableSpace Ω) : Type _ := Ω

/-- `SubSigma m` carries the σ-algebra `m`. -/
instance {Ω : Type*} (m : MeasurableSpace Ω) : MeasurableSpace (SubSigma m) := m

/-- The identity of `Ω`, typed as a map into `SubSigma m` (so that its type does not collapse to
`Ω → Ω` under unification). -/
def idSub {Ω : Type*} (m : MeasurableSpace Ω) : Ω → SubSigma m := id

/-- The σ-algebra generated by `idSub m` is `m`. -/
theorem comap_idSub {Ω : Type*} (m : MeasurableSpace Ω) :
    @MeasurableSpace.comap Ω (SubSigma m) (idSub m) m = m :=
  MeasurableSpace.comap_id

variable {Ω : Type*} {F : Type*} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]

/-- The **regular conditional distribution** of `X` given the sub-σ-algebra `m`: a kernel from
`(Ω, m)` to `F` such that `ν[f(·, X) | m] ω = ∫ f(ω, x) ∂(condKernelSub m ν X ω)` almost
surely (`condKernelSub_condExp`). It is `condDistrib X (idSub m) ν`, the identity being taken into
`SubSigma m`. -/
noncomputable def condKernelSub (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (ν : Measure Ω)
    [IsFiniteMeasure ν] (X : Ω → F) : @Kernel Ω F m _ :=
  condDistrib (β := SubSigma m) X (idSub m) ν

instance {m m0 : MeasurableSpace Ω} (ν : Measure Ω) [IsFiniteMeasure ν] (X : Ω → F) :
    IsMarkovKernel (condKernelSub m ν X) :=
  inferInstanceAs (IsMarkovKernel (condDistrib (β := SubSigma m) X (idSub m) ν))

section

variable {m m0 : MeasurableSpace Ω} {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → F}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The conditional expectation of `f(·, X)` given `m` is the integral of `f(ω, ·)` against the
regular conditional distribution of `X` given `m`. -/
theorem condKernelSub_condExp [CompleteSpace G] (hm : m ≤ m0) (hX : Measurable X)
    {f : Ω → F → G} (hf : StronglyMeasurable[m.prod inferInstance] (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f ω (X ω)) ν) :
    ν[fun ω ↦ f ω (X ω) | m] =ᵐ[ν]
      fun ω ↦ ∫ x, f ω x ∂condKernelSub m ν X ω := by
  have h := condExp_prod_ae_eq_integral_condDistrib (μ := ν) (X := idSub m)
    (Y := X) (f := Function.uncurry f) (measurable_id'' hm) hX.aemeasurable hf hint
  rwa [comap_idSub] at h

end

end ConditionalCentering

open ProbabilityTheory Filter Topology ConditionalCentering

section Shrink

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The shrinking map `x ↦ x / (1 + ‖x‖)` into the open unit ball. -/
noncomputable def shrink (x : F) : F := (1 + ‖x‖)⁻¹ • x

lemma continuous_shrink : Continuous (shrink : F → F) :=
  ((continuous_const.add continuous_norm).inv₀
    fun x ↦ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').smul continuous_id

lemma norm_shrink_le (x : F) : ‖shrink x‖ ≤ 1 := by
  have hp : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [shrink, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, inv_mul_le_iff₀ hp]
  linarith

lemma inner_shrink (θ x : F) : inner ℝ θ (shrink x) = (1 + ‖x‖)⁻¹ * inner ℝ θ x := by
  rw [shrink, real_inner_smul_right]

end Shrink

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

section Kernel

variable {Ω : Type*}

/-- The regular conditional law of `shrink ∘ X` given the sub-σ-algebra `m`: a Markov kernel
from `(Ω, m)` into the closed unit ball. -/
noncomputable def shrinkKernel (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (ν : Measure Ω)
    [IsFiniteMeasure ν] (X : Ω → F) : @Kernel Ω F m _ :=
  Kernel.map (condKernelSub m ν X) shrink

instance {m m0 : MeasurableSpace Ω} (ν : Measure Ω) [IsFiniteMeasure ν] (X : Ω → F) :
    IsMarkovKernel (shrinkKernel m ν X) :=
  Kernel.IsMarkovKernel.map _ continuous_shrink.measurable

lemma ae_norm_le_one_shrinkKernel {m m0 : MeasurableSpace Ω} (ν : Measure Ω) [IsFiniteMeasure ν]
    (X : Ω → F) (ω : Ω) : ∀ᵐ y ∂shrinkKernel m ν X ω, ‖y‖ ≤ 1 := by
  rw [shrinkKernel, Kernel.map_apply _ continuous_shrink.measurable]
  exact (ae_map_iff continuous_shrink.measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).2 (ae_of_all _ norm_shrink_le)

omit [FiniteDimensional ℝ F] in
/-- A function `f ω (shrink (X ω))` with `f` measurable for `m ⊗ borel` is `m₀`-measurable. -/
lemma stronglyMeasurable_comp_shrink {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {X : Ω → F}
    (hX : Measurable X) {G : Type*} [NormedAddCommGroup G] {f : Ω → F → G}
    (hf : StronglyMeasurable[m.prod inferInstance] (Function.uncurry f)) :
    StronglyMeasurable (fun ω ↦ f ω (shrink (X ω))) :=
  hf.comp_measurable
    (((measurable_id'' hm).prodMk (continuous_shrink.measurable.comp hX)) :
      @Measurable Ω (Ω × F) m0 (m.prod inferInstance) _)

/-- **Transfer to the fibres.** The conditional expectation given `m` of `f (ω, shrink (X ω))` is
the integral of `f (ω, ·)` against the conditional law `shrinkKernel`. -/
theorem condExp_shrinkKernel {m m0 : MeasurableSpace Ω} (hm : m ≤ m0) {ν : Measure Ω}
    [IsFiniteMeasure ν] {X : Ω → F} (hX : Measurable X) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] {f : Ω → F → G}
    (hf : StronglyMeasurable[m.prod inferInstance] (Function.uncurry f))
    (hint : Integrable (fun ω ↦ f ω (shrink (X ω))) ν) :
    ν[fun ω ↦ f ω (shrink (X ω)) | m] =ᵐ[ν] fun ω ↦ ∫ y, f ω y ∂shrinkKernel m ν X ω := by
  have hmap : @Measurable (Ω × F) (Ω × F) (m.prod inferInstance) (m.prod inferInstance)
      (Prod.map id shrink) := (measurable_id (mα := m)).prodMap continuous_shrink.measurable
  have hf' : StronglyMeasurable[m.prod inferInstance]
      (Function.uncurry fun ω x ↦ f ω (shrink x)) := hf.comp_measurable hmap
  filter_upwards [condKernelSub_condExp hm hX hf' hint] with ω hω
  rw [hω, shrinkKernel, Kernel.map_apply _ continuous_shrink.measurable]
  let : MeasurableSpace Ω := m
  exact (integral_map continuous_shrink.measurable.aemeasurable
    hf.of_uncurry_left.aestronglyMeasurable).symm

end Kernel

variable {Ω : Type*}

/-- **The conditional one-period theorem.** Let `m ≤ m₁ ≤ m₀` be σ-algebras of a finite measure
space and `X` an `m₁`-measurable vector (a one-period price increment). If no `m`-measurable
position `θ` has an almost surely nonnegative gain `⟪θ, X⟫` that is not almost surely zero, then
there is an `m₁`-measurable weight `Z` with values in `(0, 1]` such that the increment is fair
under `Z • ν` against every bounded `m`-measurable scalar instrument. -/
public theorem exists_pos_weight_integral_smul_eq_zero {m m1 m0 : MeasurableSpace Ω}
    (hm : m ≤ m1) (hm1 : m1 ≤ m0)
    {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → F} (hX : StronglyMeasurable[m1] X)
    (hNA : ∀ θ : Ω → F, StronglyMeasurable[m] θ → 0 ≤ᵐ[ν] (fun ω ↦ inner ℝ (θ ω) (X ω)) →
      (fun ω ↦ inner ℝ (θ ω) (X ω)) =ᵐ[ν] 0) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[m1] Z ∧ (∀ ω, Z ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ω, 0 < Z ω) ∧ ∀ g : Ω → ℝ, StronglyMeasurable[m] g → (∃ K, ∀ ω, |g ω| ≤ K) →
        ∫ ω, g ω • (Z ω • X ω) ∂ν = 0 := by
  classical
  have hm0 : m ≤ m0 := hm.trans hm1
  have hXm : Measurable X := hX.measurable.mono hm1 le_rfl
  have hρ := ae_norm_le_one_shrinkKernel (m := m) ν X
  -- the sign of a gain is that of the gain against the shrunk vector
  have hinner (θ : F) (ω : Ω) : inner ℝ θ (shrink (X ω)) = (1 + ‖X ω‖)⁻¹ * inner ℝ θ (X ω) :=
    inner_shrink θ (X ω)
  have hc (ω : Ω) : 0 < (1 + ‖X ω‖)⁻¹ := by positivity
  -- Step 1: measurable minimisers of the regularised fibre potentials
  obtain ⟨θ, hθm, hθ⟩ := exists_tikhonovMinimiser (κ := shrinkKernel m ν X) hρ
  -- Step 2: the escape set and its direction
  obtain ⟨A, η, hA, hη, hbd, hAη⟩ := exists_escape_direction hρ hθm hθ
  -- Step 3: the escape set is null, by conditional no arbitrage
  have hnotA : ∀ᵐ ω ∂ν, ω ∉ A := by
    have hAm0 : MeasurableSet[m0] A := hm0 _ hA
    have hηm0 : Measurable η := hη.mono hm0 le_rfl
    -- `1_A ⟪η, Y⟫⁺` vanishes almost surely
    have hnorm1 {ω : Ω} (hω : ω ∈ A) : ‖η ω‖ = 1 := (hAη ω hω).1
    have hb1 (ω : Ω) : ‖(if ω ∈ A then max (inner ℝ (η ω) (shrink (X ω))) 0 else 0 : ℝ)‖ ≤ 1 := by
      by_cases hω : ω ∈ A
      · rw [ite_eq_left hω, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), max_le_iff]
        refine ⟨(le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_), zero_le_one⟩
        rw [hnorm1 hω, one_mul]; exact norm_shrink_le _
      · simp [hω]
    have hint1 : Integrable (fun ω ↦ (if ω ∈ A then max (inner ℝ (η ω) (shrink (X ω))) 0
        else 0 : ℝ)) ν :=
      Integrable.of_bound
        (stronglyMeasurable_comp_shrink hm0 hXm
          (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ max t 0)
            (measurable_id.max measurable_const))).aestronglyMeasurable 1 (ae_of_all _ hb1)
    have hce1 := condExp_shrinkKernel hm0 hXm
      (f := fun ω y ↦ if ω ∈ A then max (inner ℝ (η ω) y) 0 else 0)
      (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ max t 0)
        (measurable_id.max measurable_const)) hint1
    have hfib1 (ω : Ω) : ∫ y, (if ω ∈ A then max (inner ℝ (η ω) y) 0 else 0 : ℝ)
        ∂shrinkKernel m ν X ω = 0 := by
      by_cases hω : ω ∈ A
      · simp only [ite_eq_left hω]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [(hAη ω hω).2.1] with y hy
        simpa using hy
      · simp [hω]
    have hint0 : ∫ ω, (if ω ∈ A then max (inner ℝ (η ω) (shrink (X ω))) 0 else 0 : ℝ) ∂ν = 0 := by
      rw [← integral_condExp hm0, integral_congr_ae (hce1.trans (ae_of_all _ hfib1))]
      simp
    have hz1 := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ by dsimp only; split_ifs <;> simp) hint1).1 hint0
    -- the arbitrage `-η` on `A`
    have hθ'm : StronglyMeasurable[m] (fun ω ↦ if ω ∈ A then -η ω else 0) :=
      (Measurable.ite hA hη.neg measurable_const).stronglyMeasurable
    have hnn : 0 ≤ᵐ[ν] (fun ω ↦ inner ℝ (if ω ∈ A then -η ω else 0) (X ω)) := by
      filter_upwards [hz1] with ω hω
      by_cases hωA : ω ∈ A
      · simp only [ite_eq_left hωA, inner_neg_left, Pi.zero_apply] at hω ⊢
        have h2 : inner ℝ (η ω) (shrink (X ω)) ≤ 0 := (le_max_left _ _).trans (le_of_eq hω)
        rw [hinner] at h2
        have : inner ℝ (η ω) (X ω) ≤ 0 := by
          by_contra hpos
          exact absurd h2 (not_le.2 (mul_pos (hc ω) (not_le.1 hpos)))
        linarith
      · simp [hωA]
    have hzero := hNA _ hθ'm hnn
    -- hence `⟪η, Y⟫ = 0` on `A`, and the fibre `⟪η, y⟫` vanishes
    have hb2 (ω : Ω) : ‖(if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ)‖ ≤ 1 := by
      by_cases hω : ω ∈ A
      · rw [ite_eq_left hω, Real.norm_eq_abs, abs_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [hnorm1 hω, one_mul]; exact norm_shrink_le _
      · simp [hω]
    have hint2 : Integrable (fun ω ↦ (if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ))
        ν :=
      Integrable.of_bound
        (stronglyMeasurable_comp_shrink hm0 hXm
          (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ |t|)
            continuous_abs.measurable)).aestronglyMeasurable 1 (ae_of_all _ hb2)
    have hce2 := condExp_shrinkKernel hm0 hXm
      (f := fun ω y ↦ if ω ∈ A then |inner ℝ (η ω) y| else 0)
      (stronglyMeasurable_uncurry_ite hA hη (φ := fun t ↦ |t|) continuous_abs.measurable) hint2
    have hz2 : (fun ω ↦ (if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ)) =ᵐ[ν] 0 := by
      filter_upwards [hzero] with ω hω
      by_cases hωA : ω ∈ A
      · simp only [ite_eq_left hωA, Pi.zero_apply, inner_neg_left, neg_eq_zero] at hω ⊢
        rw [hinner, hω, mul_zero, abs_zero]
      · simp [hωA]
    have hce2' : ν[fun ω ↦ (if ω ∈ A then |inner ℝ (η ω) (shrink (X ω))| else 0 : ℝ) | m]
        =ᵐ[ν] 0 := (condExp_congr_ae hz2).trans (by rw [condExp_zero])
    filter_upwards [hce2.symm.trans hce2'] with ω hω hωA
    simp only [ite_eq_left hωA, Pi.zero_apply] at hω
    refine (hAη ω hωA).2.2 ?_
    have hbd2 : ∀ᵐ y ∂shrinkKernel m ν X ω, ‖|inner ℝ (η ω) y|‖ ≤ 1 := by
      filter_upwards [hρ ω] with y hy
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hnorm1 hωA, one_mul]; exact hy
    have hI : Integrable (fun y ↦ |inner ℝ (η ω) y|) (shrinkKernel m ν X ω) :=
      Integrable.of_bound ((continuous_abs.comp
        (continuous_const.inner continuous_id)).aestronglyMeasurable) 1 hbd2
    have := (integral_eq_zero_iff_of_nonneg (fun y ↦ abs_nonneg _) hI).1 hω
    filter_upwards [this] with y hy
    simpa using hy
  -- Step 4: the first-order condition without regularisation
  obtain ⟨θ₀, hθ₀m, hθ₀⟩ := exists_measurable_integral_logistic_eq_zero hρ hθm hθ hA hbd
  -- Step 5: the weight
  have hθ₀m1 : Measurable[m1] θ₀ := hθ₀m.mono hm le_rfl
  have hXm1 : Measurable[m1] X := hX.measurable
  have hZm : Measurable[m1] (fun ω ↦ logistic (inner ℝ (θ₀ ω) (shrink (X ω))) *
      (1 + ‖X ω‖)⁻¹) := by
    let : MeasurableSpace Ω := m1
    exact (continuous_logistic.measurable.comp
        (hθ₀m1.inner (continuous_shrink.measurable.comp hXm1))).mul
      (((continuous_const.add continuous_norm).inv₀
        fun x ↦ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').measurable.comp hXm1)
  refine ⟨fun ω ↦ logistic (inner ℝ (θ₀ ω) (shrink (X ω))) * (1 + ‖X ω‖)⁻¹, hZm.stronglyMeasurable,
    fun ω ↦ ⟨(mul_pos (logistic_pos _) (hc ω)).le, ?_⟩, fun ω ↦ mul_pos (logistic_pos _) (hc ω),
    fun g hg ⟨K, hK⟩ ↦ ?_⟩
  · have hc1 : (1 + ‖X ω‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg (X ω)])
    calc _ ≤ 1 * 1 := mul_le_mul (logistic_lt_one _).le hc1 (hc ω).le zero_le_one
      _ = 1 := one_mul 1
  · have hpt (ω : Ω) : g ω • ((logistic (inner ℝ (θ₀ ω) (shrink (X ω))) * (1 + ‖X ω‖)⁻¹) • X ω)
        = g ω • (logistic (inner ℝ (θ₀ ω) (shrink (X ω))) • shrink (X ω)) := by
      rw [mul_smul]; rfl
    simp_rw [hpt]
    have hb3 (ω : Ω) : ‖g ω • (logistic (inner ℝ (θ₀ ω) (shrink (X ω))) • shrink (X ω))‖ ≤ K := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (logistic_pos _)]
      calc |g ω| * (logistic _ * ‖shrink (X ω)‖) ≤ K * (1 * 1) :=
            mul_le_mul (hK ω) (mul_le_mul (logistic_lt_one _).le (norm_shrink_le _)
              (norm_nonneg _) zero_le_one) (mul_nonneg (logistic_pos _).le (norm_nonneg _))
              ((abs_nonneg _).trans (hK ω))
        _ = K := by ring
    have hfm := stronglyMeasurable_uncurry_logistic hg.measurable hθ₀m
    have hint3 : Integrable (fun ω ↦ g ω • (logistic (inner ℝ (θ₀ ω) (shrink (X ω))) •
        shrink (X ω))) ν :=
      Integrable.of_bound (stronglyMeasurable_comp_shrink hm0 hXm hfm).aestronglyMeasurable K
        (ae_of_all _ hb3)
    have hce3 := condExp_shrinkKernel hm0 hXm hfm hint3
    rw [← integral_condExp hm0, integral_congr_ae hce3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hnotA] with ω hωA
    simp only [Pi.zero_apply]
    rw [integral_smul, hθ₀ ω hωA, smul_zero]

end MeasureTheory
