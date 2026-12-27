/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.PetrinSurveyAdjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathEconLibExamples.Econometrics.PetrinCurvature
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Joint demand, supply and survey derivatives

This module covers the derivative of a fixed-weight, profiled criterion over
finite markets and ten conditional ratios. It also proves finite covariance
identities. It assumes a differentiable solution path and the local pricing
equations. Statistical coverage and numerical convergence remain separate.

The application follows the [PyBLP finite-draw specification](https://pyblp.readthedocs.io/en/stable/_notebooks/tutorial/petrin.html)
inspired by Amil Petrin (2002), [Quantifying the Benefits of New Products: The Case of the Minivan](https://doi.org/10.1086/340779),
*Journal of Political Economy* 110(4), 705–729. The results here cover the
calculus for that specification. Welfare counterfactuals are outside the scope.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.PetrinFull
open Matrix
open scoped BigOperators Topology
variable {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype R]

omit [Fintype I] in
/-- Indicator-payoff specialization connects the existing softmax calculus to
individual purchase probabilities. The outside utility remains zero. -/
theorem purchase_derivative [DecidableEq J]
    (δ : ℝ → J → ℝ) (μ : ℝ → I → J → ℝ) (t : ℝ)
    (dδ : J → ℝ) (dμ : I → J → ℝ) (i : I) (j : J)
    (hδ : ∀ k, HasDerivAt (fun x => δ x k) (dδ k) t)
    (hμ : ∀ k, HasDerivAt (fun x => μ x i k) (dμ i k) t) :
    HasDerivAt
      (fun x => MathEconLib.Examples.Econometrics.MixedLogitScore.purchase (δ x) (μ x) i j)
      (∑ k, MathEconLib.Examples.Econometrics.MixedLogitScore.purchase (δ t) (μ t) i k *
        ((if k = j then 1 else 0) -
          MathEconLib.Examples.Econometrics.MixedLogitScore.purchase (δ t) (μ t) i j) *
        (dμ i k + dδ k)) t := by
  simpa [dotProduct] using
    MathEconLib.Examples.Econometrics.MixedLogitScore.hasDerivAt_expectedPayoff
      δ μ t dδ dμ i (fun k => if k = j then 1 else 0) hδ hμ

omit [Fintype I] in
/-- A single price perturbation with common draw-specific slope gives the
usual negative logit price Jacobian entry, including cross-price effects. -/
theorem price_purchase_derivative [DecidableEq J]
    (δ : ℝ → J → ℝ) (μ : ℝ → I → J → ℝ) (t a : ℝ) (i : I) (j k : J)
    (hδ : ∀ l, HasDerivAt (fun x => δ x l) 0 t)
    (hμ : ∀ l, HasDerivAt (fun x => μ x i l) (if l = k then -a else 0) t) :
    let p := MathEconLib.Examples.Econometrics.MixedLogitScore.purchase (δ t) (μ t) i
    HasDerivAt
      (fun x => MathEconLib.Examples.Econometrics.MixedLogitScore.purchase (δ x) (μ x) i j)
      (-a * p j * ((if j = k then 1 else 0) - p k)) t := by
  intro p
  have h := purchase_derivative δ μ t (fun _ => 0)
    (fun _ l => if l = k then -a else 0) i j hδ hμ
  simp only [add_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  convert h using 1
  by_cases hjk : j = k
  · subst k; simp only [ite_true]; dsimp [p]; ring
  · simp only [hjk, Ne.symm hjk, ite_false]; dsimp [p]; ring

/-- Positive-price-sensitivity convention: M is minus the ownership-masked
share-price Jacobian. Fixed weights and ownership can be arbitrary real numbers.
For common draw-specific price slopes, q_j (1[j=k]−q_k) is symmetric in j,k. -/
noncomputable def pricing [DecidableEq J] (w : I → ℝ) (own : Matrix J J ℝ)
    (a : I → ℝ) (q : I → J → ℝ) : Matrix J J ℝ :=
  fun j k => own j k * ∑ i, w i * a i * q i j * ((if j = k then 1 else 0) - q i k)

/-- A firm's pricing block is invertible for a nonempty set of draws with positive weights
and price sensitivities, positive product probabilities, and positive outside mass.
The firm selects its products from the full menu and retains its denominator. -/
theorem firm_pricing_inverse_mul {F : Type*} [Fintype F] [DecidableEq F]
    [Nonempty I] (select : F ↪ J)
    (w a : I → ℝ) (q : I → J → ℝ) (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i)
    (hq : ∀ i j, 0 < q i j) (hout : ∀ i, (∑ j, q i j) < 1) :
    let M := pricing w (fun _ _ => 1) a (fun i j => q i (select j))
    M⁻¹ * M = 1 := by
  classical
  intro M
  have hM : M = (PetrinCurvature.curvature w a q).submatrix select select := by
    ext j k
    simp only [M, pricing, one_mul, Matrix.submatrix_apply, PetrinCurvature.curvature_entry,
      select.injective.eq_iff]
  rw [hM]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (PetrinCurvature.firm_block_isUnit select select.injective w a q hw ha hq hout))

omit [Fintype J] in
/-- All three product-rule terms are retained: the slope and both probabilities
vary. This applies to diagonal and off-diagonal entries, including multiproduct firms. -/
theorem pricing_derivative [DecidableEq J]
    (w : I → ℝ) (own : Matrix J J ℝ) (a : ℝ → I → ℝ)
    (q : ℝ → I → J → ℝ) (da : I → ℝ) (dq : I → J → ℝ) (t : ℝ)
    (ha : ∀ i, HasDerivAt (fun x => a x i) (da i) t)
    (hq : ∀ i j, HasDerivAt (fun x => q x i j) (dq i j) t) (j k : J) :
    HasDerivAt (fun x => pricing w own (a x) (q x) j k)
      (own j k * ∑ i, w i *
        (da i * q t i j * ((if j = k then 1 else 0) - q t i k) +
         a t i * dq i j * ((if j = k then 1 else 0) - q t i k) -
         a t i * q t i j * dq i k)) t := by
  unfold pricing
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  convert (((ha i).const_mul (w i)).mul (hq i j)).mul
    ((hq i k).const_sub (if j = k then 1 else 0)) using 1
  simp only [Pi.mul_apply]
  ring

/-- Differentiation of the Bertrand first-order equations at fixed observed
prices and shares. Existence of differentiable cost and matrix paths is assumed;
linearization is derived, not supplied. -/
theorem cost_linearization
    (M : ℝ → Matrix J J ℝ) (c : ℝ → J → ℝ) (p s dc : J → ℝ)
    (dM : Matrix J J ℝ) (t : ℝ)
    (hM : ∀ j k, HasDerivAt (fun x => M x j k) (dM j k) t)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (dc j) t)
    (heq : ∀ᶠ x in 𝓝 t, M x *ᵥ (p - c x) = s) :
    M t *ᵥ dc = dM *ᵥ (p - c t) := by
  ext j
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (hM j k).mul ((hc k).const_sub (p k)))
  have hz : HasDerivAt (fun x => ∑ k, M x j k * (p k - c x k)) 0 t := by
    apply (hasDerivAt_const t (s j)).congr_of_eventuallyEq
    exact heq.mono fun x hx => congrFun hx j
  have hh := hd.unique hz
  simp only [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib] at hh
  change (∑ k, M t j k * dc k) = ∑ k, dM j k * (p k - c t k)
  linarith

/-- A supplied left inverse gives the unique solution to a linear system. -/
theorem solve_unique [DecidableEq J] (M N : Matrix J J ℝ) (b x : J → ℝ)
    (hinv : N * M = 1) (hx : M *ᵥ x = b) : x = N *ᵥ b := by
  rw [← hx, mulVec_mulVec, hinv, one_mulVec]

/-- Exact derivative of log marginal costs. Positivity is an economic premise;
no clipping/flooring of costs is included in this smooth theorem. -/
theorem log_cost_derivative [DecidableEq J]
    (M : ℝ → Matrix J J ℝ) (N dM : Matrix J J ℝ)
    (c : ℝ → J → ℝ) (p s dc : J → ℝ) (t : ℝ)
    (hM : ∀ j k, HasDerivAt (fun x => M x j k) (dM j k) t)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (dc j) t)
    (heq : ∀ᶠ x in 𝓝 t, M x *ᵥ (p - c x) = s)
    (hinv : N * M t = 1) (hpos : ∀ j, 0 < c t j) (j : J) :
    HasDerivAt (fun x => Real.log (c x j))
      ((N *ᵥ (dM *ᵥ (p - c t))) j / c t j) t := by
  have hdc := solve_unique (M t) N (dM *ᵥ (p - c t)) dc hinv
    (cost_linearization M c p s dc dM t hM hc heq)
  simpa only [hdc] using (hc j).log (ne_of_gt (hpos j))

/-- Compose the entrywise product rule with the cost and log chain rules.
This consumer removes the pricing-linearization premise from the log-cost result. -/
theorem log_cost_from_pricing [DecidableEq J]
    (w : I → ℝ) (own : Matrix J J ℝ) (a : ℝ → I → ℝ)
    (q : ℝ → I → J → ℝ) (da : I → ℝ) (dq : I → J → ℝ)
    (N : Matrix J J ℝ) (c : ℝ → J → ℝ) (p s dc : J → ℝ) (t : ℝ)
    (ha : ∀ i, HasDerivAt (fun x => a x i) (da i) t)
    (hq : ∀ i j, HasDerivAt (fun x => q x i j) (dq i j) t)
    (hc : ∀ j, HasDerivAt (fun x => c x j) (dc j) t)
    (heq : ∀ᶠ x in 𝓝 t, pricing w own (a x) (q x) *ᵥ (p - c x) = s)
    (hinv : N * pricing w own (a t) (q t) = 1)
    (hpos : ∀ j, 0 < c t j) (j : J) :
    let dM : Matrix J J ℝ := fun j k => own j k * ∑ i, w i *
      (da i * q t i j * ((if j = k then 1 else 0) - q t i k) +
       a t i * dq i j * ((if j = k then 1 else 0) - q t i k) -
       a t i * q t i j * dq i k)
    HasDerivAt (fun x => Real.log (c x j))
      ((N *ᵥ (dM *ᵥ (p - c t))) j / c t j) t := by
  intro dM
  exact log_cost_derivative (fun x => pricing w own (a x) (q x)) N dM
    c p s dc t (pricing_derivative w own a q da dq t ha hq) hc heq hinv hpos j

/-- Bread solves are exact algebra. G is moments-by-parameters and W is the
fixed moment weight. N is a left inverse of GᵀWG. -/
theorem bread_identity [DecidableEq K]
    (G : Matrix R K ℝ) (W : Matrix R R ℝ) (N : Matrix K K ℝ)
    (hinv : N * (Gᵀ * W * G) = 1) :
    (N * Gᵀ * W) * G = 1 := by
  simpa only [Matrix.mul_assoc] using hinv

/-- The sandwich is the covariance pushed through the moment-to-parameter map.
This finite matrix identity imposes no distributional or asymptotic claims. -/
theorem sandwich_identity
    (G : Matrix R K ℝ) (W S : Matrix R R ℝ) (N : Matrix K K ℝ) :
    (N * Gᵀ * W) * S * (N * Gᵀ * W)ᵀ =
      N * (Gᵀ * W * S * Wᵀ * G) * Nᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Cluster meat preserves all cross-moment products within each cluster.
Normalization is explicit as an external scalar, to avoid silently choosing
an estimator or degrees-of-freedom correction. -/
noncomputable def clusterMeat (u : I → R → ℝ) : Matrix R R ℝ :=
  fun r s => ∑ i, u i r * u i s

omit [Fintype K] in
/-- Finite clustered sandwich equals the sum of outer products of transformed
cluster scores. This verifies the covariance assembly algebra. -/
theorem clustered_sandwich (L : Matrix K R ℝ) (u : I → R → ℝ) (j k : K) :
    (L * clusterMeat u * Lᵀ) j k =
      ∑ i, (L *ᵥ u i) j * (L *ᵥ u i) k := by
  simp only [Matrix.mul_apply, clusterMeat, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

omit [Fintype K] in
/-- Every assembled cluster variance is nonnegative in exact arithmetic. -/
theorem clustered_variance_nonneg (L : Matrix K R ℝ) (u : I → R → ℝ) (j : K) :
    0 ≤ (L * clusterMeat u * Lᵀ) j j := by
  rw [clustered_sandwich]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Conventional symmetric-weight sandwich form, with symmetry explicit. -/
theorem symmetric_sandwich
    (G : Matrix R K ℝ) (W S : Matrix R R ℝ) (N : Matrix K K ℝ)
    (hW : Wᵀ = W) (hN : Nᵀ = N) :
    (N * Gᵀ * W) * S * (N * Gᵀ * W)ᵀ =
      N * (Gᵀ * W * S * W * G) * N := by
  rw [sandwich_identity, hW, hN]


/-- Along a differentiable coefficient path satisfying the normal equations
at `t`, the coefficient-path response drops out of the fixed quadratic GMM derivative.
Symmetry of `W` suffices for this identity. All moments may be weighted jointly,
including cross-equation and market–survey weights.

For the optimization interpretation, a positive criterion scale `n` and positive
semidefinite `W` make a normal-equation solution a minimizer in the coefficients.
Under these conditions, positive definiteness of `Aᵀ * W * A` gives uniqueness.
These optimization conditions are not assumptions of the derivative identity. -/
theorem profiled_quadratic_derivative
    (W : Matrix K K ℝ) (A : Matrix K R ℝ)
    (y : K → ℝ → ℝ) (b : R → ℝ → ℝ) (dy : K → ℝ) (db : R → ℝ)
    (t n : ℝ) (hW : Wᵀ = W)
    (hy : ∀ k, HasDerivAt (y k) (dy k) t)
    (hb : ∀ r, HasDerivAt (b r) (db r) t)
    (normal : ∀ r, ∑ k, (W *ᵥ (fun l => y l t - ∑ a, A l a * b a t)) k * A k r = 0) :
    HasDerivAt (fun x => n *
      ((fun k => y k x - ∑ r, A k r * b r x) ⬝ᵥ
       (W *ᵥ (fun k => y k x - ∑ r, A k r * b r x))))
      (2 * n * ∑ k, (W *ᵥ (fun l => y l t - ∑ r, A l r * b r t)) k * dy k) t := by
  let z := fun k x => y k x - ∑ r, A k r * b r x
  have hz (k : K) : HasDerivAt (z k) (dy k - ∑ r, A k r * db r) t :=
    (hy k).sub (HasDerivAt.fun_sum fun r _ => (hb r).const_mul (A k r))
  have h := MathEconLib.Examples.Econometrics.QuadraticGMM.hasDerivAt_quadratic W z _ t hz
  have hs (k : K) : ((W + Wᵀ) *ᵥ (fun l => z l t)) k / 2 =
      (W *ᵥ (fun l => z l t)) k := by
    rw [hW, add_mulVec]
    change ((W *ᵥ (fun l => z l t)) k + (W *ᵥ (fun l => z l t)) k) / 2 = _
    ring
  simp_rw [hs] at h
  rw [MathEconLib.Examples.Econometrics.MixedLogitAutomobile.profile_pairing
    A _ dy db normal] at h
  convert h.mul_const (2 * n) using 1
  · funext x
    dsimp [z]
    ring
  · ring

/-- Normal equations follow from the linear IV coefficient solve. -/
theorem normal_of_coefficient_solve (A : Matrix K R ℝ) (W : Matrix K K ℝ)
    (y : K → ℝ) (b : R → ℝ)
    (hsolve : (Aᵀ * W * A) *ᵥ b = (Aᵀ * W) *ᵥ y) :
    ∀ r, ∑ k, (W *ᵥ (y - A *ᵥ b)) k * A k r = 0 := by
  have h : Aᵀ *ᵥ (W *ᵥ (y - A *ᵥ b)) = 0 := by
    rw [mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      hsolve, sub_self]
  intro r
  simpa [mulVec, dotProduct, mul_comm] using congrFun h r

variable {T : Type*} [Fintype T]
variable {P : T → Type*} [∀ m, Fintype (P m)]
open MathEconLib.Examples.Econometrics.MixedLogitScore
open MathEconLib.Examples.Econometrics.PetrinSurveyAdjoint

/-- Aggregate a first-choice payoff numerator across markets. -/
noncomputable def marketSurveyNumerator
    (w : T → I → ℝ) (reward : (m : T) → I → P m → ℝ)
    (δ : (m : T) → ℝ → P m → ℝ) (μ : (m : T) → ℝ → I → P m → ℝ) (x : ℝ) : ℝ :=
  ∑ m, ∑ i, w m i * (purchase (δ m x) (μ m x) i ⬝ᵥ reward m i)

/-- Its direction includes both the taste and inverted-utility responses. -/
noncomputable def marketSurveyDirection
    (w : T → I → ℝ) (reward : (m : T) → I → P m → ℝ)
    (δ : (m : T) → ℝ → P m → ℝ) (μ : (m : T) → ℝ → I → P m → ℝ)
    (dδ : (m : T) → P m → ℝ) (dμ : (m : T) → I → P m → ℝ) (t : ℝ) : ℝ :=
  ∑ m, ((∑ i, payoffGradient (w m) (purchase (δ m t) (μ m t)) (reward m) i ⬝ᵥ dμ m i) +
    (fun j => ∑ i, payoffGradient (w m) (purchase (δ m t) (μ m t)) (reward m) i j) ⬝ᵥ dδ m)

/-- This is actual logit calculus, summed across markets. -/
theorem market_survey_numerator_derivative
    (w : T → I → ℝ) (reward : (m : T) → I → P m → ℝ)
    (δ : (m : T) → ℝ → P m → ℝ) (μ : (m : T) → ℝ → I → P m → ℝ)
    (dδ : (m : T) → P m → ℝ) (dμ : (m : T) → I → P m → ℝ) (t : ℝ)
    (hδ : ∀ m j, HasDerivAt (fun x => δ m x j) (dδ m j) t)
    (hμ : ∀ m i j, HasDerivAt (fun x => μ m x i j) (dμ m i j) t) :
    HasDerivAt (marketSurveyNumerator w reward δ μ)
      (marketSurveyDirection w reward δ μ dδ dμ t) t := by
  exact HasDerivAt.fun_sum fun m _ =>
    hasDerivAt_surveyNumerator (δ m) (μ m) t (dδ m) (dμ m) (w m) (reward m) (hδ m) (hμ m)

/-- A survey denominator may combine market-specific class-purchase masks and
household group masses, covering the two denominator kinds in the ten ratios. -/
noncomputable def marketSurveyMass
    (w base : T → I → ℝ) (mask : (m : T) → P m → ℝ)
    (δ : (m : T) → ℝ → P m → ℝ) (μ : (m : T) → ℝ → I → P m → ℝ) (x : ℝ) : ℝ :=
  ∑ m, surveyMass (w m) (base m) (mask m) (purchase (δ m x) (μ m x))

/-- Exact share inversion makes the aggregate conditioning mass locally fixed. -/
theorem market_survey_mass_fixed
    (w base : T → I → ℝ) (mask s : (m : T) → P m → ℝ)
    (δ : (m : T) → ℝ → P m → ℝ) (μ : (m : T) → ℝ → I → P m → ℝ) (t D : ℝ)
    (hshare : ∀ᶠ x in 𝓝 t, ∀ m j, ∑ i, w m i * purchase (δ m x) (μ m x) i j = s m j)
    (hD : (∑ m, ((∑ i, w m i * base m i) + ∑ j, mask m j * s m j)) = D) :
    ∀ᶠ x in 𝓝 t, marketSurveyMass w base mask δ μ x = D := by
  apply hshare.mono
  intro x hx
  unfold marketSurveyMass
  simpa only [surveyMass_eq_observed (hshare := hx _)] using hD

/-- Target-minus-model ratio-residual calculus uses the actual numerator derivative and
the denominator identity; targets and integration weights are fixed. This lower-level
identity uses Lean's totalized division, so it also holds at `D = 0`. An economic
conditional ratio requires positive mass, supplied explicitly by
`joint_profiled_ten_ratio_GMM`. -/
theorem market_survey_ratio_derivative
    (w base : T → I → ℝ) (mask s : (m : T) → P m → ℝ) (reward : (m : T) → I → P m → ℝ)
    (δ : (m : T) → ℝ → P m → ℝ) (μ : (m : T) → ℝ → I → P m → ℝ)
    (dδ : (m : T) → P m → ℝ) (dμ : (m : T) → I → P m → ℝ) (t D target : ℝ)
    (hδ : ∀ m j, HasDerivAt (fun x => δ m x j) (dδ m j) t)
    (hμ : ∀ m i j, HasDerivAt (fun x => μ m x i j) (dμ m i j) t)
    (hshare : ∀ᶠ x in 𝓝 t, ∀ m j, ∑ i, w m i * purchase (δ m x) (μ m x) i j = s m j)
    (hD : (∑ m, ((∑ i, w m i * base m i) + ∑ j, mask m j * s m j)) = D) :
    HasDerivAt (fun x => target - marketSurveyNumerator w reward δ μ x /
      marketSurveyMass w base mask δ μ x)
      (-(marketSurveyDirection w reward δ μ dδ dμ t / D)) t := by
  apply (((market_survey_numerator_derivative w reward δ μ dδ dμ t hδ hμ).div_const D).const_sub
    target).congr_of_eventuallyEq
  exact (market_survey_mass_fixed w base mask s δ μ t D hshare hD).mono
    fun x hx => by dsimp only; rw [hx]

/-- The linear coefficients enter the market residuals directly. The survey rows
are zero, but market–survey cross weights can change the coefficient fit through
the normal equations. -/
noncomputable def augmentedDesign (A : Matrix K R ℝ) : Matrix (K ⊕ Fin 10) R ℝ :=
  fun k r => Sum.elim (fun j => A j r) (fun _ => 0) k

/-- Joint estimator composition. The market block is the instrument-weighted
sum of utilities and log marginal costs, and the survey block has exactly ten
first-choice ratios. The criterion is n gᵀWg, as in the implementation.

Purchase, pricing-matrix, and log-cost derivatives are derived from the primitive
paths and the local Bertrand equations.
The differentiable coefficient path satisfies the full weighted normal equations
at `t`, which remove its derivative contribution. Symmetry of `W` suffices for
this derivative identity; the optimization conditions are described in
`profiled_quadratic_derivative`. Positivity of every survey denominator is explicit. -/
theorem joint_profiled_ten_ratio_GMM [∀ m, DecidableEq (P m)]
    (δ : (m : T) → ℝ → P m → ℝ) (μ : (m : T) → ℝ → I → P m → ℝ)
    (c : (m : T) → ℝ → P m → ℝ) (a : T → ℝ → I → ℝ)
    (da : T → I → ℝ) (own N : (m : T) → Matrix (P m) (P m) ℝ) (p s dδ dc : (m : T) → P m → ℝ)
    (dμ : (m : T) → I → P m → ℝ) (w : T → I → ℝ)
    (base : Fin 10 → T → I → ℝ) (mask : Fin 10 → (m : T) → P m → ℝ)
    (reward : Fin 10 → (m : T) → I → P m → ℝ) (target : Fin 10 → ℝ)
    (D : Fin 10 → {v : ℝ // 0 < v}) (ZD ZS : K → (m : T) → P m → ℝ)
    (A : Matrix K R ℝ) (W : Matrix (K ⊕ Fin 10) (K ⊕ Fin 10) ℝ)
    (b : R → ℝ → ℝ) (db : R → ℝ) (t n : ℝ)
    (hδ : ∀ m j, HasDerivAt (fun x => δ m x j) (dδ m j) t)
    (hμ : ∀ m i j, HasDerivAt (fun x => μ m x i j) (dμ m i j) t)
    (hc : ∀ m j, HasDerivAt (fun x => c m x j) (dc m j) t)
    (ha : ∀ m i, HasDerivAt (fun x => a m x i) (da m i) t)
    (hpricing : ∀ m, ∀ᶠ x in 𝓝 t,
      pricing (w m) (own m) (a m x) (purchase (δ m x) (μ m x)) *ᵥ (p m - c m x) = s m)
    (hinv : ∀ m, N m * pricing (w m) (own m) (a m t) (purchase (δ m t) (μ m t)) = 1)
    (hpos : ∀ m j, 0 < c m t j)
    (hshare : ∀ᶠ x in 𝓝 t, ∀ m j, ∑ i, w m i * purchase (δ m x) (μ m x) i j = s m j)
    (hD : ∀ r, (∑ m, ((∑ i, w m i * base r m i) + ∑ j, mask r m j * s m j)) = (D r).val)
    (hW : Wᵀ = W) (hb : ∀ r, HasDerivAt (b r) (db r) t) :
    let q := fun m x => purchase (δ m x) (μ m x)
    let dq := fun m i j => ∑ k, q m t i k * ((if k = j then 1 else 0) - q m t i j) *
      (dμ m i k + dδ m k)
    let dM : (m : T) → Matrix (P m) (P m) ℝ := fun m j k => own m j k * ∑ i, w m i *
      (da m i * q m t i j * ((if j = k then 1 else 0) - q m t i k) +
       a m t i * dq m i j * ((if j = k then 1 else 0) - q m t i k) -
       a m t i * q m t i j * dq m i k)
    let y : (K ⊕ Fin 10) → ℝ → ℝ := fun k x => Sum.elim
      (fun k => ∑ m, ∑ j, (ZD k m j * δ m x j + ZS k m j * Real.log (c m x j)))
      (fun r => target r - marketSurveyNumerator w (reward r) δ μ x /
        marketSurveyMass w (base r) (mask r) δ μ x) k
    let dy : (K ⊕ Fin 10) → ℝ := Sum.elim
      (fun k => ∑ m, ∑ j, (ZD k m j * dδ m j + ZS k m j *
        ((N m *ᵥ (dM m *ᵥ (p m - c m t))) j / c m t j)))
      (fun r => -(marketSurveyDirection w (reward r) δ μ dδ dμ t / (D r).val))
    let residual := fun k x => y k x - ∑ r, augmentedDesign A k r * b r x
    (∀ r, ∑ k, (W *ᵥ (fun l => residual l t)) k * augmentedDesign A k r = 0) →
    HasDerivAt (fun x => n * ((fun k => residual k x) ⬝ᵥ (W *ᵥ (fun k => residual k x))))
      (2 * n * ∑ k, (W *ᵥ (fun l => residual l t)) k * dy k) t := by
  intro q dq dM y dy residual normal
  apply profiled_quadratic_derivative W (augmentedDesign A) y b dy db t n hW _ hb normal
  intro k
  cases k with
  | inl k =>
    dsimp only [y, dy, Sum.elim]
    apply HasDerivAt.fun_sum
    intro m _
    apply HasDerivAt.fun_sum
    intro j _
    have hq (i j) : HasDerivAt (fun x => q m x i j) (dq m i j) t :=
      purchase_derivative (δ m) (μ m) t (dδ m) (dμ m) i j (hδ m) (hμ m i)
    exact ((hδ m j).const_mul (ZD k m j)).add
      ((log_cost_derivative (fun x => pricing (w m) (own m) (a m x) (q m x))
        (N m) (dM m) (c m) (p m) (s m) (dc m) t
        (pricing_derivative (w m) (own m) (a m) (q m) (da m) (dq m) t (ha m) hq)
        (hc m) (hpricing m) (hinv m) (hpos m) j).const_mul (ZS k m j))
  | inr r =>
    exact market_survey_ratio_derivative w (base r) (mask r) s (reward r) δ μ dδ dμ
      t (D r).val (target r) hδ hμ hshare (hD r)

/-- Share-matching calculus and a left inverse identify the utility response
used by the joint criterion. Existence of a smooth share-inverting path remains
an explicit premise; the derivative equation and its unique solution follow. -/
theorem demand_response_unique [DecidableEq J]
    (δ : ℝ → J → ℝ) (μ : ℝ → I → J → ℝ) (t : ℝ)
    (dδ : J → ℝ) (dμ : I → J → ℝ) (w : I → ℝ) (s : J → ℝ)
    (NA : Matrix J J ℝ)
    (hδ : ∀ j, HasDerivAt (fun x => δ x j) (dδ j) t)
    (hμ : ∀ i j, HasDerivAt (fun x => μ x i j) (dμ i j) t)
    (hshare : ∀ᶠ x in 𝓝 t, ∀ j, ∑ i, w i * purchase (δ x) (μ x) i j = s j) :
    let H := fun j => payoffGradient w (purchase (δ t) (μ t))
      (fun _ k => if k = j then 1 else 0)
    let A : Matrix J J ℝ := Matrix.of fun j k => ∑ i, H j i k
    let forcing := fun j => ∑ i, H j i ⬝ᵥ dμ i
    NA * A = 1 → dδ = -(NA *ᵥ forcing) := by
  intro H A forcing hinv
  have hd : A *ᵥ dδ = -forcing :=
    linearized_share_equation δ μ t dδ dμ w s hδ hμ hshare
  simpa only [mulVec_neg] using solve_unique A NA (-forcing) dδ hinv hd

omit [Fintype K] in
/-- Any normalization of the centering correction also cancels. In particular,
pooled second moments may use the reciprocal number of markets here. -/
theorem ratio_covariance_centering_scaled (r : Matrix K R ℝ) (S : Matrix R R ℝ)
    (part : R → ℝ) (scale : ℝ) (hzero : r *ᵥ part = 0) :
    r * (S - scale • vecMulVec part part) * rᵀ = r * S * rᵀ := by
  rw [Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec, hzero, zero_vecMulVec,
    smul_zero, sub_zero]

omit [Fintype K] in
/-- If a residual Jacobian annihilates the population parts vector, centering
the parts covariance has exactly no effect after the ratio transformation. -/
theorem ratio_covariance_centering (r : Matrix K R ℝ) (S : Matrix R R ℝ)
    (part : R → ℝ) (hzero : r *ᵥ part = 0) :
    r * (S - vecMulVec part part) * rᵀ = r * S * rᵀ := by
  simpa only [one_smul] using ratio_covariance_centering_scaled r S part 1 hzero

/-- A ratio's Jacobian annihilates its own numerator/denominator parts vector.
A fixed target subtracts a constant and does not alter this Jacobian. -/
theorem ratio_jacobian_annihilates_parts (num den : ℝ) (hden : den ≠ 0) :
    (-num / den ^ 2) * den + (1 / den) * num = 0 := by
  field_simp
  ring

/-- For positive conditioning masses, this is the implementation's 10-by-20
Jacobian for target-minus-model ratios, with numerator parts first and denominator
parts second. At zero mass Lean's totalized division gives a zero row; the
companion implementation rejects that input. -/
noncomputable def surveyResidualJacobian (num den : Fin 10 → ℝ) :
    Matrix (Fin 10) (Fin 10 ⊕ Fin 10) ℝ :=
  fun j => Sum.elim (fun k => if k = j then -1 / den j else 0)
    (fun k => if k = j then (num j / den j) / den j else 0)

/-- Each target-minus-model ratio Jacobian row annihilates the pooled parts. -/
theorem survey_jacobian_annihilates_parts (num den : Fin 10 → ℝ)
    (hden : ∀ j, den j ≠ 0) :
    surveyResidualJacobian num den *ᵥ Sum.elim num den = 0 := by
  ext j
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, surveyResidualJacobian,
    Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.zero_apply]
  field_simp [hden j]
  ring

/-- Centered versus uncentered survey covariance gives exactly the same
10-by-10 ratio covariance at the pooled parts; this is finite exact algebra. -/
theorem survey_covariance_centering (num den : Fin 10 → ℝ) (scale : ℝ)
    (S : Matrix (Fin 10 ⊕ Fin 10) (Fin 10 ⊕ Fin 10) ℝ)
    (hden : ∀ j, den j ≠ 0) :
    let r := surveyResidualJacobian num den
    let part := Sum.elim num den
    r * (S - scale • vecMulVec part part) * rᵀ = r * S * rᵀ := by
  exact ratio_covariance_centering_scaled _ _ _ scale
    (survey_jacobian_annihilates_parts num den hden)

end MathEconLib.Examples.Econometrics.PetrinFull
