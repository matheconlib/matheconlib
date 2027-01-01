/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Statistics.SimplexLeastSquares
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic programs on the simplex: applications and boundary cases

Mean-variance choice without short sales, and the fits when predictors coincide, before or after
profiling out controls. When fits are tied, the estimate for other outcomes can differ across them.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Optimization MathEconLib.Statistics

namespace SimplexLeastSquaresTest

section MeanVariance

variable {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} {γ : ℝ}

/-- Half the risk-adjusted variance of a portfolio. -/
noncomputable def risk (S : Matrix ι ι ℝ) (γ : ℝ) : QuadraticMap ℝ (ι → ℝ) ℝ := by
  classical exact (γ / 2) • (Matrix.toBilin' S).toQuadraticMap

/-- Minus the mean return of a portfolio. -/
noncomputable def meanCost (m : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ := -Fintype.linearCombination ℝ m

theorem risk_apply (f : ι → ℝ) : risk S γ f = γ / 2 * (f ⬝ᵥ S.mulVec f) := by
  simp [risk, Matrix.toBilin'_apply']

theorem meanCost_apply (m f : ι → ℝ) : meanCost m f = -(f ⬝ᵥ m) := by
  simp [meanCost, Fintype.linearCombination_apply, dotProduct]

theorem risk_nonneg (hS : S.PosSemidef) (hγ : 0 ≤ γ) (f : ι → ℝ) : 0 ≤ risk S γ f := by
  rw [risk_apply]
  exact mul_nonneg (by linarith) (by simpa using hS.dotProduct_mulVec_nonneg f)

/-- The partial derivatives are minus the risk-adjusted marginal returns. -/
theorem partialDeriv_risk [DecidableEq ι] (hS : S.PosSemidef) (m : ι → ℝ) (w : FinDist ι) (i : ι) :
    SimplexQuadratic.partialDeriv (risk S γ) (meanCost m) w i =
      -(m i - γ * S.mulVec w.pmf i) := by
  have hsymm (f g : ι → ℝ) : f ⬝ᵥ S.mulVec g = g ⬝ᵥ S.mulVec f := by
    have ht : S.transpose = S := by simpa using hS.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]
  rw [SimplexQuadratic.partialDeriv, QuadraticMap.slope_apply, QuadraticMap.polar, risk_apply,
    risk_apply, risk_apply, meanCost_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, hsymm w.pmf (Pi.single i 1)]
  simp only [single_dotProduct, one_mul]
  ring

/-- Mean-variance choice without short sales: a portfolio is optimal iff risk-adjusted marginal
returns are equal across the assets held and no higher for the others. The covariance matrix may
be singular. -/
theorem meanVariance (hS : S.PosSemidef) (m : ι → ℝ) (hγ : 0 ≤ γ) (w : FinDist ι) :
    (∀ v : FinDist ι, v.pmf ⬝ᵥ m - γ / 2 * (v.pmf ⬝ᵥ S.mulVec v.pmf) ≤
        w.pmf ⬝ᵥ m - γ / 2 * (w.pmf ⬝ᵥ S.mulVec w.pmf)) ↔
      ∃ t, ∀ i, m i - γ * S.mulVec w.pmf i ≤ t ∧
        (0 < w.pmf i → m i - γ * S.mulVec w.pmf i = t) := by
  classical
  have h := SimplexQuadratic.forall_le_iff_exists (Q := risk S γ) (c := meanCost m) (w := w)
    fun _ ↦ risk_nonneg hS hγ _
  simp only [risk_apply, meanCost_apply, partialDeriv_risk hS] at h
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := h.1 fun v ↦ by linarith [hw v]
    exact ⟨-t, fun i ↦ ⟨by linarith [(ht i).1], fun hi ↦ by linarith [(ht i).2 hi]⟩⟩
  · rintro ⟨t, ht⟩ v
    have := h.2 ⟨-t, fun i ↦ ⟨by linarith [(ht i).1], fun hi ↦ by linarith [(ht i).2 hi]⟩⟩ v
    linarith

/-- The gap for a portfolio: no other one improves mean-variance utility by more than the largest
risk-adjusted marginal return minus the average one over the portfolio. -/
theorem meanVariance_le_add_gap (hS : S.PosSemidef) (m : ι → ℝ) (hγ : 0 ≤ γ) (w v : FinDist ι) :
    v.pmf ⬝ᵥ m - γ / 2 * (v.pmf ⬝ᵥ S.mulVec v.pmf) ≤
      w.pmf ⬝ᵥ m - γ / 2 * (w.pmf ⬝ᵥ S.mulVec w.pmf) +
        ((⨆ i, (m i - γ * S.mulVec w.pmf i)) - w.expect fun i ↦ m i - γ * S.mulVec w.pmf i) := by
  classical
  have h := SimplexQuadratic.add_le_add_gap (Q := risk S γ) (c := meanCost m) (w := w)
    (fun _ ↦ risk_nonneg hS hγ _) v
  have hg : SimplexQuadratic.gap (risk S γ) (meanCost m) w =
      (⨆ i, (m i - γ * S.mulVec w.pmf i)) - w.expect fun i ↦ m i - γ * S.mulVec w.pmf i := by
    have hi : ⨅ i, -(m i - γ * S.mulVec w.pmf i) = -⨆ i, (m i - γ * S.mulVec w.pmf i) := by
      rw [iInf, iSup, ← Real.sInf_neg, ← Set.image_neg_eq_neg, ← Set.range_comp]
      rfl
    have he : w.expect (fun i ↦ -(m i - γ * S.mulVec w.pmf i)) =
        -w.expect fun i ↦ m i - γ * S.mulVec w.pmf i := by
      simp only [FinDist.expect_eq_sum, smul_neg, Finset.sum_neg_distrib]
    rw [SimplexQuadratic.gap, funext (partialDeriv_risk hS m w), hi, he]
    ring
  rw [hg] at h
  simp only [risk_apply, meanCost_apply] at h
  linarith

end MeanVariance

/-- Zero ridge, identical predictors, and equal costs: every weight vector is a fit. -/
example (v w : FinDist Bool) :
    SimplexLeastSquares.loss (fun _ ↦ (1 : ℝ)) 0 0 0 v =
      SimplexLeastSquares.loss (fun _ ↦ (1 : ℝ)) 0 0 0 w := by
  have h (u : FinDist Bool) : u.expect (0 : Bool → ℝ) = 0 := u.expect_const 0
  simp [SimplexLeastSquares.loss, h, FinDist.expect_const]

/-- Zero ridge and identical predictors, but unequal costs: the cheaper predictor is the only fit.
So neither a positive ridge nor affine independence is necessary for unique weights. -/
example (w : FinDist Bool) :
    (∀ v, SimplexLeastSquares.loss (fun _ ↦ (1 : ℝ)) 0 (fun i : Bool ↦ if i then 1 else 0) 0 w ≤
        SimplexLeastSquares.loss (fun _ ↦ (1 : ℝ)) 0 (fun i : Bool ↦ if i then 1 else 0) 0 v) ↔
      w = FinDist.pure false := by
  have h (u : FinDist Bool) : SimplexLeastSquares.loss (fun _ ↦ (1 : ℝ)) 0
      (fun i : Bool ↦ if i then 1 else 0) 0 u = 1 + u.pmf true := by
    have h1 : u.expect (fun _ : Bool ↦ (1 : ℝ)) = 1 := u.expect_const 1
    have h2 : u.expect (fun i : Bool ↦ if i then (1 : ℝ) else 0) = u.pmf true := by
      simp [FinDist.expect_eq_sum]
    rw [SimplexLeastSquares.loss, h1, h2]
    simp
  have hp : (FinDist.pure false : FinDist Bool).pmf true = 0 := by simp
  simp only [h]
  constructor
  · intro hw
    have h0 : w.pmf true = 0 :=
      le_antisymm (by linarith [hw (FinDist.pure false)]) (w.nonneg true)
    have h1 := w.sum_one
    have h2 := (FinDist.pure false : FinDist Bool).sum_one
    rw [Fintype.sum_bool, h0, zero_add] at h1
    rw [Fintype.sum_bool, hp, zero_add] at h2
    refine Subtype.ext (funext fun i ↦ ?_)
    cases i
    · exact h1.trans h2.symm
    · exact h0.trans hp.symm
  · rintro rfl v
    linarith [v.nonneg true]

/-- The predictors `0` and `1` are affinely independent, but with one observation and a free
intercept every weight vector fits exactly. Uniqueness after profiling concerns the residualized
predictors, which coincide here. -/
example (y : ℝ) (w : FinDist Bool) :
    ∃ a : ℝ, ‖y - w.expect (fun i ↦ if i then (1 : ℝ) else 0) - a‖ ^ 2 = 0 :=
  ⟨_, by rw [sub_self, norm_zero, zero_pow two_ne_zero]⟩

/-- A penalty on the difference between two adjacent weights enters by extending the predictors. -/
example (x : Bool → ℝ) (y lam : ℝ) (w : FinDist Bool) :
    SimplexLeastSquares.loss (fun i ↦ WithLp.toLp 2 (x i, if i then lam else -lam))
        (WithLp.toLp 2 (y, (0 : ℝ))) 0 0 w =
      SimplexLeastSquares.loss x y 0 0 w + (lam * (w.pmf true - w.pmf false)) ^ 2 := by
  rw [SimplexLeastSquares.loss_toLp_prod, Real.norm_eq_abs, sq_abs]
  congr 2
  simp [FinDist.expect_eq_sum]
  ring

/-- The form `x₁² - x₂²` is indefinite, but zero along differences of weights on two points. -/
def difference : QuadraticMap ℝ (Bool → ℝ) ℝ :=
  QuadraticMap.weightedSumSquares ℝ fun i : Bool ↦ if i then (1 : ℝ) else -1

/-- With the linear cost `-2 x₁`, the objective is `-1` at all weights on two points. -/
theorem difference_add_eq (w : FinDist Bool) :
    difference w.pmf + ((-2 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Bool ↦ ℝ) true) w.pmf =
      -1 := by
  have h := w.sum_one
  rw [Fintype.sum_bool] at h
  simp only [difference, QuadraticMap.weightedSumSquares_apply, Fintype.sum_bool, smul_eq_mul,
    LinearMap.smul_apply, LinearMap.proj_apply, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (w.pmf true - w.pmf false - 1) * h

theorem difference_sub (v w : FinDist Bool) : difference (v.pmf - w.pmf) = 0 := by
  have h := w.sum_one
  have h' := v.sum_one
  rw [Fintype.sum_bool] at h h'
  simp only [difference, QuadraticMap.weightedSumSquares_apply, Fintype.sum_bool, smul_eq_mul,
    Pi.sub_apply, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (v.pmf true - w.pmf true - v.pmf false + w.pmf false) * (h' - h)

/-- Describing all minimizers by equal linear costs needs a form that is nonnegative everywhere.
Here the form is nonnegative along feasible differences, and both unit weights are optimal, but
their linear costs are `-2` and `0`. -/
example : ∃ (Q : QuadraticMap ℝ (Bool → ℝ) ℝ) (c : (Bool → ℝ) →ₗ[ℝ] ℝ) (v w : FinDist Bool),
    (∀ u : FinDist Bool, 0 ≤ Q (u.pmf - w.pmf)) ∧
      (∀ u : FinDist Bool, Q w.pmf + c w.pmf ≤ Q u.pmf + c u.pmf) ∧
      (∀ u : FinDist Bool, Q v.pmf + c v.pmf ≤ Q u.pmf + c u.pmf) ∧ c v.pmf ≠ c w.pmf := by
  refine ⟨difference, (-2 : ℝ) • LinearMap.proj (R := ℝ) (φ := fun _ : Bool ↦ ℝ) true,
    FinDist.pure true, FinDist.pure false, fun u ↦ (difference_sub u _).ge, fun u ↦ ?_,
    fun u ↦ ?_, ?_⟩
  · rw [difference_add_eq, difference_add_eq]
  · rw [difference_add_eq, difference_add_eq]
  · have h1 := (FinDist.pure_apply true true).trans (ite_eq_left rfl)
    have h2 := (FinDist.pure_apply false true).trans (ite_eq_right (by decide))
    change (-2 : ℝ) * FinDist.pure true true ≠ -2 * FinDist.pure false true
    rw [h1, h2]
    norm_num

section TiedFits

open SimplexLeastSquares

/-- Duplicate pretreatment predictors with different later outcomes. Every weight vector is a fit
with gap zero and the same fitted value, yet the later weighted average can be anywhere in
`[0, 1]`. -/
example (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : FinDist Bool,
      (∀ v : FinDist Bool, loss (fun _ ↦ (1 : ℝ)) 1 0 0 w ≤
          loss (fun _ ↦ (1 : ℝ)) 1 0 0 v) ∧
        gap (fun _ ↦ (1 : ℝ)) 1 0 0 w = 0 ∧ w.expect (fun _ ↦ (1 : ℝ)) = 1 ∧
        w.expect (fun i ↦ if i then (1 : ℝ) else 0) = t := by
  have h0 (u : FinDist Bool) : u.expect (0 : Bool → ℝ) = 0 := u.expect_const 0
  let w : FinDist Bool := ⟨fun i ↦ if i then t else 1 - t, by
    constructor
    · intro i
      cases i
      · simpa using ht.2
      · simpa using ht.1
    · simp⟩
  have hw (v : FinDist Bool) : loss (fun _ ↦ (1 : ℝ)) 1 0 0 w ≤ loss (fun _ ↦ (1 : ℝ)) 1 0 0 v := by
    simp [loss, h0, FinDist.expect_const]
  refine ⟨w, hw, (forall_loss_le_iff_gap_eq_zero fun _ ↦ le_rfl).1 hw, FinDist.expect_const w 1, ?_⟩
  rw [FinDist.expect_eq_sum, Fintype.sum_bool]
  change t • (1 : ℝ) + (1 - t) • (0 : ℝ) = t
  simp

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ι → E}
  {y : E} {c r : ι → ℝ} {w : FinDist ι}

/-- The estimates reported by all fits, given one fit: a linear image of an explicit set of
weights. -/
theorem image_expect_fits (hr : ∀ i, 0 ≤ r i) (h : ∀ u, loss x y c r w ≤ loss x y c r u)
    (z : ι → ℝ) :
    (fun v : FinDist ι ↦ v.expect z) '' {v | ∀ u, loss x y c r v ≤ loss x y c r u} =
      (fun v : FinDist ι ↦ v.expect z) '' {v | v.expect x = w.expect x ∧
        (∀ i, 0 < r i → v.pmf i = w.pmf i) ∧ v.expect c = w.expect c} := by
  simp only [forall_loss_le_iff_of_forall_loss_le hr h]

/-- Stopping early, for one later outcome that is an affine function of the predictors. -/
theorem sq_expect_sub_le (hr : ∀ i, 0 ≤ r i) {v : FinDist ι}
    (h : ∀ u, loss x y c r v ≤ loss x y c r u) (b : ℝ) (g : E) :
    (v.expect (fun i ↦ b + inner ℝ g (x i)) - w.expect fun i ↦ b + inner ℝ g (x i)) ^ 2 ≤
      ‖g‖ ^ 2 * gap x y c r w := by
  simpa using sq_norm_expect_sub_le_gap (w := w) hr h b (innerSL ℝ g)

/-- Stopping early, for a path of later outcomes: the bound holds for the largest error over the
dates. -/
example {T : Type*} [Fintype T] (hr : ∀ i, 0 ≤ r i) {v : FinDist ι}
    (h : ∀ u, loss x y c r v ≤ loss x y c r u) (b : T → ℝ) (L : E →L[ℝ] T → ℝ) :
    ‖v.expect (fun i ↦ b + L (x i)) - w.expect fun i ↦ b + L (x i)‖ ^ 2 ≤
      ‖L‖ ^ 2 * gap x y c r w :=
  sq_norm_expect_sub_le_gap hr h b L

end TiedFits

section FrischWaughLovell

open LinearRegression

/-- Without a constraint or a penalty, profiling is the Frisch–Waugh–Lovell theorem
`LinearRegression.frisch_waugh_lovell`. -/
theorem frisch_waugh_lovell_of_profile {A B E : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : A →ₗ[ℝ] E)
    (X : B →ₗ[ℝ] E) [C.range.HasOrthogonalProjection] (y : E) (b : B) :
    (∃ a, IsLeastSquaresCoeff (C.coprod X) y (a, b)) ↔
      IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) (residualMaker C y) b := by
  have hsq (u v : E) : ‖u‖ ≤ ‖v‖ ↔ ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg u) (norm_nonneg v)).symm
  have h (a : A) := isMinOn_profile_iff C (fun b ↦ y - X b) 0 (a := a) (Set.mem_univ b)
  have hl (a : A) : IsLeastSquaresCoeff (C.coprod X) y (a, b) ↔
      IsMinOn (fun p : A × B ↦ ‖y - X p.2 - C p.1‖ ^ 2 + (0 : B → ℝ) p.2)
        (Set.univ ×ˢ Set.univ) (a, b) := by
    simp only [isLeastSquaresCoeff_iff_norm_le, hsq, isMinOn_iff, Set.univ_prod_univ, Set.mem_univ,
      forall_const, Pi.zero_apply, LinearMap.coprod_apply, sub_sub, add_comm, zero_add]
  have hr : IsLeastSquaresCoeff ((residualMaker C).toLinearMap.comp X) (residualMaker C y) b ↔
      IsMinOn (fun b ↦ ‖residualMaker C (y - X b)‖ ^ 2 + (0 : B → ℝ) b) Set.univ b := by
    simp [isLeastSquaresCoeff_iff_norm_le, hsq, isMinOn_iff]
  simp only [hl, h, hr, exists_and_right, and_iff_right_iff_imp]
  exact fun _ ↦ exists_isLeastSquaresCoeff C (y - X b)

/-- If the controls have dense range, an outcome outside the range has no least-squares coefficient,
although the orthogonal complement of the range admits a projection. So attainment needs the
projection onto the range itself, as in `frisch_waugh_lovell` and `isMinOn_profile_iff`. -/
theorem not_exists_of_dense {A E : Type*} [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : A →ₗ[ℝ] E} (hC : C.range.topologicalClosure = ⊤) {y : E}
    (hy : y ∉ C.range) :
    C.rangeᗮ.HasOrthogonalProjection ∧ ¬ ∃ a, IsLeastSquaresCoeff C y a := by
  have h0 : C.rangeᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, hC, Submodule.top_orthogonal_eq_bot]
  refine ⟨h0 ▸ inferInstance, fun ⟨a, ha⟩ ↦ hy ?_⟩
  rw [IsLeastSquaresCoeff, h0, Submodule.mem_bot, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

/-- Finitely supported coefficients on the unit sequences of `ℓ²`: a control design with dense range
that is not onto. -/
noncomputable def sequences : (ℕ →₀ ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  Finsupp.linearCombination ℝ fun i ↦ lp.single 2 i (1 : ℝ)

theorem sequences_apply (a : ℕ →₀ ℝ) (n : ℕ) : (sequences a : ℕ → ℝ) n = a n := by
  rw [sequences, Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
  simp +contextual [lp.single_apply, Pi.single_apply, eq_comm]

/-- The geometric sequence has no best approximation by finitely supported sequences. -/
example : ∃ y, sequences.rangeᗮ.HasOrthogonalProjection ∧
    ¬ ∃ a, IsLeastSquaresCoeff sequences y a := by
  have hm : Memℓp (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) 2 := by
    refine memℓp_gen ?_
    have h : Summable fun n : ℕ ↦ ((1 : ℝ) / 4) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine h.congr fun n ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm n 2,
      pow_mul]
    norm_num
  refine ⟨⟨_, hm⟩, not_exists_of_dense ?_ ?_⟩
  · refine eq_top_iff.2 fun f _ ↦ ?_
    refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top f) (.of_forall fun s ↦ ?_)
    refine Submodule.sum_mem _ fun i _ ↦ ⟨Finsupp.single i (f i), ?_⟩
    rw [sequences, Finsupp.linearCombination_single, ← lp.single_smul, smul_eq_mul, mul_one]
  · rintro ⟨a, ha⟩
    refine Set.infinite_univ (α := ℕ) (a.support.finite_toSet.subset fun n _ ↦ ?_)
    have h := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (f : ℕ → ℝ) n) ha
    simp only [sequences_apply] at h
    rw [Finset.mem_coe, Finsupp.mem_support_iff, h]
    positivity

end FrischWaughLovell

end SimplexLeastSquaresTest
