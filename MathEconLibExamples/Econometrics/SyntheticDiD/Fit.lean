/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Statistics.SimplexLeastSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Simplex least squares with an unpenalized intercept

The common optimization problem for the unit and time axes in Arkhangelsky et al.
(2021), *Synthetic Difference in Differences*, equations (2.1) and (2.3), https://doi.org/10.1257/aer.20190159.
`ridge` is the coefficient of the squared weight norm (including any sample-size
scaling). Setting it to zero gives the unregularized time-weight problem.
The intercept is the single constant control in the shared simplex least-squares problem.
Its normal equation is exactly the zero-sum residual condition.
-/

@[expose] public section

open BigOperators MathEconLib.Probability MathEconLib.Statistics LinearRegression

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Squared prediction error plus a weight penalty; the intercept is unpenalized. -/
noncomputable def loss (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ) : ℝ :=
  (∑ j, (a + w.expect (fun i ↦ x i j) - y j)^2) + ridge * ∑ i, (w.pmf i)^2

/-- Global optimality over all simplex weights and real intercepts. -/
def IsFit (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ) (w : FinDist I) (a : ℝ) : Prop :=
  ∀ (v : FinDist I) (b : ℝ), loss x y ridge w a ≤ loss x y ridge v b

/-- The fit predicate is ordinary minimization on the weight-intercept product. -/
theorem isFit_iff_isMinOn (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ) :
    IsFit x y ridge w a ↔
      IsMinOn (fun p : FinDist I × ℝ ↦ loss x y ridge p.1 p.2) Set.univ (w, a) := by
  constructor
  · intro h p _
    exact h p.1 p.2
  · intro h v b
    exact h (Set.mem_univ (v, b))

/-- The intercept minimizing squared error for fixed weights. -/
noncomputable def intercept (x : I → J → ℝ) (y : J → ℝ) (w : FinDist I) : ℝ :=
  (∑ j, (y j - w.expect (fun i ↦ x i j))) / Fintype.card J

/-- Profiling out the intercept leaves a zero-sum residual. -/
theorem sum_residual_intercept [Nonempty J] (x : I → J → ℝ) (y : J → ℝ)
    (w : FinDist I) :
    ∑ j, (intercept x y w + w.expect (fun i ↦ x i j) - y j) = 0 := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [intercept, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Exact decomposition into profiled loss and the squared intercept displacement. -/
theorem loss_eq_profile [Nonempty J] (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ) :
    loss x y ridge w a = loss x y ridge w (intercept x y w) +
      (Fintype.card J : ℝ) * (a - intercept x y w)^2 := by
  have he (j : J) : (a + w.expect (fun i ↦ x i j) - y j)^2 =
      (intercept x y w + w.expect (fun i ↦ x i j) - y j)^2 +
      2 * (a - intercept x y w) *
        (intercept x y w + w.expect (fun i ↦ x i j) - y j) +
      (a - intercept x y w)^2 := by ring
  simp only [loss, he, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_residual_intercept, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- The profiled intercept is globally optimal for its fixed weights. -/
theorem loss_intercept_le [Nonempty J] (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w : FinDist I) (a : ℝ) :
    loss x y ridge w (intercept x y w) ≤ loss x y ridge w a := by
  rw [loss_eq_profile x y ridge w a]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- The objective after intercept elimination is continuous on the simplex. -/
theorem continuous_profileLoss (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ) :
    Continuous (fun w : FinDist I ↦ loss x y ridge w (intercept x y w)) := by
  unfold loss intercept
  simp only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf]
  aesop (config := { terminal := false, warnOnNonterminal := false }) (rule_sets := [Continuous])
  all_goals
    exact (continuous_apply (A := fun _ : I ↦ ℝ) _).comp
        (continuous_subtype_val : Continuous (fun w : FinDist I ↦ w.val))

/-! ## The constant control and the shared least-squares problem -/

namespace Profile

/-- A series indexed by observations, with Euclidean geometry for squared error. -/
noncomputable def series (z : J → ℝ) : EuclideanSpace ℝ J := WithLp.toLp 2 z

/-- The design for the free intercept. -/
noncomputable def constant (J : Type*) [Fintype J] : ℝ →ₗ[ℝ] EuclideanSpace ℝ J where
  toFun a := series fun _ ↦ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Remove the constant control from an observed series. -/
noncomputable def centered (z : J → ℝ) : EuclideanSpace ℝ J :=
  residualMaker (constant J) (series z)

omit [Fintype J] in
/-- Taking fitted values commutes with selecting a date. -/
theorem expect_series (x : I → J → ℝ) (w : FinDist I) (j : J) :
    w.expect (fun i ↦ series (x i)) j = w.expect (fun i ↦ x i j) := by
  let p : EuclideanSpace ℝ J →ₗ[ℝ] ℝ := EuclideanSpace.projₗ j
  change p (w.expect (fun i ↦ series (x i))) = _
  simp only [FinDist.expect_eq_sum, map_sum, map_smul]
  rfl

/-- Orthogonality to the constant series is equivalent to a centered residual. -/
theorem normal_iff (x : I → J → ℝ) (y : J → ℝ) (w : FinDist I) (a : ℝ) :
    IsLeastSquaresCoeff (constant J) (series y - w.expect (fun i ↦ series (x i))) a ↔
      ∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0 := by
  have he (b : ℝ) : inner ℝ (series y - w.expect (fun i ↦ series (x i)) - constant J a)
      (constant J b) = - (∑ j, (a + w.expect (fun i ↦ x i j) - y j)) * b := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.inner_apply, PiLp.sub_apply, PiLp.sub_apply, expect_series]
    change (y j - _ - a) * b = _
    ring
  rw [IsLeastSquaresCoeff, Submodule.mem_orthogonal']
  constructor
  · intro h
    simpa only [he, mul_one, neg_eq_zero] using h _ ((constant J).mem_range_self 1)
  · rintro h _ ⟨b, rfl⟩
    rw [he, h, neg_zero, zero_mul]

/-- The matrix formula is precisely the shared joint criterion with an intercept. -/
theorem loss_eq_joint (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ) (w : FinDist I) (a : ℝ) :
    loss x y ridge w a =
      ‖series y - w.expect (fun i ↦ series (x i)) - constant J a‖ ^ 2 +
        w.expect (fun _ ↦ (0 : ℝ)) + ∑ i, ridge * w.pmf i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, FinDist.expect_const, add_zero, ← Finset.mul_sum]
  unfold loss
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, expect_series]
  change _ = (y j - _ - a) ^ 2
  ring

/-- The joint fit amounts to the intercept normal equation and a fit on centered series. -/
theorem isFit_iff (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ) (w : FinDist I) (a : ℝ) :
    IsFit x y ridge w a ↔
      (∑ j, (a + w.expect (fun i ↦ x i j) - y j) = 0) ∧
      ∀ v, SimplexLeastSquares.loss (fun i ↦ centered (x i)) (centered y) (fun _ ↦ 0)
        (fun _ ↦ ridge) w ≤ SimplexLeastSquares.loss (fun i ↦ centered (x i))
          (centered y) (fun _ ↦ 0) (fun _ ↦ ridge) v := by
  unfold IsFit
  simp only [loss_eq_joint]
  rw [SimplexLeastSquares.forall_profile_le_iff (constant J), normal_iff]
  rfl

/-- The extra cost of a specified intercept is its squared distance from the fitted control. -/
theorem loss_eq_add (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ) (w : FinDist I) (a : ℝ) :
    loss x y ridge w a =
      SimplexLeastSquares.loss (fun i ↦ centered (x i)) (centered y) (fun _ ↦ 0)
        (fun _ ↦ ridge) w +
      ‖(constant J).range.starProjection (series y - w.expect (fun i ↦ series (x i))) -
        constant J a‖ ^ 2 := by
  have he : residualMaker (constant J) (series y - w.expect (fun i ↦ series (x i))) =
      centered y - w.expect (fun i ↦ centered (x i)) := by
    simp only [centered, map_sub, FinDist.expect_eq_sum, map_sum, map_smul]
  rw [loss_eq_joint, norm_sub_sq_eq (constant J), he, SimplexLeastSquares.loss]
  ring

end Profile

open Profile

/-- A fit exists on every pair of nonempty finite axes, even when ridge is zero. -/
theorem exists_fit (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    [Nonempty I] [Nonempty J] : ∃ (w : FinDist I) (a : ℝ), IsFit x y ridge w a := by
  obtain ⟨w, hw⟩ := SimplexLeastSquares.exists_forall_loss_le
    (fun i ↦ centered (x i)) (centered y) (fun _ ↦ 0) (fun _ ↦ ridge)
  exact ⟨w, intercept x y w, (Profile.isFit_iff x y ridge w _).2
    ⟨sum_residual_intercept x y w, hw⟩⟩

/-- Exact midpoint loss identity, separating prediction and weight distances.
No sign restriction on the ridge coefficient is needed for this identity. -/
theorem loss_midpoint (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    (w v : FinDist I) (a b : ℝ) :
    4 * loss x y ridge
      (FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ w v) ((a + b) / 2) =
      2 * loss x y ridge w a + 2 * loss x y ridge v b -
      (∑ j, ((a + w.expect (fun i ↦ x i j)) -
        (b + v.expect (fun i ↦ x i j)))^2) -
      ridge * ∑ i, (w.pmf i - v.pmf i)^2 := by
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let m := FinDist.mixture t w v
  change 4 * loss x y ridge m ((a + b) / 2) = _
  have he (j : J) :
      (((a + b) / 2 + m.expect (fun i ↦ x i j) - y j)^2) =
      ((a + w.expect (fun i ↦ x i j) - y j)^2) / 2 +
      ((b + v.expect (fun i ↦ x i j) - y j)^2) / 2 -
      ((a + w.expect (fun i ↦ x i j)) -
        (b + v.expect (fun i ↦ x i j)))^2 / 4 := by
    dsimp [m]
    rw [FinDist.expect_mixture]
    simp only [t, smul_eq_mul]
    ring
  have hp (i : I) : (m.pmf i)^2 = (w.pmf i)^2 / 2 + (v.pmf i)^2 / 2 -
      (w.pmf i - v.pmf i)^2 / 4 := by
    change ((1 / 2 : ℝ) * w.pmf i + (1 - 1 / 2) * v.pmf i)^2 = _
    ring
  simp only [loss, he, hp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div]
  ring

/-- Positive ridge identifies the weights even if the predictor columns are collinear. -/
theorem IsFit.weights_unique (x : I → J → ℝ) (y : J → ℝ) {ridge : ℝ}
    (hr : 0 < ridge) {w v : FinDist I} {a b : ℝ}
    (hw : IsFit x y ridge w a) (hv : IsFit x y ridge v b) : w = v := by
  exact SimplexLeastSquares.eq_of_ridge_pos (fun _ ↦ hr)
    ((Profile.isFit_iff x y ridge v b).mp hv).2 ((Profile.isFit_iff x y ridge w a).mp hw).2

end MathEconLib.Examples.Econometrics.SyntheticDiD
