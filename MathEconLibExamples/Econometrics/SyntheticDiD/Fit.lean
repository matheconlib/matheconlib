/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Probability.FinDist.Expect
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
-/

@[expose] public section

open BigOperators MathEconLib.Probability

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
  all_goals first
    | exact (continuous_apply (A := fun _ : I ↦ ℝ) _).comp
        (continuous_subtype_val : Continuous (fun w : FinDist I ↦ w.val))
    | exact continuous_const.sub continuous_id

/-- A fit exists on every pair of nonempty finite axes, even when ridge is zero. -/
theorem exists_fit (x : I → J → ℝ) (y : J → ℝ) (ridge : ℝ)
    [Nonempty I] [Nonempty J] : ∃ (w : FinDist I) (a : ℝ), IsFit x y ridge w a := by
  have hn : (Set.univ : Set (FinDist I)).Nonempty := ⟨FinDist.uniform, Set.mem_univ _⟩
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn hn
    (continuous_profileLoss x y ridge).continuousOn
  refine ⟨w, intercept x y w, fun v b ↦ ?_⟩
  exact (hw (Set.mem_univ v)).trans (loss_intercept_le x y ridge v b)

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
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let m := FinDist.mixture t w v
  have hid := loss_midpoint x y ridge w v a b
  have h1 := hw m ((a + b) / 2)
  have h2 := hv m ((a + b) / 2)
  have hsq : 0 ≤ ∑ j, ((a + w.expect (fun i ↦ x i j)) -
      (b + v.expect (fun i ↦ x i j)))^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdist : (∑ i, (w.pmf i - v.pmf i)^2) = 0 := by
    have hn : 0 ≤ ∑ i, (w.pmf i - v.pmf i)^2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  apply Subtype.ext
  funext i
  have hi : (w.pmf i - v.pmf i)^2 ≤ ∑ i, (w.pmf i - v.pmf i)^2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (w.pmf j - v.pmf j)) (Finset.mem_univ i)
  rw [hdist] at hi
  have hz : w.pmf i - v.pmf i = 0 := (sq_eq_zero_iff).mp (le_antisymm hi (sq_nonneg _))
  exact sub_eq_zero.mp hz

end MathEconLib.Examples.Econometrics.SyntheticDiD
