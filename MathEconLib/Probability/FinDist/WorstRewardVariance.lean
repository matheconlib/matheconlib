/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ContractionPartialSums
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
import MathEconLib.Probability.FinDist.RewardVariance
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The exact worst variance of stationary Markov rewards

Fix a stationary law `μ` on finitely many states and a gap `g`. Over all chains with that law and
gap, and all rewards between zero and one, how variable can accumulated earnings be? This module
gives the exact answer at every horizon and in the long run, for every `μ`.

The gap is the constant in the Poincaré inequality `HasGap`. It constrains only the symmetric
part of the transition, and reversibility is never assumed.

* Over `n` periods the maximum is `(2 * fejerSum (1 - g) n - n) * splitVariance μ`, for `g ≤ 1`.
  The first factor is the sum of `(1 - g) ^ |i - j|` over periods `i, j < n`
  (closed form: `horizonFactor_eq`).
* In the long run the maximum per period is `(2 - g) / g * splitVariance μ`, for every gap that
  a chain with law `μ` can have (`exists_hasGap_iff`).
* `splitVariance μ` is the largest value of `μ(S) * (1 - μ(S))` over sets of states `S`. It equals
  `1 / 4` exactly when the states split into two halves of equal probability.

One chain attains both maxima: keep the state with probability `1 - g`, otherwise redraw it from
`μ`. It is reversible, so reversibility does not lower the worst case. It is also the only
chain that attains the long-run ceiling for every reward (`eq_resample_of_attains`).

## Main statements

* `FinDist.cumulativeVariance_le`, `FinDist.isGreatest_cumulativeVariance`: every horizon.
* `FinDist.exists_tendsto_cumulativeVariance_div`, `FinDist.isGreatest_longRunVariance`: long run.
* `FinDist.exists_reversible_attains`: a single reversible chain and reward attain every maximum.
* `FinDist.tendsto_ceiling_iff`, `FinDist.eq_resample_of_attains`: equality and uniqueness.
* `FinDist.splitVariance_eq_quarter_iff`, `FinDist.quarter_sub_le_splitVariance`,
  `FinDist.splitVariance_of_half_le`, `FinDist.splitVariance_uniform`: the state factor.

## Implementation notes

The proof uses no spectral theorem. It rests on `fejer_le_of_gap`, an inequality for partial sums
of an arbitrary contraction. The long-run part uses the Poisson equation and
`FinDist.reward_variance_rate`. For `g > 1` only the long-run statement is proved.

## References

For reversible chains the factors `(2 - g) / g` and `2 * fejerSum (1 - g) n - n` are classical
consequences of the spectral theorem. In the long run a nonreversible chain is no more variable
than its symmetrization: Lu-Jing Huang and Yong-Hua Mao, *Variational formulas of asymptotic
variance for general discrete-time Markov chains*, Theorem 4.2,
[arXiv:2012.13895](https://arxiv.org/abs/2012.13895), who credit Hwang for finite state spaces.
The keep-or-redraw chain is the extremal chain of
Carlos A. León and François Perron (2004), *Optimal Hoeffding bounds for discrete reversible
Markov chains*, *Annals of Applied Probability* **14**(2), 958–970,
[DOI: 10.1214/105051604000000170](https://doi.org/10.1214/105051604000000170). Bai Jiang,
Qiang Sun and Jianqing Fan, *Bernstein's inequalities for general Markov chains*,
[arXiv:1805.10721](https://arxiv.org/abs/1805.10721), use the same chain for nonreversible
transitions, under a bound on the operator norm on centered functions. That condition is
stronger than `HasGap`: a deterministic cycle has a gap and norm one. That an indicator maximizes
the variance of a bounded function refines the inequality of Popoviciu.
-/

namespace MathEconLib.Probability.FinDist

open Filter Topology

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

public section

/-- The conditional second moment, starting from state `i` with accumulated amount `z`,
of the total after `n` further rewards `c`. -/
@[expose] noncomputable def rewardMoment (P : α → FinDist α) (c : α → ℝ) : ℕ → α → ℝ → ℝ
  | 0 => fun _ z ↦ z ^ 2
  | n + 1 => fun i z ↦ (P i).expect fun j ↦ rewardMoment P c n j (z + c i)

/-- The variance of `n` accumulated rewards `r` along the chain started from `μ`. -/
@[expose] noncomputable def cumulativeVariance (μ : FinDist α) (P : α → FinDist α) (r : α → ℝ)
    (n : ℕ) : ℝ :=
  μ.expect fun i ↦ rewardMoment P (fun j ↦ r j - μ.expect r) n i 0

/-- Module-specific centered second moment, pending the shared `FinDist.variance`
interface proposed in MEL #1594. It is not a competing general variance API. -/
@[expose] noncomputable def WorstRewardVariance.onePeriodVariance (μ : FinDist α) (r : α → ℝ) : ℝ :=
  μ.expect fun i ↦ (r i - μ.expect r) ^ 2

/-- The Poincaré inequality with constant `g` for a possibly nonreversible chain. For a
reversible chain it says that every eigenvalue on centered functions is at most `1 - g`. -/
@[expose] def HasGap (μ : FinDist α) (P : α → FinDist α) (g : ℝ) : Prop :=
  ∀ v : α → ℝ, μ.expect v = 0 →
    g * μ.expect (fun i ↦ v i ^ 2) ≤ μ.expect fun i ↦ v i * (v i - (P i).expect v)

end

open WorstRewardVariance

/-- The transition as a linear map on functions. -/
private noncomputable def op (P : α → FinDist α) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun v i := (P i).expect v
  map_add' f g := funext fun i ↦ (P i).expect_add f g
  map_smul' c f := funext fun i ↦ (P i).expect_smul c f

private noncomputable def pair (μ : FinDist α) : LinearMap.BilinForm ℝ (α → ℝ) :=
  LinearMap.mk₂ ℝ (fun f g ↦ μ.expect fun i ↦ f i * g i)
    (fun f f' g ↦ by simp [expect_eq_sum, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun f g g' ↦ by simp [expect_eq_sum, mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ by
      simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem pair_apply (f g : α → ℝ) : pair μ f g = μ.expect fun i ↦ f i * g i := rfl

private theorem op_apply (v : α → ℝ) (i : α) : op P v i = (P i).expect v := rfl

private theorem pair_symm (f g : α → ℝ) : pair μ f g = pair μ g f := by
  simp only [pair_apply, mul_comm]

private theorem pair_nonneg (f : α → ℝ) : 0 ≤ pair μ f f :=
  μ.expect_nonneg _ fun i ↦ mul_self_nonneg (f i)

private theorem expect_op (hμ : finMixture μ P = μ) (v : α → ℝ) :
    μ.expect (op P v) = μ.expect v := by
  conv_rhs => rw [← hμ, expect_finMixture]
  rfl

/-- The mean square deviation from any point splits into variance and bias. -/
private theorem expect_sq_sub (d : FinDist α) (v : α → ℝ) (a : ℝ) :
    d.expect (fun j ↦ (v j - a) ^ 2) = d.expect (fun j ↦ v j ^ 2) - 2 * a * d.expect v + a ^ 2 := by
  have : (fun j ↦ (v j - a) ^ 2) =
      (fun j ↦ v j ^ 2) + ((-(2 * a)) • v + fun _ ↦ a ^ 2) := by
    funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, expect_add, expect_add, expect_smul, expect_const, smul_eq_mul]
  ring

private theorem op_contr (hμ : finMixture μ P = μ) (v : α → ℝ) :
    pair μ (op P v) (op P v) ≤ pair μ v v := by
  have h : μ.expect (fun i ↦ op P v i * op P v i) ≤ μ.expect (op P fun j ↦ v j * v j) := by
    refine μ.expect_mono _ _ fun i ↦ ?_
    have h := (P i).expect_nonneg _ fun j ↦ sq_nonneg (v j - (P i).expect v)
    rw [expect_sq_sub] at h
    simp only [op_apply]
    simp only [pow_two] at h
    linarith only [h]
  rwa [expect_op hμ] at h

private theorem rewardMoment_eq (c : α → ℝ) (n : ℕ) :
    ∃ A : α → ℝ, (∀ i z, rewardMoment P c n i z = z ^ 2 + 2 * z * onceSum (op P) c n i + A i) ∧
      (finMixture μ P = μ → μ.expect A = 2 * pair μ c (twiceSum (op P) c n) - n * pair μ c c) := by
  induction n with
  | zero => exact ⟨fun _ ↦ 0, fun i z ↦ by simp [rewardMoment, onceSum],
      fun _ ↦ by simp [twiceSum, expect_const]⟩
  | succ n ih =>
    obtain ⟨A, hA, hE⟩ := ih
    refine ⟨(fun i ↦ c i * c i) + ((2 : ℝ) • (fun i ↦ c i * op P (onceSum (op P) c n) i) + op P A),
      fun i z ↦ ?_, fun hμ ↦ ?_⟩
    · rw [rewardMoment]
      simp only [hA, onceSum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_apply]
      have : (fun j ↦ (z + c i) ^ 2 + 2 * (z + c i) * onceSum (op P) c n j + A j) =
          (fun _ ↦ (z + c i) ^ 2) + ((2 * (z + c i)) • onceSum (op P) c n + A) := by
        funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, expect_add, expect_add, expect_const, expect_smul, smul_eq_mul]
      ring
    · rw [expect_add, expect_add, expect_smul, expect_op hμ, hE hμ, twiceSum, onceSum,
        ← pair_apply, ← pair_apply]
      simp only [map_add, smul_eq_mul]
      push_cast
      ring

private theorem center_mean (r : α → ℝ) : μ.expect (fun j ↦ r j - μ.expect r) = 0 := by
  rw [expect_sub, expect_const, sub_self]

private theorem onePeriodVariance_eq_pair (r : α → ℝ) :
    onePeriodVariance μ r = pair μ (fun j ↦ r j - μ.expect r) (fun j ↦ r j - μ.expect r) := by
  simp only [onePeriodVariance, pair_apply, pow_two]

private theorem cumulativeVariance_eq (hμ : finMixture μ P = μ) (r : α → ℝ) (n : ℕ) :
    cumulativeVariance μ P r n =
      2 * pair μ (fun j ↦ r j - μ.expect r)
        (twiceSum (op P) (fun j ↦ r j - μ.expect r) n) - n * onePeriodVariance μ r := by
  obtain ⟨A, hA, hE⟩ := rewardMoment_eq (μ := μ) (P := P) (fun j ↦ r j - μ.expect r) n
  rw [cumulativeVariance, onePeriodVariance_eq_pair, ← hE hμ]
  congr 1; funext i; rw [hA]; ring

public section

theorem WorstRewardVariance.onePeriodVariance_nonneg (r : α → ℝ) : 0 ≤ onePeriodVariance μ r :=
  μ.expect_nonneg _ fun _ ↦ sq_nonneg _

theorem WorstRewardVariance.onePeriodVariance_eq (r : α → ℝ) :
    onePeriodVariance μ r = μ.expect (fun i ↦ r i ^ 2) - μ.expect r ^ 2 := by
  rw [onePeriodVariance, expect_sq_sub]; ring

/-- **Every-horizon ceiling.** If the chain has gap `g ∈ [0, 1]`, reversible or not, the variance
of `n` accumulated rewards is at most its value for the chain that keeps its state with
probability `1 - g` and otherwise redraws it from `μ`. -/
theorem cumulativeVariance_le (hμ : finMixture μ P = μ) {g : ℝ} (hg : HasGap μ P g)
    (h1 : g ≤ 1) (r : α → ℝ) (n : ℕ) :
    cumulativeVariance μ P r n ≤ (2 * fejerSum (1 - g) n - n) * onePeriodVariance μ r := by
  let c : α → ℝ := fun j ↦ r j - μ.expect r
  have mean (k : ℕ) : μ.expect (twiceSum (op P) c k) = 0 := by
    induction k with
    | zero => exact μ.expect_const 0
    | succ k ih =>
      rw [twiceSum_succ, expect_add, expect_smul, expect_op hμ, ih, center_mean, smul_zero,
        add_zero]
  have h := fejer_le_of_gap pair_symm pair_nonneg (op_contr hμ) (sub_nonneg.mpr h1) c
    (fun k ↦ by
      have hk := hg _ (mean k)
      have e : μ.expect (fun i ↦ twiceSum (op P) c k i *
          (twiceSum (op P) c k i - (P i).expect (twiceSum (op P) c k))) =
          pair μ (twiceSum (op P) c k) (twiceSum (op P) c k) -
            pair μ (twiceSum (op P) c k) (op P (twiceSum (op P) c k)) := by
        rw [← map_sub]; rfl
      rw [e] at hk
      simp only [pow_two, ← pair_apply] at hk
      linarith only [hk]) n
  rw [cumulativeVariance_eq hμ]
  rw [← onePeriodVariance_eq_pair] at h
  linarith only [h]

/-! ### The chain that keeps or redraws its state -/

open Classical in
/-- Keep the state with weight `1 - g` and redraw it from `μ` with weight `g`. The weight `1 - g`
may be negative as long as every transition probability stays nonnegative. -/
@[expose] noncomputable def resample (μ : FinDist α) (g : ℝ) (h0 : 0 ≤ g)
    (h : ∀ i, g * (1 - μ.pmf i) ≤ 1) (i : α) : FinDist α :=
  ⟨fun j ↦ (1 - g) * (if i = j then 1 else 0) + g * μ.pmf j, fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]; linarith only [h i]
    · simp only [hij, ite_false, mul_zero, zero_add]; exact mul_nonneg h0 (μ.nonneg j), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sum_one]
    simp⟩

variable {g : ℝ} (h0 : 0 ≤ g) (h : ∀ i, g * (1 - μ.pmf i) ≤ 1)

open Classical in
theorem resample_pmf (i j : α) :
    (resample μ g h0 h i).pmf j = (1 - g) * (if i = j then 1 else 0) + g * μ.pmf j := rfl

theorem resample_expect (v : α → ℝ) (i : α) :
    (resample μ g h0 h i).expect v = (1 - g) * v i + g * μ.expect v := by
  classical
  simp only [expect_eq_sum, smul_eq_mul, resample_pmf, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

theorem resample_stationary : finMixture μ (resample μ g h0 h) = μ := by
  classical
  refine FinDist.ext _ _ fun j ↦ ?_
  simp only [finMixture_pmf, resample_pmf, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_mul, μ.sum_one]
  ring

/-- The keep-or-redraw chain is reversible. -/
theorem resample_reversible (i j : α) :
    μ.pmf i * (resample μ g h0 h i).pmf j = μ.pmf j * (resample μ g h0 h j).pmf i := by
  classical
  simp only [resample_pmf]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]; ring

theorem resample_hasGap : HasGap μ (resample μ g h0 h) g := by
  intro v hv
  refine le_of_eq ?_
  simp only [resample_expect, hv, mul_zero, add_zero]
  rw [← smul_eq_mul, ← expect_smul]
  congr 1; funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The keep-or-redraw chain attains the ceiling for every reward and at every horizon. -/
theorem resample_cumulativeVariance (r : α → ℝ) (n : ℕ) :
    cumulativeVariance μ (resample μ g h0 h) r n =
      (2 * fejerSum (1 - g) n - n) * onePeriodVariance μ r := by
  have e (k : ℕ) : twiceSum (op (resample μ g h0 h)) (fun j ↦ r j - μ.expect r) k =
      fejerSum (1 - g) k • fun j ↦ r j - μ.expect r := by
    induction k with
    | zero => simp [twiceSum, fejerSum]
    | succ k ih =>
      rw [twiceSum_succ, ih, map_smul]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_apply, resample_expect,
        center_mean, fejerSum]
      ring
  rw [cumulativeVariance_eq (resample_stationary h0 h), e, map_smul, smul_eq_mul,
    ← onePeriodVariance_eq_pair]
  ring

/-- The keep-or-redraw ceiling in closed form. -/
theorem horizonFactor_eq (hg : g ≠ 0) (n : ℕ) :
    2 * fejerSum (1 - g) n - n =
      n * ((2 - g) / g) - 2 * (1 - g) * (1 - (1 - g) ^ n) / g ^ 2 := by
  have key : g ^ 2 * fejerSum (1 - g) n = g * n - (1 - g) * (1 - (1 - g) ^ n) := by
    induction n with
    | zero => simp [fejerSum]
    | succ n ih =>
      rw [fejerSum, mul_add, mul_left_comm, ih]
      push_cast
      ring
  field_simp
  linear_combination 2 * key

/-! ### The largest one-period variance of a reward between zero and one -/

/-- Module-specific finite-set mass for `splitVariance`; equivalent to
`FinDist.probEvent` on the coerced set. -/
@[expose] noncomputable def WorstRewardVariance.mass (μ : FinDist α) (S : Finset α) : ℝ := ∑ i ∈ S, μ.pmf i

/-- The largest variance of the indicator of a set of states. -/
@[expose] noncomputable def splitVariance (μ : FinDist α) : ℝ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ fun S : Finset α ↦ mass μ S * (1 - mass μ S)

theorem onePeriodVariance_indicator [DecidableEq α] (S : Finset α) :
    onePeriodVariance μ (fun i ↦ if i ∈ S then 1 else 0) = mass μ S * (1 - mass μ S) := by
  have h : μ.expect (fun i ↦ if i ∈ S then (1 : ℝ) else 0) = mass μ S := by
    simp only [expect_eq_sum, smul_eq_mul, mul_ite, mul_one, mul_zero, mass]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : (fun i ↦ (if i ∈ S then (1 : ℝ) else 0) ^ 2) = fun i ↦ if i ∈ S then 1 else 0 := by
    funext i; split_ifs <;> norm_num
  rw [onePeriodVariance_eq, h2, h]
  ring

private theorem onePeriodVariance_convex : ConvexOn ℝ Set.univ (onePeriodVariance μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := mul_nonneg (mul_nonneg ha hb) (onePeriodVariance_nonneg (μ := μ) (x - y))
  have e : onePeriodVariance μ (a • x + b • y) + a * b * onePeriodVariance μ (x - y) =
      a * onePeriodVariance μ x + b * onePeriodVariance μ y := by
    obtain rfl : b = 1 - a := by linarith only [hab]
    simp only [onePeriodVariance_eq_pair]
    have e1 : (fun j ↦ (a • x + (1 - a) • y) j - μ.expect (a • x + (1 - a) • y)) =
        a • (fun j ↦ x j - μ.expect x) + (1 - a) • fun j ↦ y j - μ.expect y := by
      rw [expect_add, expect_smul, expect_smul]
      funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : (fun j ↦ (x - y) j - μ.expect (x - y)) =
        (fun j ↦ x j - μ.expect x) - fun j ↦ y j - μ.expect y := by
      rw [show x - y = fun j ↦ x j - y j from rfl, expect_sub]
      funext j; simp only [Pi.sub_apply]; ring
    rw [e1, e2]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [pair_symm (fun j ↦ y j - μ.expect y) fun j ↦ x j - μ.expect x]
    ring
  simp only [smul_eq_mul]
  linarith only [h, e]

/-- Among rewards between zero and one, an indicator has the largest variance. -/
theorem onePeriodVariance_le_splitVariance {r : α → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    onePeriodVariance μ r ≤ splitVariance μ := by
  classical
  have hm : r ∈ convexHull ℝ (Set.univ.pi fun _ : α ↦ ({0, 1} : Set ℝ)) := by
    refine mem_convexHull_pi fun i _ ↦ ?_
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
    exact hr i
  obtain ⟨y, hy, hle⟩ := (onePeriodVariance_convex (μ := μ)).exists_ge_of_mem_convexHull
    (Set.subset_univ _) hm
  refine hle.trans ?_
  have : y = fun i ↦ if i ∈ Finset.univ.filter (fun i ↦ y i = 1) then 1 else 0 := by
    funext i
    rcases hy i (Set.mem_univ i) with h | h
    · simp [h]
    · simp [Set.mem_singleton_iff.mp h]
  rw [this, onePeriodVariance_indicator]
  exact Finset.le_sup' (fun S : Finset α ↦ mass μ S * (1 - mass μ S)) (Finset.mem_univ _)

theorem exists_splitVariance_eq (μ : FinDist α) :
    ∃ S : Finset α, splitVariance μ = mass μ S * (1 - mass μ S) :=
  let ⟨S, _, h⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset α)))
    ⟨∅, Finset.mem_univ _⟩ fun S ↦ mass μ S * (1 - mass μ S)
  ⟨S, h⟩

theorem splitVariance_nonneg (μ : FinDist α) : 0 ≤ splitVariance μ := by
  have h := onePeriodVariance_le_splitVariance (μ := μ) (r := fun _ ↦ 0)
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  exact (onePeriodVariance_nonneg _).trans h

theorem WorstRewardVariance.mass_nonneg (μ : FinDist α) (S : Finset α) : 0 ≤ mass μ S :=
  Finset.sum_nonneg fun i _ ↦ μ.nonneg i

theorem WorstRewardVariance.mass_le_one (μ : FinDist α) (S : Finset α) : mass μ S ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg μ.nonneg).trans μ.sum_one.le

theorem le_splitVariance (μ : FinDist α) (S : Finset α) :
    mass μ S * (1 - mass μ S) ≤ splitVariance μ :=
  Finset.le_sup' (fun S : Finset α ↦ mass μ S * (1 - mass μ S)) (Finset.mem_univ _)

theorem splitVariance_le_quarter (μ : FinDist α) : splitVariance μ ≤ 1 / 4 := by
  obtain ⟨S, hS⟩ := exists_splitVariance_eq μ
  rw [hS]
  linarith only [sq_nonneg (mass μ S - 1 / 2)]

/-- The bound `1 / 4` is reached exactly when the states split into two halves of equal
probability, which is the number partitioning problem for the weights `μ`. -/
theorem splitVariance_eq_quarter_iff (μ : FinDist α) :
    splitVariance μ = 1 / 4 ↔ ∃ S : Finset α, mass μ S = 1 / 2 := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_splitVariance_eq μ
    refine ⟨S, ?_⟩
    have : (mass μ S - 1 / 2) ^ 2 = 0 := by linarith only [h, hS]
    linarith only [pow_eq_zero_iff two_ne_zero |>.1 this]
  · rintro ⟨S, hS⟩
    refine (splitVariance_le_quarter μ).antisymm ?_
    have h := le_splitVariance μ S
    rw [hS] at h
    linarith only [h]

/-- If no state has probability above `m`, the largest variance is at least `(1 - m ^ 2) / 4`. -/
theorem quarter_sub_le_splitVariance {m : ℝ} (hm : ∀ i, μ.pmf i ≤ m) :
    (1 - m ^ 2) / 4 ≤ splitVariance μ := by
  classical
  obtain ⟨S, hS, hmax⟩ := (Finset.univ.filter fun S : Finset α ↦ mass μ S ≤ 1 / 2).exists_max_image
    Finset.card ⟨∅, by simp [mass]⟩
  have hS' : mass μ S ≤ 1 / 2 := (Finset.mem_filter.mp hS).2
  have : ∃ i, i ∉ S := by
    by_contra! hall
    have : mass μ S = 1 := by rw [Finset.eq_univ_of_forall hall]; exact μ.sum_one
    linarith only [this, hS']
  obtain ⟨i, hi⟩ := this
  have hT : 1 / 2 < mass μ (insert i S) := by
    by_contra! hle
    have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega
  have hins : mass μ (insert i S) = μ.pmf i + mass μ S := Finset.sum_insert hi
  have h1 := le_splitVariance μ S
  have h2 := le_splitVariance μ (insert i S)
  rw [hins] at h2 hT
  have hi' := hm i
  rcases le_total (1 / 2 - mass μ S) (m / 2) with hc | hc
  · have := mul_self_le_mul_self (sub_nonneg.mpr hS') hc
    linarith only [this, h1]
  · have h3 : μ.pmf i + mass μ S - 1 / 2 ≤ m / 2 := by linarith only [hc, hi']
    have := mul_self_le_mul_self (sub_nonneg.mpr hT.le) h3
    linarith only [this, h2]

/-- A state with at least half the probability is, by itself, the best set. -/
theorem splitVariance_of_half_le {i : α} (hi : 1 / 2 ≤ μ.pmf i) :
    splitVariance μ = μ.pmf i * (1 - μ.pmf i) := by
  classical
  refine le_antisymm ?_ (by simpa [mass] using le_splitVariance μ {i})
  obtain ⟨S, hS⟩ := exists_splitVariance_eq μ
  rw [hS]
  by_cases h : i ∈ S
  · have h1 : μ.pmf i ≤ mass μ S := Finset.single_le_sum (fun j _ ↦ μ.nonneg j) h
    linarith only [mul_nonneg (sub_nonneg.mpr h1)
      (by linarith only [h1, hi] : 0 ≤ mass μ S + μ.pmf i - 1)]
  · have h1 : μ.pmf i + mass μ S ≤ 1 := by
      have := mass_le_one μ (insert i S)
      rwa [mass, Finset.sum_insert h] at this
    linarith only [mul_nonneg (sub_nonneg.mpr h1)
      (by linarith only [h1, hi] : 0 ≤ μ.pmf i - mass μ S)]

/-- For the uniform law on `n` states the best set holds half of them, rounded down. -/
theorem splitVariance_uniform [Nonempty α] :
    splitVariance (uniform (α := α)) =
      ((Fintype.card α / 2 : ℕ) : ℝ) * (Fintype.card α - (Fintype.card α / 2 : ℕ)) /
        (Fintype.card α : ℝ) ^ 2 := by
  classical
  set n := Fintype.card α with hn
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hmass (S : Finset α) : mass (uniform (α := α)) S = S.card / n := by
    simp only [mass, uniform_pmf, Finset.sum_const, nsmul_eq_mul, ← hn, div_eq_mul_inv]
  have hval (k : ℝ) : k / n * (1 - k / n) = k * (n - k) / (n : ℝ) ^ 2 := by
    field_simp
  apply le_antisymm
  · obtain ⟨S, hS⟩ := exists_splitVariance_eq (uniform (α := α))
    rw [hS, hmass, hval]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hint : ((S.card : ℤ) - (n / 2 : ℕ)) * ((n : ℤ) - (n / 2 : ℕ) - S.card) ≤ 0 := by
      rcases le_or_gt S.card (n / 2) with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have hr : ((S.card : ℝ) - (n / 2 : ℕ)) * ((n : ℝ) - (n / 2 : ℕ) - S.card) ≤ 0 := by
      exact_mod_cast hint
    linarith only [hr]
  · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset α)) (n := n / 2) (by rw [Finset.card_univ]; omega)
    have h := le_splitVariance (uniform (α := α)) S
    rwa [hmass, hval, hS] at h

/-- **The exact worst variance at every horizon.** For every stationary law `μ`, gap `g ∈ [0, 1]`
and horizon `n`, this is the largest variance of `n` accumulated rewards over all chains with
stationary law `μ` and gap `g`, reversible or not, and all rewards between zero and one. -/
theorem isGreatest_cumulativeVariance (μ : FinDist α) {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) (n : ℕ) :
    IsGreatest {x | ∃ (P : α → FinDist α) (r : α → ℝ), finMixture μ P = μ ∧ HasGap μ P g ∧
        (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧ x = cumulativeVariance μ P r n}
      ((2 * fejerSum (1 - g) n - n) * splitVariance μ) := by
  classical
  have h (i : α) : g * (1 - μ.pmf i) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (μ.pmf_le_one i)) h1).trans
      (sub_le_self 1 (μ.nonneg i))
  constructor
  · obtain ⟨S, hS⟩ := exists_splitVariance_eq μ
    refine ⟨resample μ g h0 h, fun i ↦ if i ∈ S then 1 else 0, resample_stationary h0 h,
      resample_hasGap h0 h, fun i ↦ by by_cases hi : i ∈ S <;> simp [hi], ?_⟩
    rw [resample_cumulativeVariance, onePeriodVariance_indicator, hS]
  · rintro x ⟨P, r, hμ, hg, hr, rfl⟩
    refine (cumulativeVariance_le hμ hg h1 r n).trans
      (mul_le_mul_of_nonneg_left (onePeriodVariance_le_splitVariance hr) ?_)
    have key (k : ℕ) : (k : ℝ) ≤ fejerSum (1 - g) k := by
      cases k with
      | zero => simp [fejerSum]
      | succ k =>
        rw [fejerSum]; push_cast
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h1)
          (fejerSum_nonneg (sub_nonneg.mpr h1) k))
    linarith only [key n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-! ### The long run -/

/-- The long-run variance per period, read off a solution of the Poisson equation. -/
private theorem tendsto_of_poisson (hμ : finMixture μ P = μ) {r v : α → ℝ}
    (hv : ∀ i, r i - μ.expect r = v i - (P i).expect v) :
    Tendsto (fun n : ℕ ↦ cumulativeVariance μ P r n / n) atTop
      (𝓝 (2 * pair μ (fun j ↦ r j - μ.expect r) v - onePeriodVariance μ r)) := by
  have h := reward_variance_rate (c := fun j ↦ r j - μ.expect r) hμ
    (fun i _ ↦ by rw [hv i]; ring) (rewardMoment P fun j ↦ r j - μ.expect r)
    (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl
  refine h.congr' ?_ |>.trans (le_of_eq (congrArg 𝓝 ?_))
  · exact Eventually.of_forall fun _ ↦ rfl
  have e : (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) =
      fun i ↦ op P (fun j ↦ v j * v j) i - op P v i * op P v i := by
    funext i; rw [expect_sq_sub]; simp only [op_apply, pow_two]; ring
  have hc : (fun j ↦ r j - μ.expect r) = v - op P v := funext hv
  rw [e, expect_sub, expect_op hμ, ← pair_apply, ← pair_apply, onePeriodVariance_eq_pair, hc]
  simp only [map_sub, LinearMap.sub_apply]
  rw [pair_symm (op P v) v]
  ring

/-- Under full support a positive gap makes every centered reward solve a Poisson equation. -/
private theorem exists_poisson (hμ : finMixture μ P = μ) (pos : ∀ i, 0 < μ.pmf i)
    (hg : HasGap μ P g) (g0 : 0 < g) (r : α → ℝ) :
    ∃ v : α → ℝ, μ.expect v = 0 ∧ ∀ i, r i - μ.expect r = v i - (P i).expect v := by
  let L : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun v i ↦ v i - (P i).expect v + μ.expect v
      map_add' := fun f f' ↦ by
        funext i; simp only [expect_add, Pi.add_apply]; ring
      map_smul' := fun a f ↦ by
        funext i; simp only [expect_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have mean (v : α → ℝ) : μ.expect (L v) = μ.expect v := by
    change μ.expect ((fun i ↦ v i - op P v i) + fun _ ↦ μ.expect v) = _
    rw [expect_add, expect_sub, expect_op hμ, expect_const, sub_self, zero_add]
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv ↦ ?_
    have m : μ.expect v = 0 := by rw [← mean, hv]; exact μ.expect_const 0
    have hz (i : α) : v i - (P i).expect v = 0 := by
      have := congrFun hv i
      change v i - (P i).expect v + μ.expect v = 0 at this
      rwa [m, add_zero] at this
    have h := hg v m
    simp only [hz, mul_zero, expect_const] at h
    have h' := (nonpos_of_mul_nonpos_right h g0).antisymm (μ.expect_nonneg _ fun i ↦ sq_nonneg _)
    rw [expect_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      smul_nonneg (μ.nonneg i) (sq_nonneg _)] at h'
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((smul_eq_zero.mp (h' i (Finset.mem_univ i))).resolve_left (pos i).ne')
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 inj fun j ↦ r j - μ.expect r
  have m : μ.expect v = 0 := by rw [← mean, hv, center_mean]
  refine ⟨v, m, fun i ↦ ?_⟩
  have := congrFun hv i
  change v i - (P i).expect v + μ.expect v = _ at this
  rw [← this, m, add_zero]

/-- The potential of a centered reward is no longer than the reward divided by the gap, and
the reward pairs with it no more than for the keep-or-redraw chain. The last clause is the
equality case. -/
private theorem potential_bounds (hg : HasGap μ P g) (g0 : 0 < g) {r v : α → ℝ}
    (m : μ.expect v = 0) (hv : ∀ i, r i - μ.expect r = v i - (P i).expect v) :
    g * pair μ (fun j ↦ r j - μ.expect r) v ≤ onePeriodVariance μ r ∧
      (g * pair μ (fun j ↦ r j - μ.expect r) v = onePeriodVariance μ r →
        onePeriodVariance μ (fun j ↦ g * v j - (r j - μ.expect r)) = 0) := by
  let c : α → ℝ := fun j ↦ r j - μ.expect r
  have h := hg v m
  have h1 : g * pair μ v v ≤ pair μ c v := by
    have e : (fun i ↦ v i * (v i - (P i).expect v)) = fun i ↦ c i * v i := by
      funext i; rw [← hv i]; exact mul_comm _ _
    rw [e] at h
    simp only [pow_two] at h
    exact h
  have h2 : 0 ≤ pair μ (g • v - c) (g • v - c) := pair_nonneg _
  have h3 : pair μ (g • v - c) (g • v - c) =
      g * (g * pair μ v v) - 2 * (g * pair μ c v) + onePeriodVariance μ r := by
    rw [onePeriodVariance_eq_pair]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [pair_symm v c]
    change _ = g * (g * pair μ v v) - 2 * (g * pair μ c v) + pair μ c c
    ring
  have h4 := mul_le_mul_of_nonneg_left h1 g0.le
  refine ⟨by linarith only [h2, h3, h4], fun he ↦ ?_⟩
  have mz : μ.expect (fun j ↦ g * v j - (r j - μ.expect r)) = 0 := by
    rw [expect_sub, center_mean, show (fun j ↦ g * v j) = g • v from rfl, expect_smul, m]
    simp
  have e : onePeriodVariance μ (fun j ↦ g * v j - (r j - μ.expect r)) =
      pair μ (g • v - c) (g • v - c) := by
    rw [onePeriodVariance_eq_pair, mz]; simp only [sub_zero]; rfl
  rw [e]
  refine le_antisymm ?_ h2
  change g * pair μ c v = _ at he
  linarith only [h3, h4, he]

/-- **Long-run ceiling.** With full support and a positive gap `g`, reversible or not, the
variance per period of the accumulated reward converges, and its limit is at most
`(2 - g) / g` times the one-period variance. -/
theorem exists_tendsto_cumulativeVariance_div (hμ : finMixture μ P = μ)
    (pos : ∀ i, 0 < μ.pmf i) (hg : HasGap μ P g) (g0 : 0 < g) (r : α → ℝ) :
    ∃ L, Tendsto (fun n : ℕ ↦ cumulativeVariance μ P r n / n) atTop (𝓝 L) ∧
      L ≤ (2 - g) / g * onePeriodVariance μ r := by
  obtain ⟨v, m, hv⟩ := exists_poisson hμ pos hg g0 r
  refine ⟨_, tendsto_of_poisson hμ hv, ?_⟩
  have h := (potential_bounds hg g0 m hv).1
  rw [mul_comm, ← le_div_iff₀ g0] at h
  have e : (2 - g) / g * onePeriodVariance μ r =
      2 * (onePeriodVariance μ r / g) - onePeriodVariance μ r := by
    rw [sub_div, div_self g0.ne']; ring
  rw [e]
  linarith only [h]

/-- The keep-or-redraw chain attains the long-run ceiling for every reward. -/
theorem resample_tendsto (g0 : 0 < g) (r : α → ℝ) :
    Tendsto (fun n : ℕ ↦ cumulativeVariance μ (resample μ g g0.le h) r n / n) atTop
      (𝓝 ((2 - g) / g * onePeriodVariance μ r)) := by
  have t := tendsto_of_poisson (resample_stationary g0.le h) (r := r)
    (v := g⁻¹ • fun j ↦ r j - μ.expect r) fun i ↦ by
      rw [resample_expect, expect_smul, center_mean]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  convert t using 2
  rw [map_smul, smul_eq_mul, ← onePeriodVariance_eq_pair]
  field_simp

private theorem cumulativeVariance_nonneg (r : α → ℝ) (n : ℕ) :
    0 ≤ cumulativeVariance μ P r n := by
  refine μ.expect_nonneg _ fun i ↦ ?_
  have key (n : ℕ) (i : α) (z : ℝ) : 0 ≤ rewardMoment P (fun j ↦ r j - μ.expect r) n i z := by
    induction n generalizing i z with
    | zero => exact sq_nonneg z
    | succ n ih => exact (P i).expect_nonneg _ fun j ↦ ih j _
  exact key n i 0

/-- **The exact worst long-run variance.** For every stationary law `μ` with full support, and
every gap `g` that some chain with that law can have, this is the largest long-run variance per
period over all chains with stationary law `μ` and gap `g`, reversible or not, and all rewards
between zero and one. -/
theorem isGreatest_longRunVariance (pos : ∀ i, 0 < μ.pmf i) (g0 : 0 < g)
    (h : ∀ i, g * (1 - μ.pmf i) ≤ 1) :
    IsGreatest {L | ∃ (P : α → FinDist α) (r : α → ℝ), finMixture μ P = μ ∧ HasGap μ P g ∧
        (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
        Tendsto (fun n : ℕ ↦ cumulativeVariance μ P r n / n) atTop (𝓝 L)}
      ((2 - g) / g * splitVariance μ) := by
  classical
  obtain ⟨S, hS⟩ := exists_splitVariance_eq μ
  rw [← onePeriodVariance_indicator] at hS
  have t := resample_tendsto h g0 (r := fun i ↦ if i ∈ S then 1 else 0)
  rw [← hS] at t
  refine ⟨⟨resample μ g g0.le h, fun i ↦ if i ∈ S then 1 else 0, resample_stationary g0.le h,
    resample_hasGap g0.le h, fun i ↦ by by_cases hi : i ∈ S <;> simp [hi], t⟩, ?_⟩
  rintro x ⟨P, r, hμ, hg, hr, hx⟩
  obtain ⟨L, hL, hle⟩ := exists_tendsto_cumulativeVariance_div hμ pos hg g0 r
  rw [tendsto_nhds_unique hx hL]
  refine hle.trans ?_
  have hV := onePeriodVariance_le_splitVariance (μ := μ) hr
  rcases le_or_gt 0 ((2 - g) / g) with hk | hk
  · exact mul_le_mul_of_nonneg_left hV hk
  · have hn := ge_of_tendsto' t fun n ↦
      div_nonneg (cumulativeVariance_nonneg _ n) (Nat.cast_nonneg n)
    have hz : splitVariance μ = 0 :=
      (nonpos_of_mul_nonneg_right hn hk).antisymm (splitVariance_nonneg μ)
    rw [hz] at hV ⊢
    rw [hV.antisymm (onePeriodVariance_nonneg r)]

/-- **Reversibility does not help.** One reversible chain and one reward between zero and one
attain the worst variance at every horizon and in the long run. -/
theorem exists_reversible_attains (g0 : 0 < g) (h : ∀ i, g * (1 - μ.pmf i) ≤ 1) :
    ∃ (P : α → FinDist α) (r : α → ℝ), finMixture μ P = μ ∧
      (∀ i j, μ.pmf i * (P i).pmf j = μ.pmf j * (P j).pmf i) ∧ HasGap μ P g ∧
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) ∧
      (∀ n, cumulativeVariance μ P r n = (2 * fejerSum (1 - g) n - n) * splitVariance μ) ∧
      Tendsto (fun n : ℕ ↦ cumulativeVariance μ P r n / n) atTop
        (𝓝 ((2 - g) / g * splitVariance μ)) := by
  classical
  obtain ⟨S, hS⟩ := exists_splitVariance_eq μ
  rw [← onePeriodVariance_indicator] at hS
  rw [hS]
  exact ⟨resample μ g g0.le h, fun i ↦ if i ∈ S then 1 else 0, resample_stationary g0.le h,
    resample_reversible g0.le h, resample_hasGap g0.le h,
    fun i ↦ by by_cases hi : i ∈ S <;> simp [hi],
    resample_cumulativeVariance g0.le h _, resample_tendsto h g0 _⟩

/-- **Which gaps are possible.** Some chain with stationary law `μ` has gap `g` exactly when
`g * (1 - μ i) ≤ 1` at every state, so exactly when the keep-or-redraw chain exists. -/
theorem exists_hasGap_iff (pos : ∀ i, 0 < μ.pmf i) (h0 : 0 ≤ g) :
    (∃ P : α → FinDist α, finMixture μ P = μ ∧ HasGap μ P g) ↔ ∀ i, g * (1 - μ.pmf i) ≤ 1 := by
  classical
  refine ⟨?_, fun h ↦ ⟨resample μ g h0 h, resample_stationary h0 h, resample_hasGap h0 h⟩⟩
  rintro ⟨P, hμ, hg⟩ i
  let r : α → ℝ := fun j ↦ if j ∈ ({i} : Finset α) then 1 else 0
  have hr : μ.expect r = μ.pmf i := by simp [r, expect_eq_sum]
  have hP (j : α) : (P j).expect r = (P j).pmf i := by simp [r, expect_eq_sum]
  have hv : onePeriodVariance μ r = μ.pmf i * (1 - μ.pmf i) := by
    rw [onePeriodVariance_indicator]; simp [mass]
  have h := hg (fun j ↦ r j - μ.expect r) (center_mean r)
  have e : (fun j ↦ (r j - μ.expect r) *
      (r j - μ.expect r - (P j).expect fun k ↦ r k - μ.expect r)) =
      fun j ↦ ((1 - (P i).pmf i) • r) j - ((μ.expect r) • fun k ↦ r k - op P r k) j := by
    funext j
    simp only [expect_sub, expect_const, op_apply, hP, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · subst hj
      rw [show r j = 1 by simp [r]]
      ring
    · rw [show r j = 0 by simp [r, hj]]
      ring
  change g * onePeriodVariance μ r ≤ _ at h
  rw [e, hv, expect_sub, expect_smul, expect_smul, expect_sub, expect_op hμ, sub_self,
    smul_zero, sub_zero, hr, smul_eq_mul] at h
  have h' : μ.pmf i * (g * (1 - μ.pmf i)) ≤ μ.pmf i * 1 := by
    linarith only [h, mul_nonneg (μ.nonneg i) ((P i).nonneg i)]
  exact le_of_mul_le_mul_left h' (pos i)

/-- **When the ceiling is reached.** A reward attains the long-run ceiling exactly when its
centered version is an eigenvector of the transition with eigenvalue `1 - g`. -/
theorem tendsto_ceiling_iff (hμ : finMixture μ P = μ) (pos : ∀ i, 0 < μ.pmf i)
    (hg : HasGap μ P g) (g0 : 0 < g) (r : α → ℝ) :
    Tendsto (fun n : ℕ ↦ cumulativeVariance μ P r n / n) atTop
        (𝓝 ((2 - g) / g * onePeriodVariance μ r)) ↔
      ∀ i, (P i).expect r - μ.expect r = (1 - g) * (r i - μ.expect r) := by
  constructor
  · intro t
    obtain ⟨v, m, hv⟩ := exists_poisson hμ pos hg g0 r
    have he := tendsto_nhds_unique t (tendsto_of_poisson hμ hv)
    have hz := (potential_bounds hg g0 m hv).2 (by
      rw [sub_div, div_self g0.ne', sub_mul, one_mul] at he
      have h2 : 2 / g * onePeriodVariance μ r = 2 * pair μ (fun j ↦ r j - μ.expect r) v := by
        linarith only [he]
      field_simp at h2
      linarith only [h2])
    have mz : μ.expect (fun j ↦ g * v j - (r j - μ.expect r)) = 0 := by
      rw [expect_sub, center_mean, show (fun j ↦ g * v j) = g • v from rfl, expect_smul, m]
      simp
    rw [onePeriodVariance, mz, expect_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      smul_nonneg (μ.nonneg i) (sq_nonneg _)] at hz
    have hp (i : α) : g * v i = r i - μ.expect r := by
      have := (smul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left (pos i).ne'
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      linarith only [this]
    intro i
    have h1 : (P i).expect (fun j ↦ r j - μ.expect r) = g * (P i).expect v := by
      rw [← smul_eq_mul, ← expect_smul]
      exact congrArg _ (funext fun j ↦ (hp j).symm)
    rw [expect_sub, expect_const] at h1
    linear_combination h1 + hp i + g * hv i
  · intro he
    have t := tendsto_of_poisson hμ (r := r) (v := g⁻¹ • fun j ↦ r j - μ.expect r) fun i ↦ by
      rw [expect_smul, expect_sub, expect_const, he i]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    convert t using 2
    rw [map_smul, smul_eq_mul, ← onePeriodVariance_eq_pair]
    field_simp

/-- **Uniqueness of the worst chain.** Among chains with stationary law `μ` and gap `g`, only
the keep-or-redraw chain attains the long-run ceiling for every reward. Indicators of single
states already force this. -/
theorem eq_resample_of_attains [DecidableEq α] (hμ : finMixture μ P = μ)
    (pos : ∀ i, 0 < μ.pmf i) (hg : HasGap μ P g) (g0 : 0 < g) (h : ∀ i, g * (1 - μ.pmf i) ≤ 1)
    (att : ∀ k : α, Tendsto
      (fun n : ℕ ↦ cumulativeVariance μ P (fun i ↦ if i = k then 1 else 0) n / n) atTop
      (𝓝 ((2 - g) / g * onePeriodVariance μ fun i ↦ if i = k then 1 else 0))) :
    P = resample μ g g0.le h := by
  funext i
  refine FinDist.ext _ _ fun k ↦ ?_
  have := (tendsto_ceiling_iff hμ pos hg g0 _).1 (att k) i
  have ev (d : FinDist α) : d.expect (fun i ↦ if i = k then (1 : ℝ) else 0) = d.pmf k := by
    simp [expect_eq_sum]
  rw [ev, ev] at this
  rw [resample_pmf]
  by_cases hik : i = k
  · simp only [hik, ite_true] at this ⊢; linarith only [this]
  · simp only [hik, ite_false] at this ⊢; linarith only [this]

end

end MathEconLib.Probability.FinDist
