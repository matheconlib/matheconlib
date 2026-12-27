/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perturbing the long-run covariance of Markov rewards

The two centered streams share a kernel. Compare their innovation products
under two models. A bound for the inverse Poisson operator modulo constants
controls changes in increments. A third Poisson equation transports the
stationary average of the row products. Only the reference model needs
conditioning. All errors are absolute, with row errors in dual sup norm.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {μ ν : FinDist α} {P Q : α → FinDist α}
  {K δ ε H B : ℝ}

@[expose] public noncomputable section

/-- Uniform row error on bounded tests, equivalent to a row L¹ bound. -/
def RowError (P Q : α → FinDist α) (δ : ℝ) : Prop :=
  ∀ i (f : α → ℝ) (M : ℝ), (∀ j, |f j| ≤ M) →
    |(P i).expect f - (Q i).expect f| ≤ δ * M

/-- Inverse bound modulo additive constants. The residual may be shifted by
a constant so raw rewards may have different means across models. -/
def PoissonCondition (P : α → FinDist α) (K : ℝ) : Prop :=
  ∀ (f : α → ℝ) (b M : ℝ), (∀ i, |f i - (P i).expect f - b| ≤ M) →
    ∀ i j, |f j - f i| ≤ K * M

/-- Compare two raw reward functions and their Poisson solutions. Only the
comparison potential needs a supplied sup bound (choose its gauge freely). -/
structure RewardPair (P Q : α → FinDist α) (ε H B : ℝ) where
  /-- Raw reward under the reference kernel. -/
  reward : α → ℝ
  /-- Raw reward under the comparison kernel. -/
  other : α → ℝ
  /-- Reference centering constant. -/
  mean : ℝ
  /-- Comparison centering constant. -/
  otherMean : ℝ
  /-- Reference Poisson potential. -/
  v : α → ℝ
  /-- Comparison Poisson potential. -/
  w : α → ℝ
  /-- Reference equation for the centered reward. -/
  poisson : ∀ i, v i - (P i).expect v = reward i - mean
  /-- Comparison equation for the centered reward. -/
  comparison : ∀ i, w i - (Q i).expect w = other i - otherMean
  /-- Pointwise bound on the raw reward change. -/
  error : ∀ i, |reward i - other i| ≤ ε
  /-- Sup norm certificate for the chosen comparison potential. -/
  size : ∀ i, |w i| ≤ H
  /-- Uniform bound on reference increments. -/
  left : ∀ i j, |v j - (P i).expect v| ≤ B
  /-- Uniform bound on comparison increments. -/
  right : ∀ i j, |w j - (Q i).expect w| ≤ B

/-- Conditional product of two Poisson innovations. -/
def innovationProduct (P : α → FinDist α) (v u : α → ℝ) (i : α) : ℝ :=
  (P i).expect fun j ↦ (v j - (P i).expect v) * (u j - (P i).expect u)

/-- Centering the potential difference within a row costs at most its span. -/
theorem RewardPair.innovation_error (a : RewardPair P Q ε H B)
    (cond : PoissonCondition P K) (rows : RowError P Q δ) (i j : α) :
    |(a.v j - (P i).expect a.v) - (a.w j - (Q i).expect a.w)| ≤
      K * (ε + δ * H) + δ * H := by
  let f := fun k ↦ a.v k - a.w k
  have hs := cond f (a.otherMean - a.mean) (ε + δ * H) (by
    intro k
    unfold f
    rw [expect_sub, show _ - _ - (a.otherMean - a.mean) =
        (a.reward k - a.other k) + ((P k).expect a.w - (Q k).expect a.w) by
      linarith only [a.poisson k, a.comparison k]]
    exact (abs_add_le _ _).trans (add_le_add (a.error k) (rows k _ _ a.size)))
  have h := (P i).abs_expect_sub_le_of_forall (fun _ ↦ f j) f (fun k ↦ hs k j)
  unfold f at h
  rw [expect_const, expect_sub] at h
  convert (abs_sub _ _).trans (add_le_add h (rows i _ _ a.size)) using 1
  congr 1
  ring

/-- A row error applied to a Poisson solution bounds stationary reweighting. -/
theorem RowError.stationary (rows : RowError P Q δ) (hν : finMixture ν Q = ν)
    {f g : α → ℝ} {G : ℝ} (hg : ∀ i, g i - (P i).expect g = f i - μ.expect f)
    (size : ∀ i, |g i| ≤ G) : |μ.expect f - ν.expect f| ≤ δ * G := by
  have h := ν.abs_expect_sub_le_of_forall (fun i ↦ (P i).expect g)
    (fun i ↦ (Q i).expect g) (fun i ↦ rows i _ _ size)
  rw [← expect_finMixture ν Q, hν, ← expect_sub] at h
  have eq : (fun i ↦ (P i).expect g - g i) = (fun i ↦ μ.expect f - f i) := by
    funext i
    linarith [hg i]
  rwa [eq, expect_sub, expect_const] at h

/-- Sensitivity of the stationary innovation covariance. The three costs
are stationary reweighting, changed transition weights and changed increments.
The witness g solves the reference Poisson equation for the row product. -/
theorem innovation_covariance_error (a b : RewardPair P Q ε H B)
    (cond : PoissonCondition P K) (rows : RowError P Q δ)
    (hν : finMixture ν Q = ν) (hB : 0 ≤ B)
    {g : α → ℝ} {G : ℝ} (hg : ∀ i, g i - (P i).expect g =
      innovationProduct P a.v b.v i - μ.expect (innovationProduct P a.v b.v))
    (size : ∀ i, |g i| ≤ G) :
    |μ.expect (innovationProduct P a.v b.v) - ν.expect (innovationProduct Q a.w b.w)| ≤
      δ * G + (δ * (B * B) + 2 * B * (K * (ε + δ * H) + δ * H)) := by
  refine (abs_sub_le _ _ _).trans (add_le_add (rows.stationary hν hg size)
    (ν.abs_expect_sub_le_of_forall _ _ ?_))
  intro i
  let x := fun j ↦ a.v j - (P i).expect a.v
  let y := fun j ↦ b.v j - (P i).expect b.v
  let u := fun j ↦ a.w j - (Q i).expect a.w
  let w := fun j ↦ b.w j - (Q i).expect b.w
  let F := fun j ↦ x j * y j
  have hf (j : α) : |F j| ≤ B * B := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (a.left i j) (b.left i j) (abs_nonneg _) hB
  unfold innovationProduct
  refine (abs_sub_le _ ((Q i).expect F) _).trans (add_le_add (rows i F _ hf)
    ((Q i).abs_expect_sub_le_of_forall _ _ ?_))
  intro j
  change |x j * y j - u j * w j| ≤ _
  rw [show x j * y j - u j * w j =
    (x j - u j) * y j + u j * (y j - w j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have ha := a.innovation_error cond rows i j
  have hb := b.innovation_error cond rows i j
  linarith only [mul_le_mul ha (b.left i j) (abs_nonneg _) ((abs_nonneg _).trans ha),
    mul_le_mul (a.right i j) hb (abs_nonneg _) hB]

/-- The transport witness needs no supplied size bound. Subtract its value
at one state and use conditioning on the row product itself. -/
theorem innovation_covariance_error_of_condition (a b : RewardPair P Q ε H B)
    (cond : PoissonCondition P K) (rows : RowError P Q δ)
    (hν : finMixture ν Q = ν) (hB : 0 ≤ B)
    {g : α → ℝ} (hg : ∀ i, g i - (P i).expect g =
      innovationProduct P a.v b.v i - μ.expect (innovationProduct P a.v b.v)) :
    |μ.expect (innovationProduct P a.v b.v) - ν.expect (innovationProduct Q a.w b.w)| ≤
      δ * (K * (B * B)) + (δ * (B * B) + 2 * B * (K * (ε + δ * H) + δ * H)) := by
  let f := innovationProduct P a.v b.v
  have hf (i : α) : |f i| ≤ B * B := by
    have h := (P i).abs_expect_sub_le_of_forall
      (fun j ↦ (a.v j - (P i).expect a.v) * (b.v j - (P i).expect b.v))
      (fun _ ↦ 0) (C := B * B) (fun j ↦ by
        rw [sub_zero, abs_mul]
        exact mul_le_mul (a.left i j) (b.left i j) (abs_nonneg _) hB)
    rwa [expect_const, sub_zero] at h
  have span := cond g (-μ.expect f) (B * B) (by
    intro i
    rw [hg, sub_neg_eq_add, sub_add_cancel]
    exact hf i)
  have ne : Nonempty α := by
    by_contra! h
    have hz := μ.sum_one
    simp at hz
  let k := Classical.choice ne
  apply innovation_covariance_error a b cond rows hν hB (g := fun i ↦ g i - g k)
  · intro i
    rw [expect_sub, expect_const]
    linarith [hg i]
  · exact span k

/-- With probability p redraw a fair sign, otherwise keep the old sign. -/
def refreshSign (p : unitInterval) (i : Bool) : FinDist Bool :=
  mixture p FinDist.uniform (FinDist.pure i)

/-- The same centered unit reward is used at every refresh probability. -/
def signReward (i : Bool) : ℝ := if i then 1 else -1

/-- Exact risk for the sticky sign process. -/
theorem refreshSign_rate (p : unitInterval) (hp : 0 < (p : ℝ))
    (F : ℕ → Bool → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z =
      (refreshSign p i).expect fun j ↦ F n j (z + signReward i)) :
    Filter.Tendsto (fun n : ℕ ↦ FinDist.uniform.expect (fun i ↦ F n i 0) / n)
      Filter.atTop (nhds (2 / (p : ℝ) - 1)) := by
  let v := fun i ↦ signReward i / (p : ℝ)
  have stat : finMixture FinDist.uniform (refreshSign p) = FinDist.uniform := by
    apply FinDist.ext
    intro i
    rw [finMixture_pmf]
    simp only [Fintype.sum_bool, refreshSign, mixture_pmf]
    cases i <;> norm_num [uniform_pmf, pure_pmf] <;> ring
  have hv (i : Bool) (_ : 0 < FinDist.uniform.pmf i) :
      signReward i + ((refreshSign p i).expect v - v i) = 0 := by
    rw [refreshSign, expect_mixture, expect_pure]
    cases i <;> norm_num [expect_eq_sum,
      Fintype.sum_bool, uniform_pmf, v, signReward] <;> field_simp <;> ring
  have row (i : Bool) : (refreshSign p i).expect
      (fun j ↦ (v j - (refreshSign p i).expect v) ^ 2) = 2 / (p : ℝ) - 1 := by
    rw [show (refreshSign p i).expect v = v i - signReward i by
      linarith [hv i (by norm_num [uniform_pmf])]]
    rw [refreshSign, expect_mixture, expect_pure]
    cases i <;> norm_num [expect_eq_sum,
      Fintype.sum_bool, uniform_pmf, v, signReward] <;> field_simp <;> ring
  simpa only [row, expect_const] using reward_variance_rate stat hv F h0 hs

/-- Halving the refresh probability has row error at most p but raises the
rate by 2/p. Hence an arbitrarily small model change can have unbounded cost
even with a common stationary law and identical bounded rewards. -/
theorem refreshSign_gap (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∃ q : unitInterval, 0 < (q : ℝ) ∧ RowError (refreshSign p) (refreshSign q) p ∧
      (2 / (q : ℝ) - 1) - (2 / (p : ℝ) - 1) = 2 / (p : ℝ) := by
  let q : unitInterval := ⟨(p : ℝ) / 2, by constructor <;> linarith [p.2.2]⟩
  refine ⟨q, half_pos hp, ?_, ?_⟩
  · intro i f M hf
    unfold refreshSign
    rw [expect_mixture, expect_mixture, expect_pure, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, show (q : ℝ) = (p : ℝ) / 2 from rfl]
    have h := FinDist.uniform.abs_expect_sub_le_of_forall f (fun _ ↦ 0) (C := M)
      (fun j ↦ by simpa using hf j)
    rw [expect_const, sub_zero] at h
    rw [show (p : ℝ) * FinDist.uniform.expect f + (1 - (p : ℝ)) * f i -
      ((p : ℝ) / 2 * FinDist.uniform.expect f + (1 - (p : ℝ) / 2) * f i) =
      (p : ℝ) / 2 * (FinDist.uniform.expect f - f i) by ring, abs_mul,
      abs_of_pos (half_pos hp)]
    exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h (hf i)))
      (half_pos hp).le).trans_eq (by ring)
  · rw [show (q : ℝ) = (p : ℝ) / 2 from rfl]
    field_simp
    ring

/-- The inverse bound itself must deteriorate on this family. -/
theorem refreshSign_condition (p : unitInterval)
    (cond : PoissonCondition (refreshSign p) K) : 2 ≤ K * (p : ℝ) := by
  have h (i : Bool) :
      |signReward i - (refreshSign p i).expect signReward - 0| ≤ (p : ℝ) := by
    rw [refreshSign, expect_mixture, expect_pure, sub_zero, abs_le]
    cases i <;> norm_num [expect_eq_sum, Fintype.sum_bool, uniform_pmf, signReward] <;>
      linarith [p.2.1]
  have he := cond signReward 0 p h false true
  norm_num [signReward] at he
  exact he

end

end MathEconLib.Probability.FinDist
