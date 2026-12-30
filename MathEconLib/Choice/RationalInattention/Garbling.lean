/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Extension

/-!
# Randomized decisions and Blackwell monotonicity

Randomizing decisions after a finite signal cannot improve the deterministic maximum.
A state-independent garbling is such a randomization followed by a decision rule.
Consequently gross values and the constructed experiment costs are Blackwell monotone.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI.Revealed

variable {Ω J T K L : Type*} [Fintype Ω] [Fintype J] [Nonempty J]
  [Fintype K] [Fintype L]

/-- Payoff when the original signal is randomized into another signal before acting. -/
def randomizedPayoff (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (e : Ω → FinDist K) (q : K → FinDist L) (r : L → J) (t : T) : ℝ :=
  ∑ k, (q k).expect (fun l ↦ ∑ ω, μ.pmf ω * (e ω).pmf k * u t ω (r l))

variable (μ : FinDist Ω) (u : T → Ω → J → ℝ)

/-- Randomized decisions never improve on the deterministic optimum. -/
theorem randomizedPayoff_le_gross (e : Ω → FinDist K)
    (q : K → FinDist L) (r : L → J) (t : T) :
    randomizedPayoff μ u e q r t ≤ experimentGross μ u e t := by
  classical
  let v : K → J → ℝ := fun k a ↦ ∑ ω, μ.pmf ω * (e ω).pmf k * u t ω a
  have hex : ∀ k, ∃ a, ∀ b, v k b ≤ v k a := by
    intro k
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset J)) Finset.univ_nonempty (v k)
    refine ⟨a, fun b ↦ ?_⟩
    rw [← ha]
    exact Finset.le_sup' _ (Finset.mem_univ b)
  choose a ha using hex
  have h : randomizedPayoff μ u e q r t ≤ experimentPayoff μ u e t a := by
    apply Finset.sum_le_sum
    intro k _
    change (q k).expect (fun l ↦ v k (r l)) ≤ v k (a k)
    simp only [FinDist.expect_eq_sum, smul_eq_mul]
    calc
      _ ≤ ∑ l, (q k).pmf l * v k (a k) := by
        exact Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (ha k (r l)) ((q k).nonneg l)
      _ = _ := by rw [← Finset.sum_mul, (q k).sum_one, one_mul]
  exact h.trans (experimentPayoff_le_gross μ u e t a)

omit [Nonempty J] in
/-- A deterministic decision is a special case of a randomized action kernel. -/
theorem randomizedPayoff_pure [DecidableEq J] (e : Ω → FinDist K) (r : K → J) (t : T) :
    randomizedPayoff μ u e (fun k ↦ FinDist.pure (r k)) id t =
      experimentPayoff μ u e t r := by
  classical
  simp only [randomizedPayoff, id_eq, FinDist.expect_pure, experimentPayoff]

/-- The deterministic maximum is also the optimum over all randomized action kernels. -/
theorem experimentGross_le_iff_randomized (e : Ω → FinDist K) (t : T) (b : ℝ) :
    experimentGross μ u e t ≤ b ↔
      ∀ q : K → FinDist J, randomizedPayoff μ u e q id t ≤ b := by
  classical
  constructor
  · intro h q
    exact (randomizedPayoff_le_gross μ u e q id t).trans h
  · intro h
    apply (experimentGross_le_iff μ u e t b).2
    intro r
    rw [← randomizedPayoff_pure μ u e r t]
    exact h _

omit [Fintype J] [Nonempty J] in
/-- A garbling followed by a decision has the original experiment's randomized payoff. -/
theorem experimentPayoff_garbling (e : Ω → FinDist K)
    (g : K → FinDist L) (r : L → J) (t : T) :
    experimentPayoff μ u (fun ω ↦ (e ω).finMixture g) t r =
      randomizedPayoff μ u e g r t := by
  simp only [experimentPayoff, randomizedPayoff, FinDist.finMixture_pmf,
    FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext ω; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- State-independent garbling weakly lowers optimized gross value. -/
theorem experimentGross_garbling_le (e : Ω → FinDist K)
    (g : K → FinDist L) (t : T) :
    experimentGross μ u (fun ω ↦ (e ω).finMixture g) t ≤ experimentGross μ u e t := by
  apply (experimentGross_le_iff μ u _ t _).2
  intro r
  rw [experimentPayoff_garbling μ u e g r t]
  exact randomizedPayoff_le_gross μ u e g r t

/-- The extended cost also deters randomized decision rules on arbitrary finite signals. -/
theorem extendedCost_deters_randomized [Fintype T] [Nonempty T]
    (p : T → Ω → FinDist J) (c : T → ℝ)
    (e : Ω → FinDist K) (q : K → FinDist L) (r : L → J) (t : T) :
    randomizedPayoff μ u e q r t - extendedCost μ u p c e ≤
      observedPayoff μ u p t - c t := by
  have h₁ := randomizedPayoff_le_gross μ u e q r t
  have h₂ := gross_surplus_le_extendedCost μ u p c e t
  linarith

/-- The extended cost is Blackwell monotone for every state-independent finite garbling. -/
theorem extendedCost_garbling_le [Fintype T] [Nonempty T]
    (p : T → Ω → FinDist J) (c : T → ℝ)
    (e : Ω → FinDist K) (g : K → FinDist L) :
    extendedCost μ u p c (fun ω ↦ (e ω).finMixture g) ≤ extendedCost μ u p c e := by
  exact extendedCost_mono μ u p c _ _ (experimentGross_garbling_le μ u e g)

/-- Subtracting a common normalization preserves Blackwell monotonicity. -/
theorem shiftedCost_garbling_le [Fintype T] [Nonempty T]
    (p : T → Ω → FinDist J) (c : T → ℝ)
    (e : Ω → FinDist K) (g : K → FinDist L) (b : ℝ) :
    extendedCost μ u p c (fun ω ↦ (e ω).finMixture g) - b ≤
      extendedCost μ u p c e - b := by
  exact sub_le_sub_right (extendedCost_garbling_le μ u p c e g) b

end MathEconLib.Choice.RI.Revealed
