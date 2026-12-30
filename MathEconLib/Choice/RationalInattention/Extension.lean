/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Revealed

/-!
# Extending revealed costs to arbitrary finite experiments

For finitely many observed contexts, the maximum of each context's gross value
minus its observed net payoff defines a cost on every finite-signal experiment.
It recovers the chosen supporting costs on observed experiments and deters deviations.
Subtracting the common cost of uninformative experiments makes every cost nonnegative
and every uninformative experiment free, while preserving deterrence and recovery
of the equally shifted observed costs.
`Garbling` proves monotonicity under garbling. This construction is independent of Shannon costs.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI.Revealed

variable {Ω J T K : Type*} [Fintype Ω] [Fintype J] [Nonempty J]
  [Fintype T] [Nonempty T] [Fintype K]

/-- Expected payoff from an arbitrary finite experiment and deterministic decision rule. -/
def experimentPayoff (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (e : Ω → FinDist K) (t : T) (r : K → J) : ℝ :=
  ∑ k, ∑ ω, μ.pmf ω * (e ω).pmf k * u t ω (r k)

/-- Optimized gross value of an arbitrary finite experiment. -/
def experimentGross (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (e : Ω → FinDist K) (t : T) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (experimentPayoff μ u e t)

/-- Extend the chosen supporting costs using the associated net payoff levels. -/
def extendedCost (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) (c : T → ℝ) (e : Ω → FinDist K) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty
    (fun t ↦ experimentGross μ u e t - (observedPayoff μ u p t - c t))

variable (μ : FinDist Ω) (u : T → Ω → J → ℝ)
  (p : T → Ω → FinDist J) (c : T → ℝ)

omit [Fintype T] [Nonempty T] in
/-- Gross value bounds the payoff of each decision rule. -/
theorem experimentPayoff_le_gross (e : Ω → FinDist K) (t : T) (r : K → J) :
    experimentPayoff μ u e t r ≤ experimentGross μ u e t := by
  classical
  exact Finset.le_sup' _ (Finset.mem_univ r)

omit [Fintype T] [Nonempty T] in
/-- A bound on every deterministic rule is equivalent to a bound on gross value. -/
theorem experimentGross_le_iff (e : Ω → FinDist K) (t : T) (b : ℝ) :
    experimentGross μ u e t ≤ b ↔ ∀ r, experimentPayoff μ u e t r ≤ b := by
  classical
  have h := Finset.sup'_le_iff
    (s := (Finset.univ : Finset (K → J))) Finset.univ_nonempty
    (experimentPayoff μ u e t) (a := b)
  exact h.trans (by simp only [Finset.mem_univ, forall_true_left])

omit [Fintype T] [Nonempty T] in
/-- Evaluating an observed rule as an experiment recovers its cross-context gross value. -/
theorem experimentGross_observed (t s : T) :
    experimentGross μ u (p s) t = grossValue μ u p t s := by
  rfl

/-- The proposed cost covers each context's gain over its supporting net payoff. -/
theorem gross_surplus_le_extendedCost (e : Ω → FinDist K) (t : T) :
    experimentGross μ u e t - (observedPayoff μ u p t - c t) ≤
      extendedCost μ u p c e := by
  classical
  exact Finset.le_sup'
    (fun v ↦ experimentGross μ u e v - (observedPayoff μ u p v - c v))
    (Finset.mem_univ t)

/-- Bound the extension by checking every context separately. -/
theorem extendedCost_le_iff (e : Ω → FinDist K) (b : ℝ) :
    extendedCost μ u p c e ≤ b ↔ ∀ t,
      experimentGross μ u e t - (observedPayoff μ u p t - c t) ≤ b := by
  classical
  have h := Finset.sup'_le_iff
    (s := (Finset.univ : Finset T)) Finset.univ_nonempty
    (fun t ↦ experimentGross μ u e t - (observedPayoff μ u p t - c t)) (a := b)
  exact h.trans (by simp only [Finset.mem_univ, forall_true_left])

/-- Every finite-signal deviation is deterred by the constructed extension. -/
theorem extendedCost_deters (e : Ω → FinDist K) (t : T) (r : K → J) :
    experimentPayoff μ u e t r - extendedCost μ u p c e ≤
      observedPayoff μ u p t - c t := by
  have h₁ := experimentPayoff_le_gross μ u e t r
  have h₂ := gross_surplus_le_extendedCost μ u p c e t
  linarith

/-- Rationalizing observed costs are recovered exactly on each observed experiment. -/
theorem extendedCost_observed (hc : Rationalizes μ u p c) (s : T) :
    extendedCost μ u p c (p s) = c s := by
  apply le_antisymm
  · apply (extendedCost_le_iff μ u p c (p s) (c s)).2
    intro t
    have h : experimentGross μ u (p s) t ≤
        observedPayoff μ u p t - c t + c s :=
      (experimentGross_le_iff μ u (p s) t _).2 fun r ↦ by
        have hh := hc t s r
        change reassignedPayoff μ u p t s r ≤ _
        linarith
    linarith
  · have h₁ := gross_surplus_le_extendedCost μ u p c (p s) s
    have h₂ := experimentPayoff_le_gross μ u (p s) s id
    change observedPayoff μ u p s ≤ experimentGross μ u (p s) s at h₂
    linarith

/-- The extension is the smallest cost that deters all contexts from the experiment. -/
theorem extendedCost_le_of_deters (e : Ω → FinDist K) (d : ℝ)
    (hd : ∀ t r, experimentPayoff μ u e t r - d ≤ observedPayoff μ u p t - c t) :
    extendedCost μ u p c e ≤ d := by
  apply (extendedCost_le_iff μ u p c e d).2
  intro t
  have h : experimentGross μ u e t ≤ observedPayoff μ u p t - c t + d :=
    (experimentGross_le_iff μ u e t _).2 fun r ↦ by
      have := hd t r
      linarith
  linarith

omit [Fintype T] [Nonempty T] [Fintype J] [Nonempty J] in
/-- Ignoring a signal gives the prior expected payoff of the chosen constant act. -/
theorem experimentPayoff_constant_rule (e : Ω → FinDist K) (t : T) (a : J) :
    experimentPayoff μ u e t (fun _ ↦ a) = μ.expect (fun ω ↦ u t ω a) := by
  simp only [experimentPayoff, FinDist.expect_eq_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_mul, (e ω).sum_one, one_mul]

omit [Fintype T] [Nonempty T] in
/-- An uninformative experiment is worth no more than any experiment. -/
theorem experimentGross_constant_le {L : Type*} [Fintype L]
    (ν : FinDist L) (e : Ω → FinDist K) (t : T) :
    experimentGross μ u (fun _ ↦ ν) t ≤ experimentGross μ u e t := by
  apply (experimentGross_le_iff μ u _ t _).2
  intro r
  have he : experimentPayoff μ u (fun _ ↦ ν) t r =
      ∑ l, ν.pmf l * μ.expect (fun ω ↦ u t ω (r l)) := by
    simp only [experimentPayoff, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro ω _
    ring
  rw [he]
  calc
    _ ≤ ∑ l, ν.pmf l * experimentGross μ u e t := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (ν.nonneg l)
      rw [← experimentPayoff_constant_rule μ u e t (r l)]
      exact experimentPayoff_le_gross μ u e t _
    _ = _ := by rw [← Finset.sum_mul, ν.sum_one, one_mul]

/-- The extension respects pointwise gross-value comparisons. -/
theorem extendedCost_mono {L : Type*} [Fintype L]
    (e₁ : Ω → FinDist L) (e₂ : Ω → FinDist K)
    (h : ∀ t, experimentGross μ u e₁ t ≤ experimentGross μ u e₂ t) :
    extendedCost μ u p c e₁ ≤ extendedCost μ u p c e₂ := by
  apply (extendedCost_le_iff μ u p c e₁ _).2
  intro t
  exact (sub_le_sub_right (h t) _).trans (gross_surplus_le_extendedCost μ u p c e₂ t)

/-- Subtracting the cost of an uninformative experiment makes all costs nonnegative. -/
theorem normalizedCost_nonneg {L : Type*} [Fintype L]
    (ν : FinDist L) (e : Ω → FinDist K) :
    0 ≤ extendedCost μ u p c e - extendedCost μ u p c (fun _ ↦ ν) := by
  exact sub_nonneg.mpr (extendedCost_mono μ u p c _ _
    (fun t ↦ experimentGross_constant_le μ u ν e t))

/-- All uninformative experiments have the same cost, regardless of their signal alphabet. -/
theorem extendedCost_constant_eq {L : Type*} [Fintype L]
    (ν : FinDist L) (η : FinDist K) :
    extendedCost μ u p c (fun _ ↦ ν) = extendedCost μ u p c (fun _ ↦ η) := by
  apply le_antisymm
  · exact extendedCost_mono μ u p c _ _
      (fun t ↦ experimentGross_constant_le μ u ν _ t)
  · exact extendedCost_mono μ u p c _ _
      (fun t ↦ experimentGross_constant_le μ u η _ t)

/-- Constant experiments are free after normalization by any constant experiment. -/
theorem normalizedCost_constant_zero {L : Type*} [Fintype L]
    (ν : FinDist L) (η : FinDist K) :
    extendedCost μ u p c (fun _ ↦ η) - extendedCost μ u p c (fun _ ↦ ν) = 0 := by
  rw [extendedCost_constant_eq μ u p c ν η, sub_self]

/-- Normalization recovers the observed costs with the same common subtraction. -/
theorem normalizedCost_observed {L : Type*} [Fintype L]
    (ν : FinDist L) (hc : Rationalizes μ u p c) (s : T) :
    extendedCost μ u p c (p s) - extendedCost μ u p c (fun _ ↦ ν) =
      c s - extendedCost μ u p c (fun _ ↦ ν) := by
  rw [extendedCost_observed μ u p c hc s]

/-- Subtracting a common normalization from all costs preserves deterrence. -/
theorem shiftedCost_deters (e : Ω → FinDist K) (t : T) (r : K → J) (b : ℝ) :
    experimentPayoff μ u e t r - (extendedCost μ u p c e - b) ≤
      observedPayoff μ u p t - (c t - b) := by
  have := extendedCost_deters μ u p c e t r
  linarith

end MathEconLib.Choice.RI.Revealed
