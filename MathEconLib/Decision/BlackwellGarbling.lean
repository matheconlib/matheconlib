/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Blackwell garbling and the value of information (finite experiments)

A finite *experiment* about a state `θ : Θ` is a Markov kernel assigning to
each state a probability distribution over finitely many signals.  One
experiment `F` is a *garbling* of another experiment `E` when the signals of
`F` can be simulated from the signals of `E` by a state-independent Markov
kernel: the decision maker who sees `E` can always manufacture the signal
distribution of `F`, so `E` is at least as informative as `F`.  This is the
sufficiency half of Blackwell's (1951) comparison of experiments, in the
finite case.

The *value* of an experiment for a prior `p` and a payoff `u θ a` is the
ex-ante expected payoff under the ex-post optimal action at each signal.
The main theorem, `experimentValue_le_of_isGarbling`, says garbling cannot
increase value, for every prior and every payoff.  The proof is the
simulation argument: every action's signal payoff under `F` is a
garbling-weighted average of its signal payoffs under `E`, hence dominated
by the corresponding average of the optimal signal payoffs under `E`, and
the weights sum to one.  No sign condition on the prior is needed; the
inequality is purely algebraic once the garbling kernel is nonnegative and
row-stochastic.

Garbling is reflexive and transitive (`IsGarbling.refl`, `IsGarbling.trans`),
so it is a preorder on finite experiments: the finite information order.

`bellmanValue_le_of_isGarbling` is the dynamic-programming corollary: when
the payoff of an action is an immediate reward plus a discounted expected
continuation value, a garbled signal never yields a higher one-step Bellman
value.  This is the information-order input to monotone dynamic programming:
value dominance across information structures, with policy monotonicity
(Topkis / Milgrom--Shannon) and measurable selection as separate layers.

What is *not* claimed: the necessity half of Blackwell's theorem (value
dominance for all decision problems implies a garbling exists), which needs
a separating-hyperplane / LP-duality argument, and any extension to
multi-agent private information, where no finite common sufficient
statistic exists in general.

## References

* David Blackwell (1951), "Comparison of Experiments", *Proceedings of the
  Second Berkeley Symposium on Mathematical Statistics and Probability*,
  93--102.
* David Blackwell (1953), "Equivalent Comparisons of Experiments", *Annals
  of Mathematical Statistics* 24(2), 265--272.
  <https://doi.org/10.1214/aoms/1177729032>
-/

@[expose] public section

namespace MathEconLib.Decision

open Finset

/-- A finite experiment about states `Θ` with signals `X`: a Markov kernel
whose rows are probability distributions over signals. -/
structure FiniteExperiment (Θ X : Type*) [Fintype X] where
  /-- The probability of signal `x` in state `θ`. -/
  kernel : Θ → X → ℝ
  kernel_nonneg : ∀ θ x, 0 ≤ kernel θ x
  kernel_sum_one : ∀ θ, ∑ x, kernel θ x = 1

variable {Θ X Y Z A S : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A] [Fintype S]

/-- `IsGarbling E F`: the experiment `F` is a garbling of `E`, i.e. there is
a state-independent Markov kernel `M` on signals with
`F.kernel θ y = ∑ x, E.kernel θ x * M x y` for every state and signal.
Equivalently, `E` is at least as informative as `F` in Blackwell's order. -/
def IsGarbling (E : FiniteExperiment Θ X) (F : FiniteExperiment Θ Y) : Prop :=
  ∃ M : X → Y → ℝ,
    (∀ x y, 0 ≤ M x y) ∧
    (∀ x, ∑ y, M x y = 1) ∧
    ∀ θ y, F.kernel θ y = ∑ x, E.kernel θ x * M x y

/-- The ex-ante expected payoff of taking action `a` after signal `x` of
experiment `E`, under prior weights `p` and payoff `u`. -/
def signalPayoff (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → A → ℝ)
    (x : X) (a : A) : ℝ :=
  ∑ θ, p θ * E.kernel θ x * u θ a

/-- The value of experiment `E`: the sum over signals of the best action's
signal payoff.  With a probability prior this is the ex-ante expected
payoff of the ex-post optimal decision rule. -/
def experimentValue (p : Θ → ℝ) (E : FiniteExperiment Θ X) (u : Θ → A → ℝ) : ℝ :=
  ∑ x, Finset.sup' Finset.univ ⟨Classical.arbitrary A, Finset.mem_univ _⟩
    (signalPayoff p E u x)

/-- Every action's signal payoff is dominated by the optimal signal payoff
at the same signal. -/
theorem signalPayoff_le_sup (p : Θ → ℝ) (E : FiniteExperiment Θ X)
    (u : Θ → A → ℝ) (x : X) (a : A) :
    signalPayoff p E u x a ≤
      Finset.sup' Finset.univ ⟨Classical.arbitrary A, Finset.mem_univ _⟩
        (signalPayoff p E u x) :=
  Finset.le_sup' _ (Finset.mem_univ a)

/-- **Blackwell sufficiency, finite case.**  A garbling never increases the
value of an experiment, for any prior weights and any payoff: the more
informative experiment is worth at least as much to every decision maker. -/
theorem experimentValue_le_of_isGarbling (p : Θ → ℝ)
    {E : FiniteExperiment Θ X} {F : FiniteExperiment Θ Y} (u : Θ → A → ℝ)
    (h : IsGarbling E F) :
    experimentValue p F u ≤ experimentValue p E u := by
  obtain ⟨M, hM_nonneg, hM_sum, hF⟩ := h
  -- Each optimal signal payoff under `F` is dominated by the
  -- garbling-weighted average of optimal signal payoffs under `E`.
  have key : ∀ y : Y,
      Finset.sup' Finset.univ ⟨Classical.arbitrary A, Finset.mem_univ _⟩
          (signalPayoff p F u y) ≤
        ∑ x, M x y *
          Finset.sup' Finset.univ ⟨Classical.arbitrary A, Finset.mem_univ _⟩
            (signalPayoff p E u x) := by
    intro y
    apply Finset.sup'_le
    intro a _
    have hpay : signalPayoff p F u y a = ∑ x, M x y * signalPayoff p E u x a := by
      simp only [signalPayoff, hF, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [hpay]
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (signalPayoff_le_sup p E u x a) (hM_nonneg x y)
  calc experimentValue p F u
      ≤ ∑ y, ∑ x, M x y *
          Finset.sup' Finset.univ ⟨Classical.arbitrary A, Finset.mem_univ _⟩
            (signalPayoff p E u x) :=
        Finset.sum_le_sum fun y _ ↦ key y
    _ = ∑ x, (∑ y, M x y) *
          Finset.sup' Finset.univ ⟨Classical.arbitrary A, Finset.mem_univ _⟩
            (signalPayoff p E u x) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_mul]
    _ = experimentValue p E u := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hM_sum x, one_mul]

omit [Fintype Θ] in
/-- Garbling is reflexive: every experiment is a garbling of itself, via the
identity kernel. -/
theorem IsGarbling.refl (E : FiniteExperiment Θ X) :
    IsGarbling E E := by
  classical
  refine ⟨fun x y ↦ if y = x then 1 else 0, fun x y ↦ by by_cases h : y = x <;> simp [h],
    fun x ↦ ?_, fun θ y ↦ ?_⟩
  · simp
  · simp

omit [Fintype Θ] in
/-- Garbling is transitive: a garbling of a garbling is a garbling, via
composition of the garbling kernels.  Together with `IsGarbling.refl` this
makes Blackwell's comparison a preorder on finite experiments. -/
theorem IsGarbling.trans {E : FiniteExperiment Θ X} {F : FiniteExperiment Θ Y}
    {G : FiniteExperiment Θ Z} (h₁ : IsGarbling E F) (h₂ : IsGarbling F G) :
    IsGarbling E G := by
  obtain ⟨M, hM_nonneg, hM_sum, hF⟩ := h₁
  obtain ⟨N, hN_nonneg, hN_sum, hG⟩ := h₂
  refine ⟨fun x z ↦ ∑ y, M x y * N y z, fun x z ↦ ?_, fun x ↦ ?_, fun θ z ↦ ?_⟩
  · exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (hM_nonneg x y) (hN_nonneg y z)
  · rw [Finset.sum_comm]
    calc ∑ y, ∑ z, M x y * N y z = ∑ y, M x y * ∑ z, N y z :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ y, M x y := Finset.sum_congr rfl fun y _ ↦ by rw [hN_sum y, mul_one]
      _ = 1 := hM_sum x
  · simp only [hG, hF, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Bellman corollary.**  When an action's payoff is an immediate reward
plus a discounted expected continuation value, a garbled signal never
yields a higher one-step Bellman value, for any discount factor, reward,
transition kernel, and continuation value. -/
theorem bellmanValue_le_of_isGarbling (p : Θ → ℝ)
    {E : FiniteExperiment Θ X} {F : FiniteExperiment Θ Y}
    (β : ℝ) (r : Θ → A → ℝ) (trans : Θ → A → S → ℝ) (v : S → ℝ)
    (h : IsGarbling E F) :
    experimentValue p F (fun θ a ↦ r θ a + β * ∑ s, trans θ a s * v s) ≤
      experimentValue p E (fun θ a ↦ r θ a + β * ∑ s, trans θ a s * v s) :=
  experimentValue_le_of_isGarbling p _ h

end MathEconLib.Decision
