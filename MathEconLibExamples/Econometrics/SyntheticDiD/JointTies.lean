/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.Ties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint variation across optimal unit and time weights

Optimal time weights with nonnegative ridge have the same control predictions
up to a common intercept. Consequently the interaction between changes of unit
and time weights cancels. The full attainable estimate set can be expressed as
an additive combination of its two one-axis variations around a fitted baseline.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable {ω w : FinDist C} {ν : FinDist I} {l v : FinDist B} {π : FinDist A}
variable {Y : Panel C I B A} {a b : ℝ}

/-- The interaction of arbitrary unit-weight changes with optimal time-weight
changes is zero, for both unpenalized and positively penalized time fits. -/
theorem contrast_ties_add {s : ℝ} (hs : 0 ≤ s)
    (hl : timeFit π Y s l a) (hv : timeFit π Y s v b) :
    contrast w ν v π Y = contrast w ν l π Y +
      contrast ω ν v π Y - contrast ω ν l π Y := by
  rcases eq_or_lt_of_le hs with hzero | hpos
  · subst s
    have hpred := (IsFit.zero_iff hl v b).mp hv
    have hc (c : C) : v.expect (fun t ↦ Y (.inl c) (.inl t)) =
        l.expect (fun t ↦ Y (.inl c) (.inl t)) + (a - b) := by
      have h := hpred c
      linarith
    have he (u : FinDist C) :
        u.expect (fun c ↦ v.expect (fun t ↦ Y (.inl c) (.inl t))) =
        u.expect (fun c ↦ l.expect (fun t ↦ Y (.inl c) (.inl t))) + (a - b) := by
      simp only [hc, expect_add', FinDist.expect_const]
    unfold contrast
    rw [he w, he ω]
    ring
  · have he : l = v := IsFit.weights_unique _ _ hpos hl hv
    subst v
    ring

/-- All jointly fitted estimates decompose into independent one-axis variations
around a fitted baseline. No sign restriction on the unit ridge is needed. -/
theorem mem_estimates_joint_iff (ω : FinDist C) {r s b : ℝ} (hs : 0 ≤ s)
    (hl : timeFit π Y s l b) (θ : ℝ) :
    θ ∈ estimates ν π Y r s ↔
      ∃ (w : FinDist C) (v : FinDist B),
        (∃ a', unitFit ν Y r w a') ∧ (∃ b', timeFit π Y s v b') ∧
        contrast w ν l π Y + contrast ω ν v π Y - contrast ω ν l π Y = θ := by
  constructor
  · rintro ⟨w, v, a', b', hw', hv', hθ⟩
    refine ⟨w, v, ⟨a', hw'⟩, ⟨b', hv'⟩, ?_⟩
    rw [← contrast_ties_add hs hl hv']
    exact hθ
  · rintro ⟨w, v, ⟨a', hw'⟩, ⟨b', hv'⟩, hθ⟩
    refine ⟨w, v, a', b', hw', hv', ?_⟩
    rw [contrast_ties_add (ω := ω) hs hl hv']
    exact hθ

end MathEconLib.Examples.Econometrics.SyntheticDiD
