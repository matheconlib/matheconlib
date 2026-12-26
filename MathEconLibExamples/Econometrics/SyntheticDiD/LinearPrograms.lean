/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Estimator
public import MathEconLibExamples.Econometrics.SyntheticDiD.Ties
public import MathEconLibExamples.Econometrics.SyntheticDiD.Range

/-!
# Diagnosing ties by linear programming

After one exact fit, all other unpenalized fits match the same predictor contrasts.
A second nonlinear optimization is unnecessary. The bounds on the estimate are
the minimum and maximum of a linear objective on a simplex with moment equalities.
No strict positivity of individual weights is required.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD

/-- The range of any linear functional over optimizers is a nonempty closed
interval. With positive ridge the two endpoints coincide. -/
theorem fit_range {X J : Type*} [Fintype X] [Fintype J] {x : X → J → ℝ}
    {y : J → ℝ} {r : ℝ} {w : FinDist X} {a : ℝ} (hr : 0 ≤ r)
    (hw : IsFit x y r w a) (j₀ : J) (f : X → ℝ) :
    ∃ lo hi : ℝ, lo ≤ hi ∧
      (fun v : FinDist X ↦ v.expect f) '' {v | ∃ b, IsFit x y r v b} = Set.Icc lo hi := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp_rw [hw.exists_zero_iff _ j₀]
    exact moment_range w (fun i j ↦ x i j - x i j₀) f
  · refine ⟨_, _, le_refl (w.expect f), ?_⟩
    rw [Set.Icc_self]
    ext z
    constructor
    · rintro ⟨v, ⟨b, hv⟩, rfl⟩
      rw [IsFit.weights_unique _ _ h hv hw]
      exact Set.mem_singleton _
    · rintro (rfl : z = w.expect f)
      exact ⟨w, ⟨a, hw⟩, rfl⟩

variable {C I B A : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

private theorem exchange_expect {X J : Type*} [Fintype X] [Fintype J]
    (u : FinDist X) (v : FinDist J) (f : X → J → ℝ) :
    u.expect (fun i ↦ v.expect (f i)) = v.expect (fun j ↦ u.expect (fun i ↦ f i j)) := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

/-- The estimate using a single pre date, holding the donor weights fixed. -/
noncomputable def timePayoff (Y : Panel C I B A) (b : B) : ℝ :=
  (ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a))) -
    ν.expect (fun i ↦ Y (.inr i) (.inl b))) -
  (ω.expect (fun c ↦ π.expect (fun a ↦ Y (.inl c) (.inr a))) -
    ω.expect (fun c ↦ Y (.inl c) (.inl b)))

/-- The estimate using a single donor, holding the time weights fixed. -/
noncomputable def unitPayoff (Y : Panel C I B A) (c : C) : ℝ :=
  (ν.expect (fun i ↦ π.expect (fun a ↦ Y (.inr i) (.inr a))) -
    ν.expect (fun i ↦ l.expect (fun b ↦ Y (.inr i) (.inl b)))) -
  (π.expect (fun a ↦ Y (.inl c) (.inr a)) - l.expect (fun b ↦ Y (.inl c) (.inl b)))

theorem contrast_eq_time (Y : Panel C I B A) :
    contrast ω ν l π Y = l.expect (timePayoff ω ν π Y) := by
  unfold contrast timePayoff
  rw [exchange_expect ν l (fun i b ↦ Y (.inr i) (.inl b)),
    exchange_expect ω l (fun c b ↦ Y (.inl c) (.inl b))]
  simp only [expect_sub', FinDist.expect_const]

theorem contrast_eq_unit (Y : Panel C I B A) :
    contrast ω ν l π Y = ω.expect (unitPayoff ν l π Y) := by
  unfold contrast unitPayoff
  simp only [expect_sub', FinDist.expect_const]

/-- With a unique donor fit from a positive penalty, one optimal time vector and
an arbitrary anchor donor describe the *entire* set of estimates. The right-hand
side is the image of a polytope under a linear functional. -/
theorem estimates_eq_timeLP {Y : Panel C I B A} {r a b : ℝ} (hr : 0 < r)
    (hw : unitFit ν Y r ω a) (hl : timeFit π Y 0 l b) (c₀ : C) :
    estimates ν π Y r 0 =
      (fun v : FinDist B ↦ v.expect (timePayoff ω ν π Y)) ''
      {v | ∀ c, v.expect (fun t ↦ Y (.inl c) (.inl t) - Y (.inl c₀) (.inl t)) =
                l.expect (fun t ↦ Y (.inl c) (.inl t) - Y (.inl c₀) (.inl t))} := by
  unfold timeFit at hl
  ext θ
  constructor
  · rintro ⟨w, v, a', b', hw', hv, rfl⟩
    have he : w = ω := IsFit.weights_unique _ _ hr hw' hw
    subst w
    exact ⟨v, (hl.exists_zero_iff v c₀).mp ⟨b', hv⟩, (contrast_eq_time ω ν v π Y).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b', hb'⟩ := (hl.exists_zero_iff v c₀).mpr hv
    exact ⟨ω, v, a, b', hw, hb', contrast_eq_time ω ν v π Y⟩

end MathEconLib.Examples.Econometrics.SyntheticDiD
