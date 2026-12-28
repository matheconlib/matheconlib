/-
Copyright (c) 2026 Yannik Ole Schiffner, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner, Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Stochastic.Payoffs

/-!
# Bounds on stochastic-game rewards

A bound on the absolute stage rewards also bounds expected rewards from every public history.
For a finite game, the sum of the absolute entries of the reward table provides such a bound.

## References

* Yannik Ole Schiffner (2026), [continuation and boundedness lemmas for finite stochastic games](https://github.com/matheconlib/matheconlib/issues/991#issuecomment-8003640593).
-/

@[expose] public section

open Finset MathEconLib.Probability

namespace MathEconLib.GameTheory.Stochastic.Game

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type*} [∀ s i, Fintype (A s i)] (G : Game A)

private theorem abs_expect_le {α : Type*} [Fintype α] (d : FinDist α) {f : α → ℝ} {B : ℝ}
    (h : ∀ a, |f a| ≤ B) : |d.expect f| ≤ B := by
  simpa only [FinDist.expect_const, sub_zero] using
    d.abs_expect_sub_le_of_forall f (fun _ ↦ 0) (fun a ↦ by simpa only [sub_zero] using h a)

/-- A uniform absolute bound on the one-stage rewards bounds the expected reward at every date,
including from histories of probability zero. This is the propagation step of Schiffner's
boundedness argument (2026). -/
theorem abs_stage_le_of_forall {B : ℝ}
    (hB : ∀ s i (a : JointAction A s), |(G.stageGame s).payoff i a| ≤ B)
    (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S) : |G.stage σ i t h s| ≤ B := by
  induction t generalizing h s with
  | zero => exact abs_expect_le _ (hB s i)
  | succ t ih => exact abs_expect_le _ fun a ↦ abs_expect_le _ fun s' ↦ ih (⟨s, a⟩ :: h) s'

/-- A finite game's reward tables give a nonnegative absolute bound that works for all profiles,
players, dates, histories, and states (Schiffner 2026). -/
theorem stage_bound :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S), |G.stage σ i t h s| ≤ B := by
  let B : ℝ := ∑ s, ∑ i, ∑ a, |(G.stageGame s).payoff i a|
  have hB : ∀ s i (a : JointAction A s), |(G.stageGame s).payoff i a| ≤ B := by
    intro s i a
    calc
      |(G.stageGame s).payoff i a| ≤ ∑ b, |(G.stageGame s).payoff i b| :=
        single_le_sum (f := fun b ↦ |(G.stageGame s).payoff i b|)
          (fun _ _ ↦ abs_nonneg _) (mem_univ a)
      _ ≤ ∑ j, ∑ b, |(G.stageGame s).payoff j b| :=
        single_le_sum (f := fun j ↦ ∑ b, |(G.stageGame s).payoff j b|)
          (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ i)
      _ ≤ B := single_le_sum (f := fun s ↦ ∑ i, ∑ a, |(G.stageGame s).payoff i a|)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s)
  refine ⟨B, ?_, G.abs_stage_le_of_forall hB⟩
  dsimp only [B]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

end MathEconLib.GameTheory.Stochastic.Game
