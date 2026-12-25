/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLibTest.GameTheory.Stochastic.Punishment
public import MathEconLibTest.GameTheory.Stochastic.UniformPayoff

/-!
# Repeating the equilibrium of the stage game

If both players of the repeated prisoners' dilemma always defect, each gets one at every date, and
no strategy of a single player gets more. So one for each player is a uniform equilibrium payoff.
Both players would get two if they changed to cooperation together, so the example also checks that
only one player deviates at a time.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.GameTheory.Stochastic

/-- Both players defect after every history. -/
def alwaysDefect : Profile Choices := follow fun _ _ ↦ false

theorem stream_alwaysDefect (i : Bool) (t : ℕ) : dilemma.stream () alwaysDefect i t = 1 := by
  suffices H : ∀ h, dilemma.stage alwaysDefect i t h () = 1 from H []
  induction t with
  | zero => intro h; rw [alwaysDefect, stage_follow_zero]; simp [dilemma, repeated]
  | succ t ih => intro h; rw [alwaysDefect, stage_follow_succ]; exact ih _

/-- The opponent of a deviating player still defects. -/
theorem opponent_defects {i : Bool} {τ : Strategy Choices i} {h : History Choices}
    {a : JointAction Choices ()}
    (ha : a ∈ (jointLaw (Function.update alwaysDefect i τ) h ()).support) : a (!i) = false := by
  have prob : ∏ j, (Function.update alwaysDefect i τ j h ()).pmf (a j) ≠ 0 :=
    (Finset.mem_filter.mp ha).2.ne'
  have factor := Finset.prod_ne_zero_iff.mp prob (!i) (Finset.mem_univ _)
  rw [Function.update_of_ne (by simp)] at factor
  by_contra hne
  exact factor (FinDist.pure_pmf_of_ne (Ne.symm hne))

/-- A deviating player expects at most one at every date. -/
theorem stage_deviation_mem (i : Bool) (τ : Strategy Choices i) (t : ℕ) (h : History Choices) :
    0 ≤ dilemma.stage (Function.update alwaysDefect i τ) i t h () ∧
      dilemma.stage (Function.update alwaysDefect i τ) i t h () ≤ 1 := by
  induction t generalizing h with
  | zero =>
    refine ⟨FinDist.expect_nonneg _ _ fun a ↦ ?_, (FinDist.expect_mono_of_support _ _ (fun _ ↦ 1)
      fun a ha ↦ ?_).trans_eq (FinDist.expect_const _ _)⟩
    · simp only [dilemma, repeated]
      split_ifs <;> norm_num
    · cases own : a i <;> simp [dilemma, repeated, opponent_defects ha, own]
  | succ t ih =>
    refine ⟨FinDist.expect_nonneg _ _ fun a ↦ FinDist.expect_nonneg _ _ fun _ ↦ (ih _).1, ?_⟩
    refine (FinDist.expect_mono _ _ (fun _ ↦ 1) fun a ↦ ?_).trans_eq (FinDist.expect_const _ _)
    exact (FinDist.expect_mono _ _ (fun _ ↦ 1) fun _ ↦ (ih _).2).trans_eq
      (FinDist.expect_const _ _)

theorem delivers_alwaysDefect {E : (ℕ → ℝ) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (const : E (fun _ ↦ 1) = 1) (le : ∀ x : ℕ → ℝ, (∀ t, 0 ≤ x t ∧ x t ≤ 1) → E x ≤ 1) :
    dilemma.Delivers E (fun _ _ ↦ 1) ε alwaysDefect := by
  rw [Game.delivers_iff]
  rintro ⟨⟩ i
  rw [show dilemma.stream () alwaysDefect i = fun _ ↦ 1 from funext (stream_alwaysDefect i), const]
  exact ⟨by simpa using hε.le, fun τ ↦
    (le _ fun t ↦ stage_deviation_mem i τ t []).trans (by linarith)⟩

/-- One for each player is a uniform equilibrium payoff of the repeated prisoners' dilemma. -/
theorem dilemma_uniform : dilemma.IsUniformEquilibriumPayoff (fun _ _ ↦ 1) := by
  refine fun ε hε ↦ ⟨alwaysDefect, 1, 1 / 2, one_pos, by norm_num, by norm_num,
    fun n hn ↦ ?_, fun l hl hle ↦ ?_⟩
  · refine delivers_alwaysDefect hε ?_ fun x hx ↦ average_le_one x (fun t ↦ (hx t).2) n
    have pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    simp [average, pos]
  · have le_one : l ≤ 1 := hle.trans (by norm_num)
    refine delivers_alwaysDefect hε ?_ fun x hx ↦ discounted_le_one x hx hl le_one
    simp [discounted, (hasSum_weights hl le_one).tsum_eq]

end MathEconLibTest.GameTheory.Stochastic
