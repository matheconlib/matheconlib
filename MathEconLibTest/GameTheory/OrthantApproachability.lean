/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite orthant approachability through the public import

In a two-action guessing game, each payoff coordinate is the gain of a fixed guess over
the learner's guess. A best reply to a mixed opponent action makes both coordinates
nonpositive in expectation. The resulting feedback rule bounds regret for both fixed guesses
against every sequence of the two opponent moves.
-/

@[expose] public section

open MathEconLib.GameTheory.Approachability MathEconLib.Probability

namespace MathEconLibTest.GameTheory.OrthantApproachability

example {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (u : A → B → ℝ) (c : ℝ)
    (h : ∀ q : FinDist B, ∃ p : FinDist A, p.expect (fun a ↦ q.expect (u a)) ≤ c) :
    ∃ p : FinDist A, ∀ b : B, p.expect (fun a ↦ u a b) ≤ c :=
  exists_scalar_response u c h

example {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [Nonempty B]
    (g : A → B → EuclideanSpace ℝ ι) {R : ℝ} (hg : ∀ a b, ‖g a b‖ ≤ R)
    (h : ∀ q : FinDist B, ∃ p : FinDist A, ∀ i, p.expect (fun a ↦ q.expect (g a)) i ≤ 0) :
    ∃ play : EuclideanSpace ℝ ι → FinDist A,
      ∀ (b : ℕ → B) (S : ℕ → EuclideanSpace ℝ ι), S 0 = 0 →
        (∀ n, S (n + 1) = S n + (play (S n)).expect (fun a ↦ g a (b n))) →
        ∀ (T : ℕ) (i : ι), S T i ≤ R * Real.sqrt T :=
  exists_orthant_strategy g hg h

/-- Fixed-guess gains from Jingyuan Li's two-action example. Coordinate zero compares with true. -/
def guessGain : Bool → Bool → EuclideanSpace ℝ (Fin 2)
  | true, true => !₂[0, -1]
  | true, false => !₂[0, 1]
  | false, true => !₂[1, 0]
  | false, false => !₂[-1, 0]

example :
    ∃ play : EuclideanSpace ℝ (Fin 2) → FinDist Bool,
      ∀ (b : ℕ → Bool) (S : ℕ → EuclideanSpace ℝ (Fin 2)), S 0 = 0 →
        (∀ n, S (n + 1) = S n + (play (S n)).expect (fun a ↦ guessGain a (b n))) →
        ∀ (T : ℕ) (i : Fin 2), S T i ≤ Real.sqrt T := by
  suffices bound : ∃ play : EuclideanSpace ℝ (Fin 2) → FinDist Bool,
      ∀ (b : ℕ → Bool) (S : ℕ → EuclideanSpace ℝ (Fin 2)), S 0 = 0 →
        (∀ n, S (n + 1) = S n + (play (S n)).expect (fun a ↦ guessGain a (b n))) →
        ∀ (T : ℕ) (i : Fin 2), S T i ≤ (1 : ℝ) * Real.sqrt T by
    simpa only [one_mul] using bound
  apply exists_orthant_strategy guessGain
  · intro a b
    have h : ‖guessGain a b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      cases a <;> cases b <;> norm_num [guessGain]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by norm_num [h])
  · intro q
    rcases le_total (q false) (q true) with h | h
    · refine ⟨FinDist.pure true, fun i ↦ ?_⟩
      rw [FinDist.expect_pure]
      fin_cases i <;>
        (simp [FinDist.expect_eq_sum, guessGain,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
    · refine ⟨FinDist.pure false, fun i ↦ ?_⟩
      rw [FinDist.expect_pure]
      fin_cases i <;>
        (simp [FinDist.expect_eq_sum, guessGain,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith)

end MathEconLibTest.GameTheory.OrthantApproachability

end
