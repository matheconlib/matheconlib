/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.OptimalStopping
public import MathEconLib.DynamicProgramming.StochasticBellman

/-!
# Stopping as a stochastic decision problem

The extra state is absorbing and pays zero forever. At a live state, true
pays the terminal reward once and moves to the absorbing state. False draws
the next live state. This is the construction proposed by Bo Cowgill in
<https://github.com/matheconlib/matheconlib/issues/474#issuecomment-7735231508>.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.OptimalStopping

variable {S : Type*} [Fintype S] (M : Model S) (β : ℝ≥0)

open Classical in
/-- Add a zero-payoff absorbing state to encode termination. -/
def asStochastic : StochasticBellman.Model (Option S) Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward
    | none, _ => 0
    | some s, true => M.exit s
    | some s, false => M.flow s
  row
    | none, _ => FinDist.pure none
    | some _, true => FinDist.pure none
    | some s, false => FinDist.finMixture (M.row s) (fun i ↦ FinDist.pure (some i))

/-- Extend a live continuation by zero at termination. -/
def extend (v : S → ℝ) : Option S → ℝ
  | none => 0
  | some s => v s

private theorem live_score (v : S → ℝ) (s : S) (a : Bool) :
    StochasticBellman.score (asStochastic M) β (extend v) (some s) a =
      if a then M.exit s else waitValue M β v s := by
  cases a <;> simp [StochasticBellman.score, asStochastic, FinDist.expect_finMixture,
    FinDist.expect_pure, extend, waitValue]

private theorem terminal_score (v : S → ℝ) (a : Bool) :
    StochasticBellman.score (asStochastic M) β (extend v) none a = 0 := by
  simp [StochasticBellman.score, asStochastic, FinDist.expect_pure, extend]

/-- The rule at the terminal state is immaterial. -/
theorem policyStep_asStochastic (π : Option S → Bool) (v : S → ℝ) :
    StochasticBellman.policyStep (asStochastic M) β π (extend v) =
      extend (policyStep M β (fun s ↦ π (some s)) v) := by
  funext i
  cases i with
  | none => exact terminal_score M β v _
  | some s => exact live_score M β v s _

/-- The stochastic maximum coincides with the two stopping branches. -/
theorem bellman_asStochastic (v : S → ℝ) :
    StochasticBellman.bellman (asStochastic M) β (extend v) = extend (bellman M β v) := by
  funext i
  obtain ⟨a, _, ha⟩ := StochasticBellman.attained (asStochastic M) β (extend v) i
  cases i with
  | none => exact ha.trans (terminal_score M β v a)
  | some s =>
    have lower (b : Bool) := StochasticBellman.score_le_bellman (asStochastic M) β (extend v)
      (some s) (a := b) (Finset.mem_univ _)
    change _ = max (M.exit s) (waitValue M β v s)
    apply le_antisymm
    · rw [ha, live_score]
      split <;> simp
    · exact max_le (by simpa only [live_score, ↓reduceIte] using lower true)
        (by simpa only [live_score, Bool.false_eq_true, ↓reduceIte] using lower false)

/-- Discounted optimal values transfer, including the zero terminal value. -/
theorem valueFunction_asStochastic (hβ : β < 1) :
    StochasticBellman.valueFunction (asStochastic M) β hβ =
      extend (valueFunction M β hβ) := by
  symm
  apply (StochasticBellman.contracts (asStochastic M) β hβ).fixedPoint_unique
  exact (bellman_asStochastic M β _).trans (congrArg extend (fixed M β hβ))

end MathEconLib.DynamicProgramming.OptimalStopping
