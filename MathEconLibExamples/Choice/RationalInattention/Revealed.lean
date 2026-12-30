/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.CaplinDean
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A choice rule that passes NIAS and fails NIAC

Two equally likely states and two actions are indexed by `Bool`. A correct action pays one in
the low-stakes context (`false`) and two in the high-stakes context (`true`). The observed rule
reveals the state at low stakes and always recommends `false` at high stakes. Every recommendation
is optimal given its information, so NIAS holds. However, a common cost would have to price the
informative experiment at most one half above the uninformative experiment at low stakes, and at
least one above it at high stakes. NIAC fails, and `Revealed.caplin_dean` rules out a common
nonnegative, Blackwell-monotone cost on all finite experiments.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.RationalInattention.Revealed

open MathEconLib.Probability MathEconLib.Choice.RI.Revealed

def prior : FinDist Bool := FinDist.uniform

def utility (high state action : Bool) : ℝ :=
  if state = action then (if high then 2 else 1) else 0

def observed (high state : Bool) : FinDist Bool :=
  FinDist.pure (if high then false else state)

/-- A fully informed consumer matches the state. Without information the actions tie. -/
theorem nias : NIAS prior utility observed := by
  intro t j a
  cases t <;> cases j <;> cases a <;>
    norm_num [signalPayoff, prior, utility, observed, FinDist.uniform_pmf, FinDist.pure_pmf,
      Fintype.sum_bool]

private theorem no_supporting_costs : ¬ ∃ c, Rationalizes prior utility observed c := by
  rintro ⟨c, hc⟩
  have low := hc false true id
  have high := hc true false id
  norm_num [reassignedPayoff, observedPayoff, signalPayoff, prior, utility, observed,
    FinDist.uniform_pmf, FinDist.pure_pmf, Fintype.sum_bool] at low high
  linarith

/-- Reallocating the informative experiment to the high-stakes context is profitable. -/
theorem not_niac : ¬ NIAC prior utility observed := by
  intro h
  exact no_supporting_costs ((exists_rationalizes_iff prior utility observed).mpr ⟨nias, h⟩)

/-- The full finite-experiment characterization rejects these otherwise obedient choices. -/
theorem no_experiment_cost :
    ¬ ∃ C : ExperimentCost Bool, ImplementsAll prior utility observed C := by
  intro h
  exact not_niac ((caplin_dean prior utility observed).mp h).2

end MathEconLib.Examples.Choice.RationalInattention.Revealed
