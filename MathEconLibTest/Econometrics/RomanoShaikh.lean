/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib.Statistics.RomanoShaikh.CHT
import MathEconLib.Statistics.RomanoShaikh.Limits
import MathEconLib.Statistics.RomanoShaikh.Profile
import MathEconLibExamples.Econometrics.IntervalCensoring
import Mathlib.Tactic.NormNum

/-!
# Regression checks for simultaneous coverage

Check a genuine second deletion, exact ties, the CHT first-update convention
and a complete uniform application in the presence of an atom at zero.
-/

set_option linter.privateModule false

open MeasureTheory Filter
open MathEconLib.Statistics MathEconLib.Statistics.RomanoShaikh
open MathEconLib.Examples.Econometrics

namespace RomanoShaikhCompatibility

/-- The threshold falls when the last of three candidate values is removed. -/
private noncomputable def cutoff (_ : Unit) (K : Set (Fin 3)) : ℝ := by
  classical
  exact if (2 : Fin 3) ∈ K then 1 else 0

private noncomputable def score (_ : Unit) (θ : Fin 3) : ℝ := θ.val

-- A tie survives step one. After eliminating 2 the same value is rejected.
example : (1 : Fin 3) ∈ stages score cutoff (fun _ => Set.univ) () 1 ∧
    (1 : Fin 3) ∉ stages score cutoff (fun _ => Set.univ) () 2 := by
  norm_num [stages, cutoff, score]

-- The true point survives every iteration, including equality at zero.
example : (0 : Fin 3) ∈ finalRegion score cutoff (fun _ => Set.univ) () := by
  rw [mem_finalRegion_iff]
  intro j
  cases j with
  | zero => exact Set.mem_univ _
  | succ j =>
    change score () 0 ≤ cutoff () _
    unfold cutoff
    split <;> norm_num [score]

-- A large atom at the threshold contributes to the CDF but not the strict tail.
example (p : ℝ) (h : 0 < p) (h1 : p ≤ 1) :
    Quantile.empiricalCutoff (fun _ : Fin 3 => (0 : ℝ)) p = 0 := by
  apply le_antisymm
  · apply Quantile.cutoff_le (Quantile.empiricalCDF_crossing_bddBelow _ h)
    norm_num [Quantile.empiricalCDF]
    exact h1
  · apply Quantile.le_empiricalCutoff_of_below h1
    simpa [Quantile.below] using h

-- Updating on the expanded pilot gives exactly the first CHT raw report.
example {Ω Θ : Type*} (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (q κ c₀ : Ω → ℝ) (ω : Ω) :
    CHT.rawRegion T c q κ c₀ 0 ω =
      oneStep T c (CHT.expandedRegion T c q κ c₀ 0) ω := rfl

-- All assumptions, including the block rate, are proved for this class.
example : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d : IntervalCensoring.Interval,
    Guarantees (IntervalCensoring.sample d) IdentifiedInterval.statistic
      (IntervalCensoring.truth d) n (Nat.sqrt n) (19 / 20) ε :=
  IntervalCensoring.coverage sqrt_blockRate (by norm_num) (by norm_num)

-- The order of quantifiers cannot be weakened by moving the infimum outside.
example [Nonempty IntervalCensoring.Interval] :
    (19 : ℝ) / 20 ≤ liminf (fun n => ⨅ d : IntervalCensoring.Interval,
      (IntervalCensoring.sample d).μ.real {ω | IntervalCensoring.truth d ⊆
        region (IntervalCensoring.sample d) IdentifiedInterval.statistic n
          (Nat.sqrt n) (19 / 20) ω}) atTop :=
  uniform_limit (IntervalCensoring.coverage sqrt_blockRate (by norm_num) (by norm_num))

end RomanoShaikhCompatibility
