/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.SharedOutage
import Mathlib.Tactic.NormNum

/-!
# Identical aggregate outages, different investment values

Each site fails half the time in each state. In one state outages coincide,
in the other they alternate. Swapping these states leaves the entire unconditional
law unchanged but raises expected delivered service by a quarter of a unit.
-/

@[expose] public noncomputable section

namespace MathEconLibTest.SharedOutage

open MathEconLib.Probability MathEconLib.Optimization.SharedOutage

/-- If the flag is true, both sites fail together. Otherwise exactly one fails. -/
def outages (shared : Bool) : FinDist (Bool × Bool) :=
  ⟨fun b ↦ if (b.1 == b.2) = shared then 1 / 2 else 0, by
    constructor
    · intro b
      dsimp only
      split <;> norm_num
    · cases shared <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool]⟩

/-- Residual demand is one in the state with redundant capacity, two elsewhere. -/
def need (s : Bool) : ℝ := if s then 1 else 2

private theorem law_pmf (s : Bool) (b : Bool × Bool) :
    (outages s) b = if (b.1 == b.2) = s then 1 / 2 else 0 := rfl

private theorem leftRate (s : Bool) : firstRate (outages s) = 1 / 2 := by
  cases s <;> norm_num [firstRate, law_pmf]

private theorem rightRate (s : Bool) : secondRate (outages s) = 1 / 2 := by
  cases s <;> norm_num [secondRate, law_pmf]

-- Equality holds for every cell of the unconditional distribution.
example (b : Bool × Bool) :
    (FinDist.uniform (α := Bool)).expect (fun s ↦ (outages s).pmf b) =
      (FinDist.uniform (α := Bool)).expect (fun s ↦ (outages (!s)).pmf b) := by
  simp only [FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf, Bool.not_true,
    Bool.not_false, add_comm]

private theorem gain :
    serviceGain FinDist.uniform outages (fun s ↦ outages (!s)) need 1 1 = 1 / 4 := by
  norm_num [serviceGain, FinDist.expect_eq_sum, Fintype.sum_bool, FinDist.uniform_pmf,
    Fintype.card_bool, smul_eq_mul, joint, law_pmf, need, overlap]

-- Price 12 times 1/4 extra service, less 1 extra operating cost, for 4 periods.
example (extra : ℝ) :
    portfolio FinDist.uniform need 1 1 12 4 outages 0 0 ≤
      portfolio FinDist.uniform need 1 1 12 4 (fun s ↦ outages (!s)) 1 extra ↔ extra ≤ 8 := by
  rw [separation_pays_iff _ _ _ _ _ _ _ _
    (by intro s; rw [leftRate, leftRate]) (by intro s; rw [rightRate, rightRate])
    (by intro s; cases s <;> norm_num [need]), gain]
  norm_num

-- Independence overprices the common feeder by three per period at demand one.
example :
    value FinDist.uniform 1 1 1 12 1 0 0 - value (outages true) 1 1 1 12 1 0 0 = 3 := by
  rw [independence_error _ _ _ _ _ (by norm_num)]
  all_goals norm_num [covariance, firstRate, secondRate, joint, overlap, law_pmf,
    FinDist.uniform_pmf, Fintype.card_prod, Fintype.card_bool]

end MathEconLibTest.SharedOutage
