/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Finance.FixedIncome.QuoteGrid
import Mathlib.Tactic.NormNum

/-! A quoted intermediate price halves the sharp reserve for the same signed schedule. -/

public section

namespace MathEconLib.FixedIncome.Tests

open MathEconLib.FixedIncome Finset
/-- A payment followed by an equal receipt and a zero final payment. -/
def flow (i : ℕ) : ℝ := if i = 0 then 10 else if i = 1 then -10 else 0
/-- Two quoted future maturities at dates two and four. -/
noncomputable def grid : QuoteGrid 3 2 where
  date i := 2*i
  price i := if i = 0 then 1 else if i = 1 then 9/10 else 4/5
  start := rfl
  finish := rfl
  ordered := by intro a _ b _ h; dsimp; omega
  today := by simp
  falling := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with h|h <;> subst i <;> norm_num
  nonneg := by norm_num

example (B : ℝ) :
    (0 ≤ B ∧ ∀ d, grid.Fits d → ∑ i ∈ range 3, d (i + 1) * flow i ≤ B) ↔ 1 ≤ B := by
  have hp : grid.Peaks flow (fun j ↦ j + 1) := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with h|h <;> subst j <;>
      refine ⟨by decide, by decide, ?_⟩ <;> intro i hi hu <;> simp [grid] at hi hu <;>
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h|h|h|h <;>
      subst i <;> first | omega | norm_num [cumulativeLiability, sum_range_succ, flow]
  rw [grid.reserve_iff flow _ hp]
  norm_num [QuoteGrid.peakValue, grid, cumulativeLiability, sum_range_succ, flow, max_def]

example (B : ℝ) :
    (0 ≤ B ∧ ∀ d, FitsQuote 3 (4/5) d → ∑ i ∈ range 3, d (i + 1) * flow i ≤ B) ↔ 2 ≤ B := by
  have hp : ∀ i ≤ 3, cumulativeLiability flow i ≤ cumulativeLiability flow 1 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h|h|h|h <;>
      subst i <;> norm_num [cumulativeLiability, sum_range_succ, flow]
  rw [reserve_iff flow (by norm_num) (by decide : 1 ≤ 3) hp]
  norm_num [cumulativeLiability, sum_range_succ, flow, max_def]
end MathEconLib.FixedIncome.Tests
