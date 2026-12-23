/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Regression tests for redundant wage signals

A fair signal pays 1 or 9 at high output and a constant 4 at low output.
Under square-root utility, paying 4 everywhere preserves utility even when effort
switches the entire support. Only high output produces savings.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Decision MathEconLib.ContractTheory.HiddenAction

namespace RedundantSignalTest

private noncomputable def output (a : Bool) : FinDist Bool := FinDist.pure a

private noncomputable def signal (_ : Bool) : FinDist Bool := FinDist.uniform

private noncomputable def wage (z : Bool × Bool) : ℝ :=
  if z.1 then (if z.2 then 9 else 1) else 4

private theorem rows (x : Bool) :
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (signal x) (wage ∘ Prod.mk x) 4 := by
  have h4 : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  have h9 : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2
    (by norm_num)
  cases x <;> norm_num [IsCertaintyEquivalent, signal, wage, FinDist.expect_eq_sum,
    Fintype.sum_bool, FinDist.uniform_pmf, h4, h9]

example (c : Bool → ℝ) :
    agentUtility output Real.sqrt c (fun _ ↦ 4) =
      agentUtility (jointSignal output signal) Real.sqrt c wage :=
  agentUtility_jointSignal output signal c (t := fun _ ↦ 4) rows

example (a : Bool) :
    (jointSignal output signal a).expect wage - (output a).expect (fun _ ↦ (4 : ℝ)) =
      if a then 1 else 0 := by
  rw [jointSignal_savings, output, FinDist.expect_pure]
  cases a <;> norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool,
    FinDist.uniform_pmf]

/-- The constant wage `4` weakly saves in every row: the low row pays `4` for sure and
the high row pays `1` or `9` with equal probability. -/
private theorem rows_le (x : Bool) :
    (fun _ ↦ (4 : ℝ)) x ≤ (signal x).expect (wage ∘ Prod.mk x) := by
  cases x <;> norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool,
    FinDist.uniform_pmf]

/-- Strict savings at the high effort, by the strict-savings characterization: the
reached high output has a positive wage reduction. -/
example :
    (output true).expect (fun _ ↦ (4 : ℝ)) <
      (jointSignal output signal true).expect wage := by
  rw [jointSignal_strict_savings_iff output signal true (w := wage)
    (t := fun _ ↦ 4) rows_le]
  refine ⟨true, ?_, ?_⟩
  · rw [output, FinDist.pure_pmf_self]
    norm_num
  · norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool,
      FinDist.uniform_pmf]

/-- No strict savings at the low effort, by the same characterization: the only reached
output is the low one, whose wage reduction is zero. -/
example :
    ¬ (output false).expect (fun _ ↦ (4 : ℝ)) <
      (jointSignal output signal false).expect wage := by
  rw [jointSignal_strict_savings_iff output signal false (w := wage)
    (t := fun _ ↦ 4) rows_le]
  rintro ⟨x, hx, h⟩
  cases x
  · norm_num [signal, wage, FinDist.expect_eq_sum, Fintype.sum_bool,
      FinDist.uniform_pmf] at h
  · rw [output, FinDist.pure_pmf_of_ne (by decide : (false : Bool) ≠ true)] at hx
    norm_num at hx

end RedundantSignalTest
