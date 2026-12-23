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

/-- With pay 4 both efforts tie. Revenue 10 at one effort does not guarantee profit 6
when the other effort earns only 7. The exact guaranteed profit is 3. -/
example (p : ℝ) :
    GuaranteesProfit output id (fun _ ↦ 0) 4 (fun x ↦ if x then 10 else 7)
      (fun _ ↦ 4) p ↔ p ≤ 3 := by
  have hic (a : Bool) : EffortIC output id (fun _ ↦ 0) (fun _ ↦ 4) a := by
    rw [effortIC_iff]
    intro b
    simp [agentUtility, output, FinDist.expect_pure]
  constructor
  · intro h
    have hp := h.2 false (hic false)
    norm_num [principalPayoff, output, FinDist.expect_pure] at hp
    exact hp
  · intro hp
    refine ⟨⟨false, hic false, ?_⟩, fun a _ ↦ hp.trans ?_⟩
    · norm_num [Participates, agentUtility, output, FinDist.expect_pure]
    · cases a <;> norm_num [principalPayoff, output, FinDist.expect_pure]

end RedundantSignalTest
