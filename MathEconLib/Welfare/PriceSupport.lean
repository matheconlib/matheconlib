/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Welfare support by an aggregate transfer schedule

Alternatives can have identical aggregates and can satisfy joint feasibility constraints.
A schedule assigns a monetary transfer to each aggregate. Its use here is a test of aggregate
optimality. An application with several decision makers must separately establish their joint
optimality for benefits net of this transfer.
-/

public section

namespace MathEconLib.Welfare

/-- A common schedule supports welfare if the candidate maximizes benefits net of the transfer
and its aggregate minimizes damage net of the same transfer over a set of possible aggregates. -/
theorem isMaxOn_welfare_of_schedule_support {A Z : Type*} {F : Set A} {S : Set Z}
    {aggregate : A → Z} {benefit : A → ℝ} {damage schedule : Z → ℝ} {a : A}
    (hS : Set.MapsTo aggregate F S)
    (hB : IsMaxOn (fun x ↦ benefit x - schedule (aggregate x)) F a)
    (hD : IsMinOn (fun z ↦ damage z - schedule z) S (aggregate a)) :
    IsMaxOn (fun x ↦ benefit x - damage (aggregate x)) F a := by
  intro x hx
  have hb : benefit x - schedule (aggregate x) ≤ benefit a - schedule (aggregate a) := hB hx
  have hd : damage (aggregate a) - schedule (aggregate a) ≤ damage (aggregate x) -
      schedule (aggregate x) := hD (hS hx)
  change benefit x - damage (aggregate x) ≤ benefit a - damage (aggregate a)
  linarith

end MathEconLib.Welfare
