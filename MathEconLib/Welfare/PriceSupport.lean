/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.Real.Basic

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
and its aggregate minimizes damage net of the same transfer over a set of possible aggregates.
This comparison does not assert `a ∈ F`. A constrained application proves feasibility separately. -/
theorem isMaxOn_welfare_of_schedule_support {A Z : Type*} {F : Set A} {S : Set Z}
    {aggregate : A → Z} {benefit : A → ℝ} {damage schedule : Z → ℝ} {a : A}
    (hS : Set.MapsTo aggregate F S)
    (hB : IsMaxOn (fun x ↦ benefit x - schedule (aggregate x)) F a)
    (hD : IsMinOn (fun z ↦ damage z - schedule z) S (aggregate a)) :
    IsMaxOn (fun x ↦ benefit x - damage (aggregate x)) F a := by
  simpa only [Function.comp_def, sub_sub_sub_cancel_right] using
    hB.sub (hD.comp_of_mapsTo hS rfl)

end MathEconLib.Welfare
