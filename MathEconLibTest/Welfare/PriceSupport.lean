/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib

/-! Full-signature pin of the welfare comparison theorem through the library umbrella. Candidate
feasibility is not part of the statement; callers supply it separately. -/

-- The named check is private to the test module.
set_option linter.privateModule false

namespace MathEconLibTest.Welfare.PriceSupport

theorem schedule_support {A Z : Type*} {F : Set A} {S : Set Z}
    {aggregate : A → Z} {benefit : A → ℝ} {damage schedule : Z → ℝ} {a : A}
    (hS : Set.MapsTo aggregate F S)
    (hB : IsMaxOn (fun x ↦ benefit x - schedule (aggregate x)) F a)
    (hD : IsMinOn (fun z ↦ damage z - schedule z) S (aggregate a)) :
    IsMaxOn (fun x ↦ benefit x - damage (aggregate x)) F a :=
  MathEconLib.Welfare.isMaxOn_welfare_of_schedule_support hS hB hD

end MathEconLibTest.Welfare.PriceSupport
