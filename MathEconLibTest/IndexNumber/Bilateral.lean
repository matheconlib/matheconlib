/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Quistorff
-/
import MathEconLib.IndexNumber.RevealedPreference

/-!
# Bilateral index-number API tests

Pin the reversal-test API, the revealed-preference adapter, and the zero-expenditure boundary.
-/

set_option autoImplicit false

open MathEconLib.IndexNumber

namespace MathEconLibTest.IndexNumber

example {ι : Type*} [Fintype ι] :
    PriceTimeReversal (priceFisher : BilateralIndex ι) :=
  priceFisher_satisfies_time_reversal

example {ι : Type*} [Fintype ι] :
    QuantityTimeReversal (quantityFisher : BilateralIndex ι) :=
  quantityFisher_satisfies_time_reversal

example {ι : Type*} [Fintype ι] :
    FactorReversal (priceFisher : BilateralIndex ι) quantityFisher :=
  fisher_satisfies_factor_reversal

example {L : ℕ} (D : MathEconLib.RevealedPreference.Dataset L Unit) :
    MathEconLib.RevealedPreference.Dataset.priceLaspeyres D () () =
      priceLaspeyres (D.price ()) (D.price ()) (D.choice ()) (D.choice ()) := rfl

example :
    priceLaspeyres (fun _ : Unit => 1) (fun _ : Unit => 1)
        (fun _ : Unit => 0) (fun _ : Unit => 1) *
        pricePaasche (fun _ : Unit => 1) (fun _ : Unit => 1)
          (fun _ : Unit => 1) (fun _ : Unit => 0) ≠ 1 := by
  norm_num [priceLaspeyres, pricePaasche, expenditure, dotProduct]

end MathEconLibTest.IndexNumber
