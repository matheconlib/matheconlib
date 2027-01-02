/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib

/-! Pins of the wages-or-dividends statements through the umbrella import. -/

public section

namespace MathEconLibTest.Taxation.WagesDividends

open Set Filter Topology MathEconLib.Choice MathEconLib.Taxation

theorem remainingProfit_pin (p c w : ℝ) : remainingProfit p c w = p - (1 + c) * w :=
  rfl

theorem fundedWages_pin (p c : ℝ) :
    fundedWages p c = {w | 0 ≤ w ∧ 0 ≤ remainingProfit p c w} :=
  rfl

theorem ownerNetIncome_pin (T C : ℝ → ℝ) (p c δ w : ℝ) :
    ownerNetIncome T C p c δ w = netIncome T w + (1 - δ) * netIncome C (remainingProfit p c w) :=
  rfl

theorem ownerChoice_pin (T C : ℝ → ℝ) (p c δ : ℝ) :
    ownerChoice T C p c δ =
      ChoiceFunction.ofValue (ownerNetIncome T C p c δ) (fundedWages p c) :=
  rfl

theorem mem_ownerChoice_iff_pin {T C : ℝ → ℝ} {p c δ w : ℝ} :
    w ∈ ownerChoice T C p c δ ↔
      w ∈ fundedWages p c ∧ IsMaxOn (ownerNetIncome T C p c δ) (fundedWages p c) w :=
  mem_ownerChoice_iff

theorem fundedWages_subset_Ici_pin {p c : ℝ} : fundedWages p c ⊆ Ici 0 :=
  fundedWages_subset_Ici

theorem mapsTo_remainingProfit_pin {p c : ℝ} :
    MapsTo (remainingProfit p c) (fundedWages p c) (Ici 0) :=
  mapsTo_remainingProfit

theorem antitone_remainingProfit_pin {p c : ℝ} (hA : 0 ≤ 1 + c) :
    Antitone (remainingProfit p c) :=
  antitone_remainingProfit hA

theorem fundedWages_eq_Icc_pin {p c : ℝ} (hA : 0 < 1 + c) :
    fundedWages p c = Icc 0 (p / (1 + c)) :=
  fundedWages_eq_Icc hA

theorem concaveOn_ownerNetIncome_pin {T C : ℝ → ℝ} {p c δ : ℝ} (hT : ConvexOn ℝ (Ici 0) T)
    (hC : ConvexOn ℝ (Ici 0) C) (hδ : δ ≤ 1) :
    ConcaveOn ℝ (fundedWages p c) (ownerNetIncome T C p c δ) :=
  concaveOn_ownerNetIncome hT hC hδ

theorem mem_ownerChoice_of_isLocalMaxOn_pin {T C : ℝ → ℝ} {p c δ w : ℝ}
    (hT : ConvexOn ℝ (Ici 0) T) (hC : ConvexOn ℝ (Ici 0) C) (hδ : δ ≤ 1)
    (hw : w ∈ fundedWages p c)
    (h : IsLocalMaxOn (ownerNetIncome T C p c δ) (fundedWages p c) w) :
    w ∈ ownerChoice T C p c δ :=
  mem_ownerChoice_of_isLocalMaxOn hT hC hδ hw h

theorem ownerChoice_nonempty_pin {T C : ℝ → ℝ} {p c δ : ℝ} (hT : ContinuousOn T (Ici 0))
    (hC : ContinuousOn C (Ici 0)) (hp : 0 ≤ p) (hA : 0 < 1 + c) :
    (ownerChoice T C p c δ).Nonempty :=
  ownerChoice_nonempty hT hC hp hA

theorem hasDerivWithinAt_ownerNetIncome_Iic_pin {T C : ℝ → ℝ} {p c δ w : ℝ} (hA : 0 ≤ 1 + c)
    {tL cR : ℝ} (hT : HasDerivWithinAt T tL (Iic w) w)
    (hC : HasDerivWithinAt C cR (Ici (remainingProfit p c w)) (remainingProfit p c w)) :
    HasDerivWithinAt (ownerNetIncome T C p c δ) ((1 - tL) - (1 + c) * (1 - δ) * (1 - cR))
      (Iic w) w :=
  hasDerivWithinAt_ownerNetIncome_Iic hA hT hC

theorem hasDerivWithinAt_ownerNetIncome_Ici_pin {T C : ℝ → ℝ} {p c δ w : ℝ} (hA : 0 ≤ 1 + c)
    {tR cL : ℝ} (hT : HasDerivWithinAt T tR (Ici w) w)
    (hC : HasDerivWithinAt C cL (Iic (remainingProfit p c w)) (remainingProfit p c w)) :
    HasDerivWithinAt (ownerNetIncome T C p c δ) ((1 - tR) - (1 + c) * (1 - δ) * (1 - cL))
      (Ici w) w :=
  hasDerivWithinAt_ownerNetIncome_Ici hA hT hC

theorem marginal_left_of_mem_ownerChoice_pin {T C : ℝ → ℝ} {p c δ w : ℝ} (hA : 0 ≤ 1 + c)
    (h : w ∈ ownerChoice T C p c δ) (hw : 0 < w) {tL cR : ℝ}
    (hT : HasDerivWithinAt T tL (Iic w) w)
    (hC : HasDerivWithinAt C cR (Ici (remainingProfit p c w)) (remainingProfit p c w)) :
    (1 + c) * (1 - δ) * (1 - cR) ≤ 1 - tL :=
  marginal_left_of_mem_ownerChoice hA h hw hT hC

theorem marginal_right_of_mem_ownerChoice_pin {T C : ℝ → ℝ} {p c δ w : ℝ} (hA : 0 ≤ 1 + c)
    (h : w ∈ ownerChoice T C p c δ) (hy : 0 < remainingProfit p c w) {tR cL : ℝ}
    (hT : HasDerivWithinAt T tR (Ici w) w)
    (hC : HasDerivWithinAt C cL (Iic (remainingProfit p c w)) (remainingProfit p c w)) :
    1 - tR ≤ (1 + c) * (1 - δ) * (1 - cL) :=
  marginal_right_of_mem_ownerChoice hA h hy hT hC

theorem marginal_eq_of_mem_ownerChoice_pin {T C : ℝ → ℝ} {p c δ w : ℝ} (hA : 0 ≤ 1 + c)
    (h : w ∈ ownerChoice T C p c δ) (hw : 0 < w) (hy : 0 < remainingProfit p c w)
    {t' κ' : ℝ} (hT : HasDerivAt T t' w) (hC : HasDerivAt C κ' (remainingProfit p c w)) :
    1 - t' = (1 + c) * (1 - δ) * (1 - κ') :=
  marginal_eq_of_mem_ownerChoice hA h hw hy hT hC

theorem ownerNetIncome_flat_pin (t κ p c δ w : ℝ) :
    ownerNetIncome (fun x ↦ t * x) (fun y ↦ κ * y) p c δ w =
      (1 - δ) * (1 - κ) * p + ((1 - t) - (1 + c) * (1 - δ) * (1 - κ)) * w :=
  ownerNetIncome_flat t κ p c δ w

theorem ownerChoice_flat_of_lt_pin {p c δ t κ : ℝ} (hp : 0 ≤ p) (hA : 0 < 1 + c)
    (h : (1 + c) * (1 - δ) * (1 - κ) < 1 - t) :
    ownerChoice (fun x ↦ t * x) (fun y ↦ κ * y) p c δ = {p / (1 + c)} :=
  ownerChoice_flat_of_lt hp hA h

theorem ownerChoice_flat_of_gt_pin {p c δ t κ : ℝ} (hp : 0 ≤ p) (hA : 0 < 1 + c)
    (h : 1 - t < (1 + c) * (1 - δ) * (1 - κ)) :
    ownerChoice (fun x ↦ t * x) (fun y ↦ κ * y) p c δ = {0} :=
  ownerChoice_flat_of_gt hp hA h

theorem ownerChoice_flat_of_eq_pin {p c δ t κ : ℝ} (h : (1 + c) * (1 - δ) * (1 - κ) = 1 - t) :
    ownerChoice (fun x ↦ t * x) (fun y ↦ κ * y) p c δ = fundedWages p c :=
  ownerChoice_flat_of_eq h

#print axioms marginal_eq_of_mem_ownerChoice
#print axioms ownerChoice_nonempty

end MathEconLibTest.Taxation.WagesDividends

end
