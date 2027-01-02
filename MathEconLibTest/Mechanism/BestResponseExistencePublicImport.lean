/-
Copyright (c) 2026 Saurav Bellam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Saurav Bellam
-/
module

public import MathEconLib

/-!
# Public-import pins for the existence of a best response

These checks import only `MathEconLib`. They pin the existence statements for closed price menus,
apply them to a reserve, a fixed price, the empty menu and the plain buyer's offer, and show that
closedness cannot be dropped: against a seller whose cost is certainly `0`, the buyer with value
`1` has no best response in the open menu `Set.Ioi 0`.
-/

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution} {menu : Set ℝ} {b m c₁ c₂ r p v : ℝ}

/-! ### Statements -/

example : UpperSemicontinuousOn (fun p ↦ profit costLaw v (some p)) (Iic v) :=
  upperSemicontinuousOn_profit_some costLaw v

example (hmenu : IsClosed menu)
    (hb : ∀ p ∈ menu, p < b → cdf (costLaw : Measure ℝ) p = 0) :
    ∃ o, IsBestResponse costLaw menu v o :=
  exists_isBestResponse_of_isClosed hmenu hb v

example (hmenu : IsClosed menu) (hbdd : BddBelow menu) :
    ∃ o, IsBestResponse costLaw menu v o :=
  exists_isBestResponse_of_isClosed_of_bddBelow costLaw hmenu hbdd v

example (hmenu : IsClosed menu) (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) :
    ∃ o, IsBestResponse costLaw menu v o :=
  exists_isBestResponse_of_isClosed_of_ae_le hmenu hlower v

example (hmenu : IsClosed menu)
    (hb : ∀ p ∈ menu, p < b → cdf (costLaw : Measure ℝ) p = 0) :
    ∃ σ : ℝ → Offer, ∀ v, IsBestResponse costLaw menu v (σ v) :=
  exists_forall_isBestResponse_of_isClosed hmenu hb

/-! ### Familiar menus -/

/-- Buyer-offering with a reserve, against any cost law. -/
example : ∃ o, IsBestResponse costLaw (Ici r) v o :=
  exists_isBestResponse_of_isClosed_of_bddBelow costLaw isClosed_Ici bddBelow_Ici v

/-- A fixed price, against any cost law. -/
example : ∃ o, IsBestResponse costLaw {p} v o :=
  exists_isBestResponse_of_isClosed_of_bddBelow costLaw isClosed_singleton bddBelow_singleton v

/-- The empty menu: the best response found is staying out. -/
example : ∃ o, IsBestResponse costLaw ∅ v o :=
  exists_isBestResponse_of_isClosed_of_bddBelow costLaw isClosed_empty bddBelow_empty v

/-- The plain buyer's offer, when costs are bounded below. -/
example (hlower : ∀ᵐ c ∂(costLaw : Measure ℝ), m ≤ c) :
    ∃ o, IsBestResponse costLaw univ v o :=
  exists_isBestResponse_of_isClosed_of_ae_le isClosed_univ hlower v

/-- Against any seller, offer rules exist that meet the best-response hypotheses of the two-thirds
bound at every value, under both reserves. -/
example :
    ∃ σL σH : ℝ → Offer,
      (∀ v, IsBestResponse costLaw (Ici c₁) v (σL v)) ∧
        ∀ v, IsBestResponse costLaw (Ici c₂) v (σH v) := by
  obtain ⟨σL, hL⟩ := exists_forall_isBestResponse_of_isClosed (costLaw := costLaw)
    (isClosed_Ici (a := c₁)) (b := c₁) fun p hp hpb ↦ absurd (mem_Ici.1 hp) (not_le.2 hpb)
  obtain ⟨σH, hH⟩ := exists_forall_isBestResponse_of_isClosed (costLaw := costLaw)
    (isClosed_Ici (a := c₂)) (b := c₂) fun p hp hpb ↦ absurd (mem_Ici.1 hp) (not_le.2 hpb)
  exact ⟨σL, σH, hL, hH⟩

/-! ### Closedness cannot be dropped -/

@[expose] public noncomputable section

namespace MathEconLibTest.Mechanism.BestResponseExistence

/-- The seller's cost is certainly `0`. -/
def certainZero : ValueDistribution := ⟨Measure.dirac 0, inferInstance⟩

/-- Every nonnegative price is accepted for sure. -/
theorem profit_certainZero {p : ℝ} (hp : 0 ≤ p) (v : ℝ) :
    profit certainZero v (some p) = v - p := by
  have h : cdf (Measure.dirac (0 : ℝ)) p = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp [hp]
  change (v - p) * cdf (Measure.dirac (0 : ℝ)) p = v - p
  rw [h, mul_one]

/-- With the open menu of positive prices, the buyer with value `1` has no best response: half of
any positive price is allowed and earns more, and staying out earns less than the price `1 / 2`. -/
example : ¬ ∃ o, IsBestResponse certainZero (Ioi 0) 1 o := by
  rintro ⟨o, ho⟩
  cases o with
  | none =>
    have h := ho.profit_le (Offer.some_mem_allowed.2 (mem_Ioi.2 (by norm_num : (0 : ℝ) < 1 / 2)))
    rw [profit_certainZero (by norm_num), profit_none] at h
    norm_num at h
  | some p =>
    have hp : 0 < p := Offer.some_mem_allowed.1 ho.mem_allowed
    have h := ho.profit_le (Offer.some_mem_allowed.2 (mem_Ioi.2 (half_pos hp)))
    rw [profit_certainZero (half_pos hp).le, profit_certainZero hp.le] at h
    linarith

/-- The closure of that menu restores existence: the buyer names the price `0`. -/
example : IsBestResponse certainZero (Ici 0) 1 (some 0) := by
  refine isBestResponse_iff.2 ⟨Offer.some_mem_allowed.2 self_mem_Ici, fun o ho ↦ ?_⟩
  rw [profit_certainZero le_rfl]
  cases o with
  | none => norm_num
  | some p =>
    have hp : 0 ≤ p := Offer.some_mem_allowed.1 ho
    rw [profit_certainZero hp]
    linarith

end MathEconLibTest.Mechanism.BestResponseExistence
