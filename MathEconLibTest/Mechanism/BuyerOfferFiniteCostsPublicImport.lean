/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

public import MathEconLib

/-!
# Public-import checks for gains with finitely many costs

The bound works with negative costs and extra prices in the menu. With a single cost and a
menu consisting of that cost, offering it attains the full first best at a higher value.
-/

open MeasureTheory ProbabilityTheory Set
open MathEconLib MathEconLib.BilateralTrade MathEconLib.BilateralTrade.BuyerOffer

variable {costLaw : ValueDistribution}

example (S : Finset ℝ)
    (hs : ∀ᵐ c ∂(costLaw : Measure ℝ), c ∈ S) (g : ℝ → ℝ) :
    ∫ c, g c ∂(costLaw : Measure ℝ) =
      ∑ c ∈ S, (costLaw : Measure ℝ).real {c} * g c :=
  integral_eq_sum_of_ae_mem_finset S hs g

example (S : Finset ℝ)
    (hs : ∀ᵐ c ∂(costLaw : Measure ℝ), c ∈ S) {menu : Set ℝ}
    (hm : ∀ c ∈ S, c ∈ menu) {v : ℝ} {o : Offer}
    (h : IsBestResponse costLaw menu v o) :
    BuyerOffer.firstBestGains costLaw v ≤ (S.card : ℝ) * gains costLaw v o :=
  firstBestGains_le_card_mul_gains S hs hm h

/-- A reserve of `-1` admits all three costs, with no restriction on their probabilities. -/
example (hs : ∀ᵐ c ∂(costLaw : Measure ℝ), c = -1 ∨ c = 0 ∨ c = 1)
    {v : ℝ} {o : Offer} (h : IsBestResponse costLaw (Ici (-1)) v o) :
    BuyerOffer.firstBestGains costLaw v ≤ 3 * gains costLaw v o := by
  have hS : ∀ᵐ c ∂(costLaw : Measure ℝ), c ∈ ({-1, 0, 1} : Finset ℝ) := by
    simpa using hs
  have hm : ∀ c ∈ ({-1, 0, 1} : Finset ℝ), c ∈ Ici (-1 : ℝ) := by norm_num
  have hcard : ({-1, 0, 1} : Finset ℝ).card = 3 := by
    norm_num [Finset.card_insert_of_notMem]
  simpa [hcard] using firstBestGains_le_card_mul_gains _ hS hm h

/-- A seller with cost zero accepts the only available price. The buyer of value one can
recover the entire unit of surplus. -/
example :
    let D : ValueDistribution := ⟨Measure.dirac 0, inferInstance⟩
    1 ≤ gains D 1 (some 0) := by
  intro D
  have hs : ∀ᵐ c ∂(D : Measure ℝ), c ∈ ({0} : Finset ℝ) := by
    simp [D, ae_dirac_eq]
  have hm : ∀ c ∈ ({0} : Finset ℝ), c ∈ ({0} : Set ℝ) := by simp
  have h : IsBestResponse D {0} 1 (some 0) := by
    refine isBestResponse_iff.mpr ⟨by simp, ?_⟩
    rintro (_ | p) hp
    · rw [profit_none, profit_some, sub_zero, one_mul]
      exact cdf_nonneg _ _
    · have hp' : p = 0 := mem_singleton_iff.mp (Offer.some_mem_allowed.mp hp)
      subst p
      exact le_rfl
  simpa [D, BuyerOffer.firstBestGains] using firstBestGains_le_card_mul_gains _ hs hm h
