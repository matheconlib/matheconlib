/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DemandInversion.PriceMass
public import MathEconLibExamples.Econometrics.DemandInversion.PriceBound
public import MathEconLibExamples.Econometrics.DemandInversion.PriceNecessity
import MathEconLibExamples.Econometrics.DemandInversion.PriceInterior
import MathEconLibExamples.Econometrics.DemandInversion.PriceSplit

/-!
# Exact partial identification with a common price coefficient

For a cut of size Δ in the focal product's price and price disutility α,
the multiplier is `r = exp (α * Δ)`. The observable test eliminates the
entire distribution of baseline utilities. The population must be stable
and all other relative utility determinants must be fixed. The theorem
is about population shares with a fixed logit scale.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion

universe u
variable {K : Type u} [Fintype K] [Nonempty K]

/-- At strict slack two types per rival suffice. At equality a single
type suffices because all rivals have the same proportional loss. -/
theorem hasPriceCutFit_of_test {s t : K → ℝ} {r : ℝ}
    (hs : ∀ k, 0 < s k) (hr : 1 < r) (ht : PriceCutTest s t r) :
    HasPriceCutFit s t r := by
  let m := priceCutMean s t r
  let B := r - (r - 1) * ∑ k, s k
  obtain ⟨hu, hlt | ⟨he, hc⟩⟩ := ht
  · obtain ⟨z, x, hz, hx, h0, h1, hg⟩ := price_interior s m B hs hu hlt
    obtain ⟨Z, X, hZ, hX, hX0, hX1, hG⟩ := price_split s m B z x hz hx h0 h1 hg
    exact hasPriceCutFit_of_mass hr hs Z X hZ hX hX0 hX1 hG
  · obtain ⟨k⟩ := ‹Nonempty K›
    refine hasPriceCutFit_of_mass hr hs (fun _ : PUnit.{u+1} ↦ m k)
      (fun _ i ↦ s i) (fun _ ↦ hu k) (fun _ i ↦ hs i) ?_ ?_ ?_
    · intro i
      simp
    · intro i
      simp [m, hc k i]
    · simp only [Fintype.sum_unique]
      refine Eq.trans (Finset.sum_congr rfl ?_) he
      intro i _
      exact congrArg (fun y ↦ s i / y) (hc k i)

/-- Necessary and sufficient observable conditions for one stable random
intercept distribution and a given common focal utility shift. -/
theorem hasPriceCutFit_iff {s t : K → ℝ} {r : ℝ}
    (hs : ∀ k, 0 < s k) (hr : 1 < r) :
    HasPriceCutFit s t r ↔ PriceCutTest s t r := by
  refine ⟨?_, hasPriceCutFit_of_test hs hr⟩
  rintro ⟨T, mT, μ, hμ, v, hv, rfl, rfl⟩
  exact priceCutTest_of_blpShare μ v hv hr

/-- A mixed-logit population rationalizes the price cut if and only if every rival
passes its two strict comparisons and the total rival loss fits within the old
focal share. At equality the post/pre ratios must coincide across all rivals. -/
theorem hasPriceCutFit_iff_rivalLoss {s t : K → ℝ} {r : ℝ}
    (hs : ∀ k, 0 < s k) (hr : 1 < r) :
    HasPriceCutFit s t r ↔
      (∀ k, s k < r * t k ∧ t k < s k) ∧
        (rivalLoss s t r < 1 - (∑ k, s k) ∨
          (rivalLoss s t r = 1 - (∑ k, s k) ∧ ∀ i j, t i / s i = t j / s j)) :=
  (hasPriceCutFit_iff hs hr).trans (priceCutTest_iff_rivalLoss hs hr)

/-- The set of positive common price disutilities can be tested directly
at any positive price cut. -/
theorem priceDisutility_mem_iff {s t : K → ℝ} {α Δ : ℝ}
    (hs : ∀ k, 0 < s k) (hα : 0 < α) (hΔ : 0 < Δ) :
    HasPriceCutFit s t (Real.exp (α * Δ)) ↔ PriceCutTest s t (Real.exp (α * Δ)) :=
  hasPriceCutFit_iff hs (Real.one_lt_exp_iff.mpr (mul_pos hα hΔ))

end MathEconLib.Examples.Econometrics.DemandInversion
