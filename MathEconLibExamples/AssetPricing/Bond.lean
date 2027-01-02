/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.PositiveExtension
public import MathEconLib.ForMathlib.Analysis.Convex.PositiveValuation
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The price of a single-state payment

A bond costs `B` today and pays one unit in either of two states. What price could a new
security command if it pays one unit in just the second state? With unrestricted positions
and `B > 0`, precisely the prices in `(0, B)` admit strictly positive state prices.
One bond is the cheapest upper hedge. The upper bound `B` is attained by a hedge but
never by a strictly positive valuation. Allowing a zero state price changes this conclusion.

This example applies the linear factorization and extension theorems without a probability
law or a choice of representative investor.
-/

@[expose] public section

namespace MathEconLib.Examples.Bond

/-- Buying `a` units of the bond costs `a * B`. -/
noncomputable def cost (B : ℝ) : ℝ →ₗ[ℝ] ℝ := LinearMap.toSpanSingleton ℝ ℝ B

/-- Each bond pays one in both states. -/
noncomputable def delivery : ℝ →ₗ[ℝ] (Bool → ℝ) :=
  LinearMap.toSpanSingleton ℝ (Bool → ℝ) 1

/-- The proposed claim pays one in the second state alone. -/
noncomputable def claim (s : Bool) : ℝ := if s then 1 else 0

theorem cost_apply (B a : ℝ) : cost B a = a * B := rfl

theorem delivery_apply (a : ℝ) (s : Bool) : delivery a s = a := mul_one a

/-- Strict positivity of the bond price is both necessary and sufficient for positive
state prices. A nonpositive price makes one unit of the bond an arbitrage. -/
theorem exists_pos_valuation_iff (B : ℝ) :
    (∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ ∀ a, cost B a = q ⬝ᵥ delivery a) ↔ 0 < B := by
  rw [LinearMap.exists_pos_dotProduct_comp_iff]
  constructor
  · intro h
    by_contra! hB
    have hc : cost B 1 ≤ 0 := by simpa [cost_apply] using hB
    have hd : 0 ≤ delivery 1 := fun s ↦ by simp [delivery_apply]
    have hzero := congrFun (h 1 hc hd).2 true
    simp [delivery_apply] at hzero
  · intro hB a hc hd
    have ha : 0 ≤ a := by simpa [delivery_apply] using hd true
    have ha' : a ≤ 0 := le_of_not_gt fun h ↦ hc.not_gt (mul_pos h hB)
    rw [le_antisymm ha' ha, map_zero, map_zero]
    exact ⟨rfl, rfl⟩

/-- No bond position can deliver the additional claim. -/
theorem claim_notMem_range : claim ∉ LinearMap.range delivery := by
  rintro ⟨a, ha⟩
  have h₀ : a = 0 := by simpa [delivery_apply, claim] using congrFun ha false
  have h₁ : a = 1 := by simpa [delivery_apply, claim] using congrFun ha true
  exact zero_ne_one (h₀.symm.trans h₁)

private theorem delivery_le_claim (a : ℝ) : delivery a ≤ claim ↔ a ≤ 0 := by
  constructor
  · intro h
    simpa [delivery_apply, claim] using h false
  · intro ha s
    rw [delivery_apply]
    exact ha.trans (by cases s <;> simp [claim])

private theorem claim_le_delivery (a : ℝ) : claim ≤ delivery a ↔ 1 ≤ a := by
  constructor
  · intro h
    simpa [delivery_apply, claim] using h true
  · intro ha s
    rw [delivery_apply]
    exact le_trans (by cases s <;> simp [claim]) ha

/-- All and only the prices strictly between zero and the bond price are consistent
with strictly positive state prices. -/
theorem exists_pos_valuation_claim_iff {B : ℝ} (hB : 0 < B) (r : ℝ) :
    (∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∀ a, cost B a = q ⬝ᵥ delivery a) ∧
      q ⬝ᵥ claim = r) ↔ 0 < r ∧ r < B := by
  rw [LinearMap.exists_pos_dotProduct_eq_iff_of_notMem_range _ _
    ((exists_pos_valuation_iff B).mpr hB) claim_notMem_range]
  simp only [delivery_le_claim, claim_le_delivery, cost_apply]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨by simpa using hl 0 le_rfl, by simpa using hu 1 le_rfl⟩
  · rintro ⟨hr, hrB⟩
    exact ⟨fun a ha ↦ lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg ha hB.le) hr,
      fun a ha ↦ hrB.trans_le (le_mul_of_one_le_left hB.le ha)⟩

/-- Buying one bond attains the least cost of dominating the claim. -/
theorem isLeast_cover_cost {B : ℝ} (hB : 0 < B) :
    IsLeast {r | ∃ a, claim ≤ delivery a ∧ cost B a = r} B := by
  refine ⟨⟨1, (claim_le_delivery 1).mpr le_rfl, by simp [cost_apply]⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact le_mul_of_one_le_left hB.le ((claim_le_delivery a).mp ha)

/-- The least upper bound of strictly positive valuations is the cost of that hedge. -/
theorem isLUB_claim_prices {B : ℝ} (hB : 0 < B) :
    IsLUB {r | ∃ q : Bool → ℝ, (∀ i, 0 < q i) ∧ (∀ a, cost B a = q ⬝ᵥ delivery a) ∧
      q ⬝ᵥ claim = r} B :=
  (LinearMap.isLUB_pos_dotProduct_iff_isGLB _ _ ((exists_pos_valuation_iff B).mpr hB)
    claim B).mpr (isLeast_cover_cost hB).isGLB

/-- Putting all weight on the second state prices the claim at the excluded upper endpoint.
The first state has zero weight. -/
theorem nonneg_valuation_at_upper {B : ℝ} (hB : 0 ≤ B) :
    ∃ q : Bool → ℝ, 0 ≤ q ∧ q false = 0 ∧ (∀ a, cost B a = q ⬝ᵥ delivery a) ∧
      q ⬝ᵥ claim = B := by
  refine ⟨fun s ↦ if s then B else 0, ?_, rfl, ?_, ?_⟩
  · intro s
    cases s <;> simp [hB]
  · intro a
    simp [cost_apply, dotProduct, delivery_apply, mul_comm]
  · simp [dotProduct, claim]

/-- Two distinct strictly positive valuations exist when the bond is the only security. -/
theorem not_existsUnique_pos_valuation {B : ℝ} (hB : 0 < B) :
    ¬∃! q : Bool → ℝ, (∀ i, 0 < q i) ∧ ∀ a, cost B a = q ⬝ᵥ delivery a := by
  have h := ((cost B).exists_pos_dotProduct_comp_iff delivery).mp
    ((exists_pos_valuation_iff B).mpr hB)
  rw [(cost B).existsUnique_pos_dotProduct_comp_iff delivery h]
  exact fun hs ↦ claim_notMem_range (hs claim)

end MathEconLib.Examples.Bond
