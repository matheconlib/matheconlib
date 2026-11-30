/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.Choice.Value
public import Mathlib.Algebra.Module.LinearMap.Basic

/-! # The competitive firm's supply correspondence

A firm chooses feasible net outputs to maximize their value at a linear price.
Ties give a correspondence and profit need not attain a maximum on every technology.
-/

@[expose] public noncomputable section

namespace MathEconLib.Firm

open MathEconLib.Choice

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Supply contains all feasible net outputs that maximize profit at the given price. -/
def profitMaximizers (q : Y →ₗ[ℝ] ℝ) (production : Set Y) : Set Y :=
  ChoiceFunction.ofValue q production

variable {q q₁ q₂ : Y →ₗ[ℝ] ℝ} {production : Set Y} {y y₁ y₂ : Y} {v : ℝ}

/-- A supplied net output is feasible and dominates every feasible alternative in value. -/
theorem mem_profitMaximizers_iff :
    y ∈ profitMaximizers q production ↔ y ∈ production ∧ IsMaxOn q production y :=
  ChoiceFunction.mem_ofValue _

/-- For a feasible action, optimality can be tested on its induced net output. -/
theorem mem_profitMaximizers_image_iff {A : Type*} {S : Set A} (f : A → Y)
    {a : A} (ha : a ∈ S) :
    f a ∈ profitMaximizers q (f '' S) ↔ IsMaxOn (fun x ↦ q (f x)) S a := by
  rw [mem_profitMaximizers_iff]
  constructor
  · exact fun h x hx ↦ h.2 ⟨x, hx, rfl⟩
  · intro h
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h hx

/-- The technology attains a specified profit at one price. -/
def AttainsProfit (q : Y →ₗ[ℝ] ℝ) (production : Set Y) (v : ℝ) : Prop :=
  ∃ y ∈ profitMaximizers q production, q y = v

/-- Attained profit bounds the value of every feasible net output. -/
theorem AttainsProfit.le (h : AttainsProfit q production v) (hy : y ∈ production) :
    q y ≤ v := by
  obtain ⟨z, hz, rfl⟩ := h
  exact (mem_profitMaximizers_iff.1 hz).2 hy

/-- Supply at a price is the feasible level set of attained profit. -/
theorem AttainsProfit.mem_profitMaximizers_iff (h : AttainsProfit q production v) :
    y ∈ profitMaximizers q production ↔ y ∈ production ∧ q y = v := by
  rw [Firm.mem_profitMaximizers_iff]
  constructor
  · rintro ⟨hy, hm⟩
    have huv := h.le hy
    obtain ⟨z, hz, he⟩ := h
    exact ⟨hy, le_antisymm huv (he ▸ hm (Firm.mem_profitMaximizers_iff.1 hz).1)⟩
  · rintro ⟨hy, he⟩
    exact ⟨hy, fun z hz ↦ he ▸ h.le hz⟩

/-- The old and new supplied bundles bound the change in attained profit at two prices. -/
theorem priceChange_bounds (h₁ : y₁ ∈ profitMaximizers q₁ production)
    (h₂ : y₂ ∈ profitMaximizers q₂ production) :
    (q₂ - q₁) y₁ ≤ q₂ y₂ - q₁ y₁ ∧ q₂ y₂ - q₁ y₁ ≤ (q₂ - q₁) y₂ := by
  obtain ⟨hy₁, hm₁⟩ := mem_profitMaximizers_iff.1 h₁
  obtain ⟨hy₂, hm₂⟩ := mem_profitMaximizers_iff.1 h₂
  exact ⟨sub_le_sub_right (hm₂ hy₁) _, sub_le_sub_left (hm₁ hy₂) _⟩

/-- The law of supply for two profit-maximizing choices from a common technology.
Prices and quantities may be tied, and the technology may be nonconvex. -/
theorem lawOfSupply (h₁ : y₁ ∈ profitMaximizers q₁ production)
    (h₂ : y₂ ∈ profitMaximizers q₂ production) : 0 ≤ (q₂ - q₁) (y₂ - y₁) := by
  obtain ⟨hlo, hhi⟩ := priceChange_bounds h₁ h₂
  rw [map_sub]
  exact sub_nonneg.2 (hlo.trans hhi)

end MathEconLib.Firm
