/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Firm
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # The effective price domain of a technology

Daniel McFadden (1978), *Cost, Revenue, and Profit Functions*, Part II, §§13–14,
defines semiboundedness
using the interior of the set of prices with finite supremal profit. Here prices are continuous
linear functionals with the operator norm topology. For a parameterized technology
`Y : Z → Set E`, the effective domain at `z` is `profitDomain (Y z)`.
[McFadden, Chapter 1](https://eml.berkeley.edu/~mcfadden/prodecon/theory/ch1.pdf).
-/

@[expose] public section

namespace MathEconLib.Production

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Prices at which the values of feasible netputs are bounded above. For a nonempty
technology this is exactly the domain of finite supremal profits. -/
def profitDomain (Y : Set E) : Set (E →L[ℝ] ℝ) :=
  {p | BddAbove (p '' Y)}

/-- The effective price domain has nonempty interior. -/
def Semibounded (Y : Set E) : Prop := (interior (profitDomain Y)).Nonempty

variable {Y W : Set E} {p q : E →L[ℝ] ℝ}

/-- An upper bound can be checked directly on feasible netputs. -/
theorem mem_profitDomain_iff : p ∈ profitDomain Y ↔ ∃ b : ℝ, ∀ y ∈ Y, p y ≤ b := by
  constructor
  · exact fun ⟨b, hb⟩ ↦ ⟨b, fun y hy ↦ hb ⟨y, hy, rfl⟩⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, fun _ ⟨y, hy, he⟩ ↦ he ▸ hb y hy⟩

/-- Restricting feasible production enlarges the effective price domain. -/
theorem profitDomain_antitone (h : Y ⊆ W) : profitDomain W ⊆ profitDomain Y :=
  fun _ hp ↦ hp.mono (Set.image_mono h)

/-- An attained report bounds feasible profits at the reporting price. -/
theorem mem_profitDomain_of_attainsProfit {v : ℝ} (h : Firm.AttainsProfit p.toLinearMap Y v) :
    p ∈ profitDomain Y :=
  mem_profitDomain_iff.2 ⟨v, fun _ hy ↦ h.le hy⟩

@[simp] theorem zero_mem_profitDomain (Y : Set E) : 0 ∈ profitDomain Y :=
  mem_profitDomain_iff.2 ⟨0, fun _ _ ↦ le_rfl⟩

theorem add_mem_profitDomain (hp : p ∈ profitDomain Y) (hq : q ∈ profitDomain Y) :
    p + q ∈ profitDomain Y := by
  obtain ⟨b, hb⟩ := mem_profitDomain_iff.1 hp
  obtain ⟨c, hc⟩ := mem_profitDomain_iff.1 hq
  exact mem_profitDomain_iff.2 ⟨b + c, fun y hy ↦ add_le_add (hb y hy) (hc y hy)⟩

theorem smul_mem_profitDomain {a : ℝ} (ha : 0 ≤ a) (hp : p ∈ profitDomain Y) :
    a • p ∈ profitDomain Y := by
  obtain ⟨b, hb⟩ := mem_profitDomain_iff.1 hp
  exact mem_profitDomain_iff.2 ⟨a * b, fun y hy ↦ mul_le_mul_of_nonneg_left (hb y hy) ha⟩

/-- The effective price domain is convex even for a nonconvex technology. -/
theorem convex_profitDomain (Y : Set E) : Convex ℝ (profitDomain Y) :=
  fun _ hp _ hq _ _ ha hb _ ↦
    add_mem_profitDomain (smul_mem_profitDomain ha hp) (smul_mem_profitDomain hb hq)

/-- With free disposal, every effective price assigns nonnegative value to positive bundles.
A nonempty technology supplies the base netput from which arbitrary multiples are discarded. -/
theorem nonneg_of_mem_profitDomain_of_isLowerSet [PartialOrder E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] (hY : Y.Nonempty) (hlower : IsLowerSet Y) (hp : p ∈ profitDomain Y)
    {d : E} (hd : 0 ≤ d) : 0 ≤ p d := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨b, hb⟩ := mem_profitDomain_iff.1 hp
  by_contra! hneg
  let t := (b - p y + 1) / (-p d)
  have ht : 0 ≤ t := div_nonneg (by linarith [hb y hy]) (by linarith)
  have hfeas : y - t • d ∈ Y := hlower (sub_le_self _ (smul_nonneg ht hd)) hy
  have hbound := hb _ hfeas
  rw [map_sub, map_smul, smul_eq_mul] at hbound
  have he : t * (-p d) = b - p y + 1 := div_mul_cancel₀ _ (by linarith)
  linarith

end MathEconLib.Production
