/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seasonal food access and the value of retargeting transfers

A basket can specify portions for each person, with a separate requirement index
for each person and nutrient. Availability, delivered cost and requirements are
inputs. A transfer makes a basket affordable but does not guarantee consumption.
The household calculations assume fixed prices and no competition for stocks.

For one uncertain delivery period, compare transfers committed before the state
is known with transfers assigned afterwards. Both must work in every state.
This prices a reserve for one period, not the sum of expenditures over a year.

Motivation: Schneider et al., Assessing the Affordability of Nutrient-Adequate
Diets (Malawi). The numerical illustration is hypothetical.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SeasonalNutrition

open Finset Preferences

variable {X N : Type*}

/-- Local baskets meeting every specified minimum. -/
def menu (stock : Set X) (content : X → N → ℝ) (need : N → ℝ) : Set X :=
  {x | x ∈ stock ∧ ∀ n, need n ≤ content x n}

/-- The household can purchase some adequate basket with an additional transfer. -/
def Access (A : Set X) (cost : X → ℝ) (cash grant : ℝ) : Prop :=
  0 ≤ grant ∧ ∃ x ∈ A, cost x ≤ cash + grant

/-- Unlimited purchasing power helps exactly when an adequate basket is offered. -/
theorem any_grant_iff (A : Set X) (cost : X → ℝ) (cash : ℝ) :
    (∃ g, Access A cost cash g) ↔ A.Nonempty := by
  constructor
  · rintro ⟨_, _, x, hx, _⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨max 0 (cost x - cash), le_max_left _ _, x, hx,
      by linarith [le_max_right (0 : ℝ) (cost x - cash)]⟩

/-- Choose a cheapest adequate basket and characterize every sufficient transfer.
The price gap is clipped at zero even if the household can already afford it. -/
theorem threshold (A : Set X) (hfin : A.Finite) (ha : A.Nonempty)
    (cost : X → ℝ) (cash : ℝ) :
    ∃ x ∈ Choice.maximizers (Preference.ofUtility fun y => -cost y) A,
      ∀ g, Access A cost cash g ↔ max 0 (cost x - cash) ≤ g := by
  obtain ⟨x, hx, hm⟩ := hfin.exists_minimalFor cost A ha
  have h (y : X) (hy : y ∈ A) : cost x ≤ cost y :=
    le_of_not_gt fun ht => ht.not_ge (hm hy ht.le)
  refine ⟨x, (Choice.mem_maximizers_ofUtility _).mpr
    ⟨hx, fun y hy => neg_le_neg (h y hy)⟩, fun g => ?_⟩
  rw [max_le_iff]
  constructor
  · rintro ⟨hg, y, hy, he⟩
    exact ⟨hg, by linarith [h y hy]⟩
  · rintro ⟨hg, he⟩
    exact ⟨hg, x, hx, by linarith⟩

variable {H Ω : Type*} [Fintype H] [Fintype Ω] [Nonempty Ω]

/-- Peak affordability gap of a particular household. -/
def peak (d : H → Ω → ℝ) (i : H) : ℝ := univ.sup' univ_nonempty (d i)

/-- A retargetable reserve must cover the most expensive joint state. -/
def reserve (d : H → Ω → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun ω => ∑ i, d i ω

variable (A : H → Ω → Set X) (cost : H → Ω → X → ℝ) (cash d : H → Ω → ℝ)

omit [Fintype H] [Fintype Ω] [Nonempty Ω] in
/-- Construct the whole table of shortfalls from local basket data. A missing
menu in even one household-state pair precludes such a finite table. -/
theorem gaps_iff (stock : H → Ω → Set X) (content : H → Ω → X → N → ℝ)
    (need : H → Ω → N → ℝ) (hf : ∀ i ω, (stock i ω).Finite) :
    (∃ gap : H → Ω → ℝ, ∀ i ω g,
      Access (menu (stock i ω) (content i ω) (need i ω)) (cost i ω) (cash i ω) g ↔
        gap i ω ≤ g) ↔
      ∀ i ω, (menu (stock i ω) (content i ω) (need i ω)).Nonempty := by
  constructor
  · rintro ⟨gap, hg⟩ i ω
    exact (any_grant_iff _ (cost i ω) (cash i ω)).mp ⟨_, (hg i ω _).mpr le_rfl⟩
  · intro h
    have aux (i : H) (ω : Ω) := threshold _ ((hf i ω).subset
      (show menu (stock i ω) (content i ω) (need i ω) ⊆ stock i ω from fun _ hx => hx.1))
      (h i ω) (cost i ω) (cash i ω)
    choose x _ hx using aux
    exact ⟨fun i ω => max 0 (cost i ω (x i ω) - cash i ω), hx⟩

/-- A single set of household entitlements versus a state-contingent allocation.
The input thresholds can be obtained from the finite basket theorem above. -/
theorem budgets
    (hd : ∀ i ω g, Access (A i ω) (cost i ω) (cash i ω) g ↔ d i ω ≤ g) (B : ℝ) :
    ((∃ g : H → ℝ, (∑ i, g i) ≤ B ∧
        ∀ i ω, Access (A i ω) (cost i ω) (cash i ω) (g i)) ↔ (∑ i, peak d i) ≤ B) ∧
    ((∀ ω, ∃ g : H → ℝ, (∑ i, g i) ≤ B ∧
        ∀ i, Access (A i ω) (cost i ω) (cash i ω) (g i)) ↔ reserve d ≤ B) := by
  constructor
  · constructor
    · rintro ⟨g, hb, h⟩
      exact (sum_le_sum fun i _ => sup'_le _ _ fun ω _ =>
        (hd i ω _).mp (h i ω)).trans hb
    · intro hb
      exact ⟨peak d, hb, fun i ω => (hd i ω _).mpr (le_sup' (d i) (mem_univ ω))⟩
  · constructor
    · intro h
      apply sup'_le
      intro ω _
      obtain ⟨g, hb, ha⟩ := h ω
      exact (sum_le_sum fun i _ => (hd i ω _).mp (ha i)).trans hb
    · intro hb ω
      exact ⟨fun i => d i ω, (le_sup' (fun t => ∑ i, d i t) (mem_univ ω)).trans hb,
        fun i => (hd i ω _).mpr le_rfl⟩

/-- Targeting has zero reserve savings precisely when all household gaps
peak together. A common maximizer need not be unique. -/
theorem simultaneous :
    reserve d = (∑ i, peak d i) ↔ ∃ ω, ∀ i, d i ω = peak d i := by
  have h (ω : Ω) (i : H) : d i ω ≤ peak d i := le_sup' (d i) (mem_univ ω)
  constructor
  · intro he
    obtain ⟨ω, _, hw⟩ := exists_mem_eq_sup' univ_nonempty (fun t => ∑ i, d i t)
    refine ⟨ω, fun i => ?_⟩
    exact (sum_eq_sum_iff_of_le (fun j _ => h ω j)).mp (hw.symm.trans he) i (mem_univ i)
  · rintro ⟨ω, hw⟩
    apply le_antisymm
    · exact sup'_le _ _ fun t _ => sum_le_sum fun i _ => h t i
    · exact (sum_congr rfl fun i _ => (hw i).symm).le.trans
        (le_sup' (fun t => ∑ i, d i t) (mem_univ ω))

/-- The most the authority can pay for timely targeting is the smallest
total unused entitlement across states. -/
theorem fee_iff (fee : ℝ) :
    reserve d + fee ≤ (∑ i, peak d i) ↔ ∀ ω, fee ≤ ∑ i, (peak d i - d i ω) := by
  simp only [← le_sub_iff_add_le, reserve, sup'_le_iff, mem_univ, forall_const,
    sum_sub_distrib]
  exact forall_congr' fun ω => by constructor <;> intro h <;> linarith

-- Two households each face a ten-unit gap, in different possible states.
-- The authority can pay up to ten units for timely targeting.
example (fee : ℝ) :
    let gap := fun i ω : Bool => if i = ω then (10 : ℝ) else 0
    reserve gap + fee ≤ (∑ i, peak gap i) ↔ fee ≤ 10 := by
  intro gap
  have hp (i : Bool) : peak gap i = 10 := by
    apply le_antisymm
    · apply sup'_le
      intro ω _
      unfold gap
      split <;> norm_num
    · exact (show (10 : ℝ) = gap i i by simp [gap]).le.trans (le_sup' (gap i) (mem_univ i))
  rw [fee_iff]
  norm_num [hp, gap, Bool.forall_bool]

-- If both gaps peak during the same disruption, retargeting saves nothing.
example :
    let gap := fun (_ : Bool) (ω : Bool) => if ω then (10 : ℝ) else 0
    reserve gap = ∑ i, peak gap i := by
  intro gap
  apply (simultaneous gap).mpr
  refine ⟨true, fun i => le_antisymm (le_sup' (gap i) (mem_univ true)) ?_⟩
  apply sup'_le
  intro ω _
  cases ω <;> norm_num [gap]

end MathEconLib.Examples.SeasonalNutrition
