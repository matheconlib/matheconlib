/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Trading farm water rights with downstream protection

A proposed transfer has a fixed size. Urban benefit is net of conveyance costs. The farm
forgoes production, and downstream communities lose return flows. Restoration uses real
resources. Payments to the farm and communities are transfers within the basin.

The model assumes transferable money, separate replacement supplies, additive losses
without double counting, and known costs. The essential flow requirement is physical.
-/

@[expose] public section

namespace MathEconLib.Competition.WaterRights

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One community's lost return flow, required restoration and unit costs. -/
structure Community (K : Type*) [Zero K] [LE K] where
  /-- Water previously available from farm return flows that the transfer removes. -/
  lost : K
  /-- Amount of the loss that must be restored in water. -/
  essential : K
  /-- Resource cost per unit restored. -/
  cost : K
  /-- Monetary damage per unit left unrestored. -/
  harm : K
  essential_nonneg : 0 ≤ essential
  essential_le : essential ≤ lost
  cost_nonneg : 0 ≤ cost
  harm_nonneg : 0 ≤ harm

namespace Community

variable (v : Community K)

/-- Residual harm after restoring quantity x. -/
def damage (x : K) : K := v.harm * (v.lost - x)

/-- Restore all lost water when replacement is weakly cheaper than the harm avoided. -/
def restore : K := if v.cost ≤ v.harm then v.lost else v.essential

/-- Essential units require water. For the rest, take the cheaper remedy. -/
def minimumCost : K :=
  v.cost * v.essential + min v.cost v.harm * (v.lost - v.essential)

/-- No feasible restoration plan can have lower resource cost plus residual damage. -/
theorem minimumCost_le {x : K} (hl : v.essential ≤ x) (hu : x ≤ v.lost) :
    v.minimumCost ≤ v.cost * x + v.damage x := by
  unfold minimumCost damage
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left v.cost v.harm) (sub_nonneg.mpr hl)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right v.cost v.harm) (sub_nonneg.mpr hu)
  linarith only [h₁, h₂]

/-- The minimum is attained even at ties and when all flow is essential. -/
theorem restore_spec :
    (v.essential ≤ v.restore ∧ v.restore ≤ v.lost) ∧
    v.cost * v.restore + v.damage v.restore = v.minimumCost := by
  unfold restore damage minimumCost
  split
  · rename_i h
    rw [min_eq_left h]
    exact ⟨⟨v.essential_le, le_rfl⟩, by linarith⟩
  · rename_i h
    rw [min_eq_right (le_of_not_ge h)]
    exact ⟨⟨le_rfl, v.essential_le⟩, rfl⟩

end Community

variable {ι : Type*} (s : Finset ι) (v : ι → Community K)

/-- Least total outlay including the farm's reservation payment. -/
def threshold (farm : K) : K := farm + ∑ i ∈ s, (v i).minimumCost

/-- Strict welfare gain for some physically feasible restoration plan. -/
def Improves (farm urban : K) : Prop :=
  ∃ x : ι → K, (∀ i ∈ s, (v i).essential ≤ x i ∧ x i ≤ (v i).lost) ∧
    farm + (∑ i ∈ s, ((v i).cost * x i + (v i).damage (x i))) < urban

/-- The city pays the farmer, buys replacement water and compensates each community.
Every other party breaks even or gains, and the city gains strictly within its budget. -/
def Deal (farm urban budget : K) : Prop :=
  ∃ (price : K) (x pay : ι → K), farm ≤ price ∧
    (∀ i ∈ s, (v i).essential ≤ x i ∧ x i ≤ (v i).lost ∧ (v i).damage (x i) ≤ pay i) ∧
    let outlay := price + ∑ i ∈ s, ((v i).cost * x i + pay i)
    outlay ≤ budget ∧ outlay < urban

/-- Private gains from trade must also cover the least downstream cost. -/
theorem improves_iff (farm urban : K) :
    Improves s v farm urban ↔ threshold s v farm < urban := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact lt_of_le_of_lt (add_le_add le_rfl (Finset.sum_le_sum fun i hi =>
      (v i).minimumCost_le (hx i hi).1 (hx i hi).2)) h
  · intro h
    refine ⟨fun i => (v i).restore, fun i _ => (v i).restore_spec.1, ?_⟩
    simpa only [threshold, fun i => (v i).restore_spec.2] using h

/-- Sharp budget and participation test. Exact compensation attains the threshold. -/
theorem deal_iff (farm urban budget : K) :
    Deal s v farm urban budget ↔
      threshold s v farm ≤ budget ∧ threshold s v farm < urban := by
  constructor
  · rintro ⟨price, x, pay, hp, hx, hb, hu⟩
    have h : threshold s v farm ≤ price + ∑ i ∈ s, ((v i).cost * x i + pay i) := by
      refine add_le_add hp (Finset.sum_le_sum fun i hi => ?_)
      obtain ⟨hl, hr, hc⟩ := hx i hi
      exact ((v i).minimumCost_le hl hr).trans (add_le_add le_rfl hc)
    exact ⟨h.trans hb, lt_of_le_of_lt h hu⟩
  · intro h
    refine ⟨farm, fun i => (v i).restore, fun i => (v i).damage (v i).restore, le_rfl,
      fun i _ => ⟨(v i).restore_spec.1.1, (v i).restore_spec.1.2, le_rfl⟩, ?_⟩
    simpa only [threshold, fun i => (v i).restore_spec.2] using h

/-- In the absence of a binding spending limit, a strict basin gain is equivalent to
the existence of a transfer that protects every affected party. -/
theorem improves_iff_deal (farm urban : K) :
    Improves s v farm urban ↔ Deal s v farm urban urban := by
  rw [improves_iff, deal_iff]
  exact ⟨fun h => ⟨h.le, h⟩, And.right⟩

private def villages (i : Bool) : Community ℚ :=
  if i then ⟨10, 4, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  else ⟨5, 2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- One village receives four units plus six in cash. The other gets all five units.
example : (villages true).restore = 4 ∧ (villages false).restore = 5 ∧
    Deal {true, false} villages 60 100 88 ∧ ¬ Deal {true, false} villages 60 100 87 ∧
    ¬ Improves {true, false} villages 60 80 ∧ ¬ Improves {true, false} villages 60 88 := by
  norm_num [deal_iff, improves_iff, threshold, Finset.sum_insert, villages,
    Community.minimumCost, Community.restore]

end MathEconLib.Competition.WaterRights
