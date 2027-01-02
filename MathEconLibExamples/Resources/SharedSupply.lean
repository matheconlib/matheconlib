/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharing a fixed cost to replace imports

A finite group can build one facility at the same price any member would pay alone.
Each industry needs its full order, and may instead import it at a known delivered cost.
Participation requires strict savings and charges cannot be negative. Costs are for one
period. The capacity test measures local supply of the specified final goods only.
Equipment, spares and upstream inputs may still be imported.
-/

@[expose] public section

namespace MathEconLibExamples.SharedSupply

variable {ι : Type*} [Fintype ι]

/-- A charge schedule covers the facility exactly and leaves every member better off.
The margin is the avoided import bill less private local costs before common charges. -/
def Funds (margin : ι → ℝ) (fixed : ℝ) (charge : ι → ℝ) : Prop :=
  (∑ i, charge i) = fixed ∧ ∀ i, 0 ≤ charge i ∧ charge i < margin i

/-- Proportional charges retain the same fraction of each industry's margin. -/
theorem proportional_funds (m : ι → ℝ) (F : ℝ) (hF : 0 ≤ F)
    (hm : ∀ i, 0 < m i) (hs : F < ∑ i, m i) :
    Funds m F (fun i ↦ F / (∑ j, m j) * m i) := by
  have ht := hF.trans_lt hs
  refine ⟨?_, fun i ↦ ⟨mul_nonneg (div_nonneg hF ht.le) (hm i).le, ?_⟩⟩
  · rw [← Finset.mul_sum, div_mul_cancel₀ _ ht.ne']
  · exact mul_lt_of_lt_one_left (hm i) ((div_lt_one ht).mpr hs)

/-- Positive total surplus alone can conceal a member who requires a subsidy. -/
theorem funding_iff [Nonempty ι] (m : ι → ℝ) (F : ℝ) (hF : 0 ≤ F) :
    (∃ charge, Funds m F charge) ↔ (∀ i, 0 < m i) ∧ F < ∑ i, m i := by
  constructor
  · rintro ⟨charge, rfl, h⟩
    exact ⟨fun i ↦ (h i).1.trans_lt (h i).2,
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (h i).2⟩
  · rintro ⟨hm, hs⟩
    exact ⟨_, proportional_funds m F hF hm hs⟩

/-- No subgroup could pay less in total by building its own identical facility. -/
theorem subgroup_bound {m charge : ι → ℝ} {F : ℝ} (h : Funds m F charge)
    (s : Finset ι) : ∑ i ∈ s, charge i ≤ F := by
  rw [← h.1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ ↦ (h.2 i).1

/-- Industry-specific quantities and total bills for meeting the order in full.
Load is the industry's full-order use of a common facility, in shared capacity units.
Physical inputs are intended to be nonnegative. -/
structure Order where
  demand : ℝ
  capacity : ℝ
  load : ℝ
  importedCost : ℝ
  privateCost : ℝ

/-- Each industry can make its own order and the common facility can handle all loads. -/
def Fits (a : ι → Order) (K : ℝ) : Prop :=
  (∀ i, (a i).demand ≤ (a i).capacity) ∧ (∑ i, (a i).load) ≤ K

/-- Every standalone build costs strictly more than importing. A single shared build
serves every order and admits a balanced schedule with strict savings for everyone. -/
def JointOnly (a : ι → Order) (K F : ℝ) : Prop :=
  Fits a K ∧ (∀ i, (a i).importedCost < (a i).privateCost + F) ∧
    ∃ charge : ι → ℝ, (∑ i, charge i) = F ∧
      ∀ i, 0 ≤ charge i ∧ (a i).privateCost + charge i < (a i).importedCost

/-- Sharp fixed-cost window for joint supply when every standalone build loses money. -/
theorem jointOnly_iff [Nonempty ι] (a : ι → Order) (K F : ℝ) (hF : 0 ≤ F) :
    JointOnly a K F ↔ Fits a K ∧
      (∀ i, 0 < (a i).importedCost - (a i).privateCost ∧
        (a i).importedCost - (a i).privateCost < F) ∧
      F < ∑ i, ((a i).importedCost - (a i).privateCost) := by
  let m := fun i ↦ (a i).importedCost - (a i).privateCost
  constructor
  · rintro ⟨fit, solo, c, budget, gain⟩
    have hc : Funds m F c := ⟨budget, fun i ↦ ⟨(gain i).1, by
      dsimp [m]
      linarith [(gain i).2]⟩⟩
    obtain ⟨pos, total⟩ := (funding_iff m F hF).mp ⟨c, hc⟩
    exact ⟨fit, fun i ↦ ⟨pos i, by linarith [solo i]⟩, total⟩
  · rintro ⟨fit, h, total⟩
    obtain ⟨c, budget, gain⟩ := (funding_iff m F hF).mpr ⟨fun i ↦ (h i).1, total⟩
    refine ⟨fit, fun i ↦ by linarith [(h i).2], c, budget, fun i ↦ ⟨(gain i).1, ?_⟩⟩
    have hi := (gain i).2
    dsimp [m] at hi
    linarith

/-- Hypothetical oxygen, metal and aggregate orders sharing an off-world power plant.
Full loads sum to six. Avoided costs net of private production are seven, four and two. -/
def outpost (i : Fin 3) : Order :=
  if i = 0 then ⟨2, 2, 3, 10, 3⟩ else if i = 1 then ⟨1, 2, 2, 9, 5⟩ else ⟨4, 5, 1, 6, 4⟩

/-- Both price endpoints are excluded. At a cost of ten the best pair
can afford the plant, while at twelve all three margins are needed. -/
theorem outpost_iff (K F : ℝ) (hF : 0 ≤ F) :
    JointOnly outpost K F ↔ 6 ≤ K ∧ 7 < F ∧ F < 13 := by
  rw [jointOnly_iff _ _ _ hF]
  norm_num [Fits, Fin.forall_fin_succ, Fin.sum_univ_succ, outpost]
  intro _ _ h
  constructor <;> linarith

end MathEconLibExamples.SharedSupply
