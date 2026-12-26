/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharing farm machinery during a short harvest window

Each timely acre saves the same amount relative to custom hiring. Contractors handle
all overflow. Acreage is divisible, and charges and savings refer to one season.
A guarantee is measured per requested acre, including acres ultimately hired out.

The proportional plan gives all farms the same service fraction and charge per requested
acre. A separate question is whether a subgroup can secure more for itself by leaving.
A departing group can hire out everything or buy an identical machine on the same terms.
The group can redistribute its savings. The figures below are synthetic.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.EquipmentCoop

open Preferences

variable {ι : Type*} [Fintype ι]

/-- A feasible service and billing plan covers the fixed cost exactly and leaves
each farm at least the promised net savings per requested acre. -/
def Delivers (a : ι → ℝ) (cap fixed saving floor : ℝ) (work bill : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ work i ∧ work i ≤ a i) ∧ (∑ i, work i) ≤ cap ∧
    (∑ i, bill i) = fixed ∧
    ∀ i, 0 ≤ bill i ∧ bill i + floor * a i ≤ saving * work i

/-- Divide an amount in proportion to requested acres. -/
def share (a : ι → ℝ) (amount : ℝ) (i : ι) : ℝ :=
  (amount / ∑ j, a j) * a i

theorem share_total {a : ι → ℝ} (ha : 0 < ∑ i, a i) (amount : ℝ) :
    ∑ i, share a amount i = amount := by
  unfold share
  rw [← Finset.mul_sum, div_mul_cancel₀ _ ha.ne']

/-- No billing rule can promise more than the available operating savings. -/
theorem Delivers.budget {a work bill : ι → ℝ} {cap fixed saving floor : ℝ}
    (h : Delivers a cap fixed saving floor work bill) (hs : 0 ≤ saving) :
    fixed + floor * (∑ i, a i) ≤ saving * min (∑ i, a i) cap := by
  obtain ⟨hw, hc, hb, hp⟩ := h
  have bound : (∑ i, work i) ≤ min (∑ i, a i) cap :=
    le_min (Finset.sum_le_sum fun i _ => (hw i).2) hc
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hp i).2
  rw [Finset.sum_add_distrib, hb, ← Finset.mul_sum, ← Finset.mul_sum] at total
  exact total.trans (mul_le_mul_of_nonneg_left bound hs)

/-- The budget bound suffices. The same proportions divide machine time and the bill,
so a farm with no requested acres receives no service and pays nothing. -/
theorem proportional {a : ι → ℝ} {cap fixed saving floor : ℝ}
    (ha : ∀ i, 0 ≤ a i) (ht : 0 < ∑ i, a i) (hc : 0 ≤ cap) (hf : 0 ≤ fixed)
    (h : fixed + floor * (∑ i, a i) ≤ saving * min (∑ i, a i) cap) :
    Delivers a cap fixed saving floor (share a (min (∑ i, a i) cap)) (share a fixed) := by
  refine ⟨fun i => ?_, ?_, share_total ht fixed, fun i => ?_⟩
  · have hu := (div_le_one ht).mpr (min_le_left (∑ i, a i) cap)
    exact ⟨mul_nonneg (div_nonneg (le_min ht.le hc) ht.le) (ha i),
      (mul_le_mul_of_nonneg_right hu (ha i)).trans (one_mul _).le⟩
  · rw [share_total ht]
    exact min_le_right _ _
  · refine ⟨mul_nonneg (div_nonneg hf ht.le) (ha i), ?_⟩
    have rate : fixed / (∑ i, a i) + floor ≤ saving * (min (∑ i, a i) cap / ∑ i, a i) := by
      rw [← mul_div_assoc, le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
      exact h
    unfold share
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right rate (ha i)

/-- Exact test for a common guarantee, allowing arbitrary workloads and charges. -/
theorem affordable_iff {a : ι → ℝ} {cap fixed saving : ℝ}
    (ha : ∀ i, 0 ≤ a i) (ht : 0 < ∑ i, a i) (hc : 0 ≤ cap) (hf : 0 ≤ fixed)
    (hs : 0 ≤ saving) (floor : ℝ) :
    (∃ work bill, Delivers a cap fixed saving floor work bill) ↔
      fixed + floor * (∑ i, a i) ≤ saving * min (∑ i, a i) cap := by
  exact ⟨fun ⟨_, _, h⟩ => h.budget hs, fun h => ⟨_, _, proportional ha ht hc hf h⟩⟩

/-- The highest attainable guarantee. A negative optimum means the cooperative
cannot break even for all members. The guarantee need not be chosen in advance. -/
theorem best_floor {a : ι → ℝ} {cap fixed saving : ℝ}
    (ha : ∀ i, 0 ≤ a i) (ht : 0 < ∑ i, a i) (hc : 0 ≤ cap) (hf : 0 ≤ fixed)
    (hs : 0 ≤ saving) :
    (saving * min (∑ i, a i) cap - fixed) / (∑ i, a i) ∈
      Choice.maximizers (Preference.ofUtility (fun g : ℝ => g))
        {g | ∃ work bill, Delivers a cap fixed saving g work bill} := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  constructor
  · apply (affordable_iff ha ht hc hf hs _).mpr
    rw [div_mul_cancel₀ _ ht.ne']
    linarith
  · intro g hg
    have h := (affordable_iff ha ht hc hf hs g).mp hg
    exact (le_div_iff₀ ht).mpr (by linarith)

/-- A departing coalition can always fall back on hiring out all its acres. -/
def worth (a : ι → ℝ) (cap fixed saving : ℝ) (S : Finset ι) : ℝ :=
  max 0 (saving * min (∑ i ∈ S, a i) cap - fixed)

/-- With enough capacity to serve every acre, any individually affordable,
balanced split of the bill protects every subgroup against departure. Each
subgroup already pays at most the full cost of a replacement machine. -/
theorem no_breakaway {a bill : ι → ℝ} {cap fixed saving : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : (∑ i, a i) ≤ cap)
    (hb : ∀ i, 0 ≤ bill i) (he : ∑ i, bill i = fixed)
    (hp : ∀ i, bill i ≤ saving * a i) (S : Finset ι) :
    worth a cap fixed saving S ≤ ∑ i ∈ S, (saving * a i - bill i) := by
  have hs : (∑ i ∈ S, a i) ≤ cap :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => ha i)).trans hc
  have hbill : (∑ i ∈ S, bill i) ≤ fixed :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => hb i)).trans he.le
  rw [worth, min_eq_left hs]
  refine max_le (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hp i)) ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- If any one member can be omitted without losing capacity utilization, every
division of positive full-capacity surplus admits a profitable breakaway.
The payoffs may even be signed. -/
theorem breakaway [DecidableEq ι] {a payoff : ι → ℝ} {cap fixed saving : ℝ}
    (hfull : ∀ i, cap ≤ ∑ j ∈ Finset.univ.erase i, a j)
    (hpos : 0 < saving * cap - fixed)
    (he : ∑ i, payoff i = saving * cap - fixed) :
    ∃ i, (∑ j ∈ Finset.univ.erase i, payoff j) <
      worth a cap fixed saving (Finset.univ.erase i) := by
  have hp : ∃ i, 0 < payoff i := by
    by_contra h
    have hn : ∑ i, payoff i ≤ 0 :=
      Finset.sum_nonpos fun i _ => le_of_not_gt fun hi => h ⟨i, hi⟩
    linarith
  obtain ⟨i, hi⟩ := hp
  refine ⟨i, ?_⟩
  rw [worth, min_eq_right (hfull i), max_eq_right hpos.le]
  have hx := Finset.sum_erase_add Finset.univ payoff (Finset.mem_univ i)
  linarith

/-- Three farms request sixty acres each. At ten dollars saved per acre, no single
farm covers the seven-hundred-dollar charge. Together they can each retain at least
one hundred dollars, even though the machine handles only one hundred acres. -/
theorem three_farms :
    (10 : ℝ) * 60 < 700 ∧
    Delivers (fun _ : Fin 3 => 60) 100 700 10 (5 / 3)
      (share (fun _ : Fin 3 => 60) 100) (share (fun _ : Fin 3 => 60) 700) := by
  have ht : ∑ _i : Fin 3, (60 : ℝ) = 180 := by norm_num
  have h := proportional (a := fun _ : Fin 3 => (60 : ℝ)) (cap := 100) (fixed := 700)
    (saving := 10) (floor := 5 / 3) (by intro i; norm_num) (by rw [ht]; norm_num)
    (by norm_num) (by norm_num) (by rw [ht]; norm_num [min_def])
  rw [ht, min_eq_right (by norm_num : (100 : ℝ) ≤ 180)] at h
  exact ⟨by norm_num, h⟩

/-- No division of the three hundred dollars stops every two-farm breakaway. -/
theorem two_can_leave (p : Fin 3 → ℝ) (he : ∑ i, p i = 300) :
    ∃ i, (∑ j ∈ Finset.univ.erase i, p j) <
      worth (fun _ : Fin 3 => 60) 100 700 10 (Finset.univ.erase i) := by
  refine breakaway ?_ (by norm_num) ?_
  · intro i
    norm_num [Finset.card_erase_of_mem]
  · rw [he]
    norm_num

end MathEconLib.Examples.EquipmentCoop
