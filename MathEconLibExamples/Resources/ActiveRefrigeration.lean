/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.CryogenicInventory
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Electricity prices and active refrigeration

Each fixed operating mode specifies a retention rate, an incremental equipment
charge and total energy over a common horizon. Energy is exogenous within a mode.
The passive option uses no incremental electricity. Opening stocks and tank sizes
are chosen separately for each alternative, with losses before each net draw.
-/

@[expose] public section

namespace MathEconLibExamples.ActiveRefrigeration

open CryogenicInventory

noncomputable section

/-- The physical interpretation uses retention in (0,1] and positive energy.
Tariffs can be signed. -/
structure Mode where
  retention : ℝ
  equipment : ℝ
  energy : ℝ

/-- Minimum capital cost of the liquid and tank before refrigeration expenses. -/
def capital (ds : List ℝ) (p c r : ℝ) := p * reserve r ds + c * tank r ds

/-- Least total cost at a given electricity tariff. -/
def total (ds : List ℝ) (p c tariff : ℝ) (m : Mode) :=
  capital ds p c m.retention + m.equipment + tariff * m.energy

/-- Some active design strictly beats every feasible passive purchase. -/
def Wins (ds : List ℝ) (p c r tariff : ℝ) (m : Mode) : Prop :=
  ∃ K s, Survives m.retention K ds s ∧
    ∀ L t, Survives r L ds t →
      p * s + c * K + m.equipment + tariff * m.energy < p * t + c * L

/-- Capital savings net of equipment cost per unit of electricity consumed. -/
def cutoff (ds : List ℝ) (p c r : ℝ) (m : Mode) :=
  (capital ds p c r - capital ds p c m.retention - m.equipment) / m.energy

variable {p c r : ℝ} {m : Mode}

/-- The minimum is realized by an actual stock and tank purchase. -/
theorem minimum (ds : List ℝ) (hr : 0 < r) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    ∃ K s, Survives r K ds s ∧ p * s + c * K = capital ds p c r := by
  obtain ⟨K, s, h, hb⟩ := (budget_iff hr ds p c (capital ds p c r) hp hc).mpr le_rfl
  exact ⟨K, s, h, le_antisymm hb
    ((budget_iff hr ds p c _ hp hc).mp ⟨K, s, h, le_rfl⟩)⟩

theorem wins_iff (ds : List ℝ) (hr : 0 < r) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hm : 0 < m.retention) (tariff : ℝ) :
    Wins ds p c r tariff m ↔ total ds p c tariff m < capital ds p c r := by
  unfold total
  constructor
  · rintro ⟨K, s, h, hw⟩
    obtain ⟨L, t, ht, he⟩ := minimum ds hr hp hc
    have hl : capital ds p c m.retention ≤ p * s + c * K :=
      (budget_iff hm ds p c _ hp hc).mp ⟨K, s, h, le_rfl⟩
    linarith [hw L t ht]
  · intro h
    obtain ⟨K, s, hs, he⟩ := minimum ds hm hp hc
    refine ⟨K, s, hs, fun L t ht ↦ ?_⟩
    have hl : capital ds p c r ≤ p * t + c * L :=
      (budget_iff hr ds p c _ hp hc).mp ⟨L, t, ht, le_rfl⟩
    linarith

/-- Positive energy gives a sharp upper tariff, including the case where even
free power cannot recover the equipment charge. -/
theorem tariff_iff (ds : List ℝ) (hr : 0 < r) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hm : 0 < m.retention) (he : 0 < m.energy) (tariff : ℝ) :
    Wins ds p c r tariff m ↔ tariff < cutoff ds p c r m := by
  rw [wins_iff ds hr hp hc hm, cutoff, lt_div_iff₀ he, total]
  constructor <;> intro h <;> linarith

/-- At the cutoff the two optimized bills coincide. -/
theorem tie (ds : List ℝ) (p c r : ℝ) (he : 0 < m.energy) :
    total ds p c (cutoff ds p c r m) m = capital ds p c r := by
  rw [total, cutoff, div_mul_cancel₀ _ he.ne']
  linarith

/-- One mode witnesses the highest tariff ceiling for the whole menu.
It need not minimize total cost at every lower price. -/
theorem menu_threshold {ι : Type*} (modes : ι → Mode) (menu : Finset ι)
    (hne : menu.Nonempty) (ds : List ℝ) (hr : 0 < r) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hm : ∀ i ∈ menu, 0 < (modes i).retention ∧ 0 < (modes i).energy) :
    ∃ j ∈ menu, ∀ tariff : ℝ, (∃ i ∈ menu, Wins ds p c r tariff (modes i)) ↔
      tariff < cutoff ds p c r (modes j) := by
  obtain ⟨j, hj, hmax⟩ := menu.exists_max_image (fun i ↦ cutoff ds p c r (modes i)) hne
  refine ⟨j, hj, fun tariff ↦ ?_⟩
  constructor
  · rintro ⟨i, hi, hw⟩
    exact ((tariff_iff ds hr hp hc (hm i hi).1 (hm i hi).2 tariff).mp hw).trans_le (hmax i hi)
  · exact fun h ↦ ⟨j, hj, (tariff_iff ds hr hp hc (hm j hj).1 (hm j hj).2 tariff).mpr h⟩

/-- Revealed preference across two tariffs. Any higher-price optimizer consumes
weakly less power, even when the cost minimizers are not unique. -/
theorem energy_le (ds : List ℝ) (p c : ℝ) {a b : ℝ} {u v : Mode} (hab : a < b)
    (hu : total ds p c a u ≤ total ds p c a v)
    (hv : total ds p c b v ≤ total ds p c b u) : v.energy ≤ u.energy := by
  unfold total at hu hv
  by_contra! h
  linarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr h)]

/-- On a delivery of four followed by a draw of two, avoiding two tank units
at three each pays for equipment costing two and four energy units below tariff one. -/
theorem delivery_example (tariff : ℝ) :
    Wins [-4, 2] 1 3 (1/2) tariff ⟨1, 2, 4⟩ ↔ tariff < 1 := by
  rw [tariff_iff _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [cutoff, capital, reserve, tank, max_def]

end

end MathEconLibExamples.ActiveRefrigeration
