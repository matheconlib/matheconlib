/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.CryogenicInventory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Insulation with installed tank capacity

Use the loss-before-draw convention of CryogenicInventory. Existing capacity is sunk
and cannot be resold. New capacity is divisible at a constant price. Insulation changes
retention without displacing usable space. Prices cover one common planning horizon.
-/

@[expose] public section

namespace MathEconLibExamples.Insulation

open CryogenicInventory

noncomputable section

/-- Purchase cost of liquid and expansion beyond installed capacity b. -/
def bill (p c b K s : ℝ) : ℝ := p * s + c * max 0 (K - b)

/-- Cost at the least feasible stock and tank size. -/
def cost (ds : List ℝ) (p c b r : ℝ) : ℝ := bill p c b (tank r ds) (reserve r ds)

/-- A specific upgrade beats every feasible baseline design after resizing. -/
def Pays (ds : List ℝ) (p c b r q I : ℝ) : Prop :=
  ∃ K s, Survives q K ds s ∧
    ∀ L t, Survives r L ds t → I + bill p c b K s < bill p c b L t

variable {r q p c : ℝ} {ds : List ℝ}

/-- Minimum stock and minimum usable capacity are simultaneously attainable.
Unused installed space can be left idle. -/
theorem attained (hr : 0 < r) (ds : List ℝ) :
    Survives r (tank r ds) ds (reserve r ds) :=
  (survives_iff hr _ _ _).mpr ⟨le_rfl,
    (reserve_le_iff hr _ _).mpr ((tank_le_iff hr ds _).mp le_rfl 0), le_rfl⟩

/-- Better retention weakly reduces both requirements, including after replenishment. -/
theorem needs_le (hr : 0 < r) (h : r ≤ q) (ds : List ℝ) :
    reserve q ds ≤ reserve r ds ∧ tank q ds ≤ tank r ds := by
  obtain ⟨hs, _, hk⟩ := (survives_iff (hr.trans_le h) _ _ _).mp
    (survives_mono h ds (attained hr ds))
  exact ⟨hs, hk⟩

theorem least_bill (hr : 0 < r) (hp : 0 ≤ p) (hc : 0 ≤ c) (b : ℝ)
    {K s : ℝ} (h : Survives r K ds s) : cost ds p c b r ≤ bill p c b K s := by
  obtain ⟨hs, _, hk⟩ := (survives_iff hr _ _ _).mp h
  exact add_le_add (mul_le_mul_of_nonneg_left hs hp)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub hk le_rfl)) hc)

/-- Exact willingness to pay for raising retention from r to q. -/
def value (ds : List ℝ) (p c b r q : ℝ) : ℝ :=
  p * (reserve r ds - reserve q ds) +
    c * (max 0 (tank r ds - b) - max 0 (tank q ds - b))

theorem pays_iff (hr : 0 < r) (hq : 0 < q) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (ds : List ℝ) (b I : ℝ) : Pays ds p c b r q I ↔ I < value ds p c b r q := by
  have he : value ds p c b r q = cost ds p c b r - cost ds p c b q := by
    unfold value cost bill
    ring
  rw [he]
  constructor
  · rintro ⟨K, s, h, hw⟩
    have hwin : I + bill p c b K s < cost ds p c b r := hw _ _ (attained hr ds)
    linarith [least_bill hq hp hc b h]
  · intro h
    refine ⟨_, _, attained hq ds, fun L t ht ↦ ?_⟩
    change I + cost ds p c b q < _
    linarith [least_bill hr hp hc b ht]

/-- At the ceiling the two optimized bills tie. -/
theorem tie (ds : List ℝ) (p c b r q : ℝ) :
    value ds p c b r q + cost ds p c b q = cost ds p c b r := by
  unfold value cost bill
  ring

/-- With no installed tank the full capacity reduction is credited. -/
theorem new_build (ds : List ℝ) (p c r q : ℝ) :
    value ds p c 0 r q = p * (reserve r ds - reserve q ds) +
      c * (tank r ds - tank q ds) := by
  have hn (a : ℝ) : 0 ≤ tank a ds := by
    cases ds with
    | nil => exact le_rfl
    | cons d tail => exact (reserve_nonneg a (d :: tail)).trans (le_max_left _ _)
  simp [value, max_eq_right (hn r), max_eq_right (hn q)]

/-- More installed capacity can only lower the investment ceiling. -/
theorem value_antitone (hr : 0 < r) (h : r ≤ q) (hc : 0 ≤ c) (p : ℝ) (ds : List ℝ) :
    Antitone (fun b ↦ value ds p c b r q) := by
  intro a b hab
  have ht := (needs_le hr h ds).2
  unfold value
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hc
  simp only [max_def]
  split_ifs <;> linarith

/-- A sufficiently large existing tank eliminates the entire capacity credit. -/
theorem retrofit (hr : 0 < r) (h : r ≤ q) (p c b : ℝ) (ds : List ℝ)
    (hb : tank r ds ≤ b) : value ds p c b r q = p * (reserve r ds - reserve q ds) := by
  have ht := (needs_le hr h ds).2.trans hb
  simp [value, max_eq_left (sub_nonpos.mpr hb), max_eq_left (sub_nonpos.mpr ht)]

/-- A delivery of four followed by a draw of two. Neither design buys opening
inventory. Insulation saves two capacity units on a new build and none on a retrofit. -/
theorem delivery_example :
    value [-4, 2] 1 1 0 (1/2) 1 = 2 ∧ value [-4, 2] 1 1 4 (1/2) 1 = 0 := by
  norm_num [value, reserve, tank, max_def]

end

end MathEconLibExamples.Insulation
