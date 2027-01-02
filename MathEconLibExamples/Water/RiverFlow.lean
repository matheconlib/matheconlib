/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Protecting river flow when wells also deplete the river

A district must deliver a fixed volume during one season. It pumps `x` from an aquifer and
diverts the balance at a dam. Each unit pumped cuts river flow by `capture` units within the
season. Replacing one unit of diversion with pumping therefore saves only `1 - capture` units
downstream. Capture is an assumed coefficient. Storage dynamics, delayed effects, return
flows and changes in demand are outside this example.

The district pays a charge per unit of **river depletion**, a transfer excluded from resource
cost. `mem_maximizers_iff` solves its private problem. `feasible_nonempty_iff` tests the river
floor before pricing it. `meets_floor_iff` inverts the district's response, and
`feasible_and_isMinOn_iff` shows that the least sufficient nonnegative charge implements the unique
least-cost compliant mix. `cost_change_bounds` uses the charges at two attainable floors to
bound the change in minimized cost. Units and numbers in the worked example are synthetic.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Water.RiverFlow

open MathEconLib.Choice MathEconLib.Preferences Set

/-- Physical limits and quadratic costs for one delivery obligation. -/
structure Basin where
  /-- Required deliveries. -/
  demand : ℝ
  /-- Maximum diversion at the dam. -/
  dam : ℝ
  /-- Maximum pumping from the aquifer. -/
  well : ℝ
  /-- River flow at the compliance point in the absence of either withdrawal. -/
  inflow : ℝ
  /-- Fraction of pumping drawn from the river during this season. -/
  capture : ℝ
  /-- Pumping cost coefficient. -/
  a : ℝ
  /-- Diversion cost coefficient. -/
  b : ℝ
  /-- Pumping can reduce flow by at most the volume pumped. -/
  capture_mem : capture ∈ Icc (0 : ℝ) 1
  /-- Pumping cost is strictly convex. -/
  a_pos : 0 < a
  /-- Diversion cost is strictly convex. -/
  b_pos : 0 < b

namespace Basin

variable (s : Basin) (p f x : ℝ)

/-- The dam cannot deliver more than its capacity. -/
def lower : ℝ := max 0 (s.demand - s.dam)

/-- Pumping cannot exceed well capacity or total deliveries. -/
def upper : ℝ := min s.well s.demand

/-- Pumping levels that respect both source capacities. -/
def menu : Set ℝ := Icc s.lower s.upper

/-- The pumping interval is exactly the pair of original source constraints. -/
theorem mem_menu_iff : x ∈ s.menu ↔
    x ∈ Icc 0 s.well ∧ s.demand - x ∈ Icc 0 s.dam := by
  simp only [menu, mem_Icc, lower, upper, max_le_iff, le_min_iff]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Flow left after diversion and the depletion attributable to the wells. -/
def flow : ℝ := s.inflow - (s.demand - x) - s.capture * x

/-- Physically possible choices meeting downstream flow floor `f`. -/
def feasible : Set ℝ := {x ∈ s.menu | f ≤ s.flow x}

theorem flow_mono : Monotone s.flow := by
  intro x y h
  unfold flow
  linarith [mul_nonneg (sub_nonneg.mpr s.capture_mem.2) (sub_nonneg.mpr h)]

/-- Even full capture is allowed. Then changing sources cannot save any river water. -/
theorem feasible_nonempty_iff :
    (s.feasible f).Nonempty ↔ s.lower ≤ s.upper ∧ f ≤ s.flow s.upper := by
  constructor
  · rintro ⟨y, ⟨hl, hu⟩, hf⟩
    exact ⟨hl.trans hu, hf.trans (s.flow_mono hu)⟩
  · rintro ⟨h, hf⟩
    exact ⟨s.upper, ⟨h, le_rfl⟩, hf⟩

/-- Resource cost, excluding charge revenue. -/
def cost : ℝ := s.a * x ^ 2 + s.b * (s.demand - x) ^ 2

/-- The district minimizes costs inclusive of the depletion charge. -/
def bill : ℝ := s.cost x + p * (s.inflow - s.flow x)

/-- Unconstrained optimum at charge `p`. -/
def target : ℝ := (2 * s.b * s.demand + p * (1 - s.capture)) / (2 * (s.a + s.b))

/-- Private pumping choice, clipped to the equipment and delivery limits. -/
def response : ℝ := max s.lower (min s.upper (s.target p))

theorem response_mem (h : s.lower ≤ s.upper) : s.response p ∈ s.menu :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem denom_pos : 0 < 2 * (s.a + s.b) :=
  mul_pos (by norm_num) (add_pos s.a_pos s.b_pos)

/-- The bill gap separates curvature from the marginal cost of a binding limit. -/
theorem bill_gap (y : ℝ) :
    s.bill p x - s.bill p y = (s.a + s.b) * (x - y) ^ 2 +
      2 * (s.a + s.b) * (y - s.target p) * (x - y) := by
  have ht : s.target p * (2 * (s.a + s.b)) = 2 * s.b * s.demand + p * (1 - s.capture) :=
    div_mul_cancel₀ _ s.denom_pos.ne'
  unfold bill cost flow
  linear_combination (x - y) * ht

private theorem bound_term_nonneg (hx : x ∈ s.menu) :
    0 ≤ (s.response p - s.target p) * (x - s.response p) := by
  rcases le_total (s.target p) s.lower with h | h
  · rw [response, max_eq_left ((min_le_right _ _).trans h)]
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.1)
  · rcases le_total s.upper (s.target p) with hu | hu
    · rw [response, min_eq_left hu, max_eq_right (hx.1.trans hx.2)]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) (sub_nonpos.mpr hx.2)
    · rw [response, min_eq_right hu, max_eq_right h, sub_self, zero_mul]

theorem bill_gap_ge (hx : x ∈ s.menu) :
    (s.a + s.b) * (x - s.response p) ^ 2 ≤ s.bill p x - s.bill p (s.response p) := by
  rw [bill_gap, mul_assoc (2 * _)]
  exact le_add_of_nonneg_right (mul_nonneg s.denom_pos.le (s.bound_term_nonneg p x hx))

private theorem eq_of_gap {x y : ℝ} (h : (s.a + s.b) * (x - y) ^ 2 ≤ 0) : x = y := by
  by_contra hne
  exact (mul_pos (add_pos s.a_pos s.b_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).not_ge h

/-- Every privately optimal source mix has the stated pumping volume, including at ties
between the unconstrained target and an equipment limit. -/
theorem mem_maximizers_iff (h : s.lower ≤ s.upper) :
    x ∈ maximizers (Preference.ofUtility fun y ↦ -s.bill p y) s.menu ↔ x = s.response p := by
  rw [mem_maximizers_ofUtility]
  constructor
  · rintro ⟨hx, hm⟩
    have he : -s.bill p (s.response p) ≤ -s.bill p x := hm (s.response_mem p h)
    exact s.eq_of_gap ((s.bill_gap_ge p x hx).trans (sub_nonpos.mpr (neg_le_neg_iff.mp he)))
  · rintro rfl
    refine ⟨s.response_mem p h, fun y hy ↦ neg_le_neg ?_⟩
    exact sub_nonneg.mp ((mul_nonneg (add_pos s.a_pos s.b_pos).le
      (sq_nonneg _)).trans (s.bill_gap_ge p y hy))

/-- Pumping needed to hit the floor exactly when capture is strictly below one. -/
def required : ℝ := (f + s.demand - s.inflow) / (1 - s.capture)

private theorem capture_lt (hu : f ≤ s.flow s.upper) (hl : s.flow s.lower < f) :
    s.capture < 1 := by
  refine lt_of_le_of_ne s.capture_mem.2 fun he ↦ ?_
  unfold flow at hu hl
  rw [he] at hu hl
  linarith

private theorem le_flow_iff (hc : s.capture < 1) :
    f ≤ s.flow x ↔ s.required f ≤ x := by
  rw [required, div_le_iff₀ (sub_pos.mpr hc)]
  unfold flow
  constructor <;> intro h <;> linarith

/-- Least nonnegative price per unit of depletion for an attainable floor. If even the
lowest pumping level suffices, no price is needed. This branch covers full capture. -/
def fee : ℝ :=
  if f ≤ s.flow s.lower then 0
  else max 0 ((s.required f * (2 * (s.a + s.b)) - 2 * s.b * s.demand) / (1 - s.capture))

theorem fee_nonneg : 0 ≤ s.fee f := by
  unfold fee
  split
  · exact le_rfl
  · exact le_max_left _ _

/-- An exact price test across all feasible river floors, including the maximum. -/
theorem meets_floor_iff (hu : f ≤ s.flow s.upper) (hp : 0 ≤ p) :
    f ≤ s.flow (s.response p) ↔ s.fee f ≤ p := by
  unfold fee
  split
  · rename_i hl
    exact iff_of_true (hl.trans (s.flow_mono (le_max_left _ _))) hp
  · rename_i hl
    have hc := s.capture_lt f hu (lt_of_not_ge hl)
    have hr := (s.le_flow_iff f s.upper hc).mp hu
    have hn := mt (s.le_flow_iff f s.lower hc).mpr hl
    rw [s.le_flow_iff f _ hc, response, le_max_iff, or_iff_right hn, le_min_iff,
      and_iff_right hr, target, le_div_iff₀ s.denom_pos, max_le_iff, and_iff_right hp,
      div_le_iff₀ (sub_pos.mpr hc)]
    exact sub_le_iff_le_add'.symm

/-- A strictly positive implementing charge leaves exactly the required flow. -/
theorem fee_mul_slack (hu : f ≤ s.flow s.upper) :
    s.fee f * (s.flow (s.response (s.fee f)) - f) = 0 := by
  rcases (s.fee_nonneg f).eq_or_lt with h | h
  · rw [← h, zero_mul]
  have hl : ¬ f ≤ s.flow s.lower := by
    intro he
    simp [fee, he] at h
  have hc := s.capture_lt f hu (lt_of_not_ge hl)
  have hr := (s.le_flow_iff f s.upper hc).mp hu
  have hn := lt_of_not_ge (mt (s.le_flow_iff f s.lower hc).mpr hl)
  have ht : s.target (s.fee f) = s.required f := by
    unfold fee at h ⊢
    rw [ite_eq_right hl, lt_max_iff, or_iff_right (lt_irrefl _)] at h
    rw [ite_eq_right hl, max_eq_right h.le, target, div_mul_cancel₀ _ (sub_pos.mpr hc).ne',
      add_sub_cancel, mul_div_cancel_right₀ _ s.denom_pos.ne']
  rw [response, ht, min_eq_right hr, max_eq_right hn.le]
  have he : s.required f * (1 - s.capture) = f + s.demand - s.inflow :=
    div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
  have he' : s.flow (s.required f) = f := by unfold flow; linarith
  rw [he', sub_self, mul_zero]

/-- Price revenue is a transfer. A competitor that leaves extra flow incurs at least
the curvature loss plus the value of its excess flow at the implementing charge. -/
theorem cost_gap_ge (hu : f ≤ s.flow s.upper) (hx : x ∈ s.menu) :
    (s.a + s.b) * (x - s.response (s.fee f)) ^ 2 + s.fee f * (s.flow x - f) ≤
      s.cost x - s.cost (s.response (s.fee f)) := by
  have h := s.bill_gap_ge (s.fee f) x hx
  unfold bill at h
  linarith [s.fee_mul_slack f hu]

/-- The least sufficient charge implements the unique minimum of real resource cost.
Feasibility is explicit because `IsMinOn` alone does not require membership. -/
theorem feasible_and_isMinOn_iff (hne : (s.feasible f).Nonempty) :
    x ∈ s.feasible f ∧ IsMinOn s.cost (s.feasible f) x ↔ x = s.response (s.fee f) := by
  obtain ⟨hl, hu⟩ := (s.feasible_nonempty_iff f).mp hne
  have hmem : s.response (s.fee f) ∈ s.feasible f :=
    ⟨s.response_mem _ hl, (s.meets_floor_iff _ f hu (s.fee_nonneg f)).mpr le_rfl⟩
  have gap (y : ℝ) (hy : y ∈ s.feasible f) :
      (s.a + s.b) * (y - s.response (s.fee f)) ^ 2 ≤
        s.cost y - s.cost (s.response (s.fee f)) :=
    (le_add_of_nonneg_right (mul_nonneg (s.fee_nonneg f) (sub_nonneg.mpr hy.2))).trans
      (s.cost_gap_ge f y hu hy.1)
  constructor
  · rintro ⟨hx, hm⟩
    exact s.eq_of_gap ((gap x hx).trans (sub_nonpos.mpr (hm hmem)))
  · rintro rfl
    exact ⟨hmem, fun y hy ↦ sub_nonneg.mp
      ((mul_nonneg (add_pos s.a_pos s.b_pos).le (sq_nonneg _)).trans (gap y hy))⟩

/-- Price a finite change in the flow requirement without differentiating the value
function. The charges at the two endpoints bound the cost change, even at a kink. -/
theorem cost_change_bounds {g : ℝ}
    (hf : (s.feasible f).Nonempty) (hg : (s.feasible g).Nonempty) :
    s.fee f * (g - f) ≤ s.cost (s.response (s.fee g)) - s.cost (s.response (s.fee f)) ∧
    s.cost (s.response (s.fee g)) - s.cost (s.response (s.fee f)) ≤ s.fee g * (g - f) := by
  have bound {u v : ℝ} (hu : (s.feasible u).Nonempty) (hv : (s.feasible v).Nonempty) :
      s.fee u * (v - u) ≤ s.cost (s.response (s.fee v)) - s.cost (s.response (s.fee u)) := by
    have hx := ((s.feasible_and_isMinOn_iff v _ hv).mpr rfl).1
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hx.2 (le_refl u)) (s.fee_nonneg u)).trans
      ((le_add_of_nonneg_left (mul_nonneg (add_pos s.a_pos s.b_pos).le
        (sq_nonneg _))).trans (s.cost_gap_ge u _ ((s.feasible_nonempty_iff u).mp hu).2 hx.1))
  exact ⟨bound hf hg, by linarith [bound hg hf]⟩

end Basin

/-- Eight units are owed. A well can supply six, but half of its output depletes the river. -/
def district : Basin where
  demand := 8
  dam := 8
  well := 6
  inflow := 10
  capture := 1 / 2
  a := 3
  b := 1
  capture_mem := by norm_num
  a_pos := by norm_num
  b_pos := by norm_num

open Basin

/-- Unpriced pumping is two. A charge of sixteen saves just half a unit of river flow.
Leaving four downstream requires a charge of at least thirty-two. -/
theorem charge_threshold (p : ℝ) (hp : 0 ≤ p) :
    district.response 0 = 2 ∧ district.flow (district.response 0) = 3 ∧
    district.flow (district.response 16) = 7 / 2 ∧
    (4 ≤ district.flow (district.response p) ↔ 32 ≤ p) := by
  rw [district.meets_floor_iff p 4 (by norm_num [district, flow, upper]) hp]
  norm_num [district, response, lower, upper, target, flow, fee, required]

/-- Four units from each source uniquely minimize resource cost. The extra cost is
sixteen, while the least implementing charge is thirty-two per unit of depletion. -/
theorem four_unit_floor (x : ℝ) :
    (x ∈ district.feasible 4 ∧ IsMinOn district.cost (district.feasible 4) x ↔ x = 4) ∧
      district.cost 4 - district.cost 2 = 16 := by
  have hf : (district.feasible 4).Nonempty := by
    rw [feasible_nonempty_iff]
    norm_num [district, flow, lower, upper]
  rw [district.feasible_and_isMinOn_iff 4 x hf]
  norm_num [district, response, lower, upper, target, fee, required, flow, cost]

/-- At half capture the well limit makes five the largest attainable floor. At full
capture even a floor of three is impossible, regardless of the charge. -/
theorem capture_limits (f : ℝ) :
    ((district.feasible f).Nonempty ↔ f ≤ 5) ∧
    ¬ ({ district with capture := 1, capture_mem := by norm_num }.feasible 3).Nonempty := by
  rw [feasible_nonempty_iff, feasible_nonempty_iff]
  norm_num [district, lower, upper, flow]

end MathEconLib.Examples.Water.RiverFlow
