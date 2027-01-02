/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Public investment against uncertain flood damage

A planner chooses a continuous protection height before observing flood depth and
damage severity. Raising the barrier costs `p * x + k * x ^ 2`. Residual damage is
quadratic in overtopping depth. Depth and severity can be dependent under the
finite scenario law. The model assumes fixed exposure and no damage below the crest.

The tradeoff follows D. van Dantzig (1956), *Economic Decision Problems for Flood
Prevention*, Econometrica 24, 276–287. This static specification abstracts from
replacement timing and changes in the flood law.

`isMinOn_iff` prices a marginal increase against expected avoided damage, including
at the endpoints. `cost_gap` quantifies the penalty for choosing a different height.
-/

@[expose] public section

namespace MathEconLib.Welfare.FloodProtection

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (d : FinDist Ω) (depth severity : Ω → ℝ) (p k : ℝ)

/-- Construction expenditure plus expected damage from water above the crest. -/
noncomputable def cost (x : ℝ) : ℝ :=
  p * x + k * x ^ 2 + d.expect (fun ω => severity ω * max (depth ω - x) 0 ^ 2)

/-- Marginal construction cost less expected marginal damage avoided. -/
noncomputable def marginalCost (x : ℝ) : ℝ :=
  p + 2 * k * x - d.expect (fun ω => 2 * severity ω * max (depth ω - x) 0)

private theorem continuous_marginalCost : Continuous (marginalCost d depth severity p k) := by
  unfold marginalCost
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  refine (continuous_const.add (continuous_const.mul continuous_id)).sub ?_
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_const.mul
    ((continuous_const.sub continuous_id).max continuous_const))

private theorem damage_bound (h x y a : ℝ) (ha : 0 ≤ a) :
    (y - x) * (2 * a * max (h - x) 0) ≥
      a * max (h - x) 0 ^ 2 - a * max (h - y) 0 ^ 2 := by
  rcases le_total h x with hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx)]
    simpa using mul_nonneg ha (sq_nonneg (max (h - y) 0))
  rw [max_eq_left (sub_nonneg.mpr hx)]
  have ht : 0 ≤ max (h - y) 0 - (h - y) := sub_nonneg.mpr (le_max_left _ _)
  have hs := mul_nonneg ha (sq_nonneg (max (h - y) 0 - (h - x)))
  have hr := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hx)) ht
  linarith only [hs, hr]

variable {d depth severity p k} {B x y : ℝ}

/-- A quadratic lower bound on the cost of any deviation, even from a nonoptimal height. -/
theorem cost_lower_bound (ha : ∀ ω, 0 ≤ severity ω) :
    cost d depth severity p k x + marginalCost d depth severity p k x * (y - x) +
      k * (y - x) ^ 2 ≤ cost d depth severity p k y := by
  have he := d.expect_mono _ _ fun ω => damage_bound (depth ω) x y (severity ω) (ha ω)
  rw [FinDist.expect_sub] at he
  have hm := d.expect_smul (y - x) (fun ω => 2 * severity ω * max (depth ω - x) 0)
  simp only [smul_eq_mul] at hm
  have hle := he.trans_eq hm
  unfold cost marginalCost
  linarith only [hle]

private theorem exists_sign (hB : 0 ≤ B) :
    ∃ z ∈ Set.Icc 0 B, (z < B → 0 ≤ marginalCost d depth severity p k z) ∧
      (0 < z → marginalCost d depth severity p k z ≤ 0) := by
  let m := marginalCost d depth severity p k
  by_cases h0 : 0 ≤ m 0
  · exact ⟨0, ⟨le_rfl, hB⟩, fun _ => h0, fun h => (lt_irrefl _ h).elim⟩
  by_cases h1 : m B ≤ 0
  · exact ⟨B, ⟨hB, le_rfl⟩, fun h => (lt_irrefl _ h).elim, fun _ => h1⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hB
    (continuous_marginalCost d depth severity p k).continuousOn
    (show (0 : ℝ) ∈ Set.Icc (m 0) (m B) from ⟨(not_le.mp h0).le, (not_le.mp h1).le⟩)
  exact ⟨z, hz, fun _ => he.ge, fun _ => he.le⟩

private theorem gap_of_sign (ha : ∀ ω, 0 ≤ severity ω)
    (hs : (x < B → 0 ≤ marginalCost d depth severity p k x) ∧
      (0 < x → marginalCost d depth severity p k x ≤ 0)) (hy : y ∈ Set.Icc 0 B) :
    cost d depth severity p k x + k * (y - x) ^ 2 ≤ cost d depth severity p k y := by
  have hm : 0 ≤ marginalCost d depth severity p k x * (y - x) := by
    rcases lt_trichotomy x y with h | rfl | h
    · exact mul_nonneg (hs.1 (h.trans_le hy.2)) (sub_nonneg.mpr h.le)
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos (hs.2 (hy.1.trans_lt h)) (sub_nonpos.mpr h.le)
  exact (add_le_add (le_add_of_nonneg_right hm) le_rfl).trans (cost_lower_bound ha)

private theorem eq_of_gap (hk : 0 < k) {u v : ℝ}
    (hg : u + k * (y - x) ^ 2 ≤ v) (hv : v ≤ u) : y = x := by
  by_contra h
  exact (not_lt_of_ge (hg.trans hv))
    (lt_add_of_pos_right _ (mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr h))))

/-- A feasible height is optimal exactly when neither feasible direction lowers
total cost at the margin. At zero only the expansion test applies, at a positive cap only
the reduction test applies, and a zero cap makes both tests vacuous. -/
theorem isMinOn_iff (ha : ∀ ω, 0 ≤ severity ω) (hk : 0 < k) (hx : x ∈ Set.Icc 0 B) :
    IsMinOn (cost d depth severity p k) (Set.Icc 0 B) x ↔
      (x < B → 0 ≤ marginalCost d depth severity p k x) ∧
      (0 < x → marginalCost d depth severity p k x ≤ 0) := by
  constructor
  · intro hopt
    obtain ⟨z, hz, hs⟩ := exists_sign (d := d) (depth := depth) (severity := severity)
      (p := p) (k := k) (hx.1.trans hx.2)
    have he := eq_of_gap hk (gap_of_sign ha hs hx) (_root_.isMinOn_iff.mp hopt z hz)
    exact he.symm ▸ hs
  · intro hs
    exact _root_.isMinOn_iff.mpr fun y hy =>
      (le_add_of_nonneg_right (mul_nonneg hk.le (sq_nonneg _))).trans (gap_of_sign ha hs hy)

/-- The excess cost of any feasible alternative is at least construction
curvature times squared distance from the optimal height. -/
theorem cost_gap (ha : ∀ ω, 0 ≤ severity ω) (hk : 0 < k) (hx : x ∈ Set.Icc 0 B)
    (hopt : IsMinOn (cost d depth severity p k) (Set.Icc 0 B) x) (hy : y ∈ Set.Icc 0 B) :
    cost d depth severity p k x + k * (y - x) ^ 2 ≤ cost d depth severity p k y :=
  gap_of_sign ha ((isMinOn_iff ha hk hx).mp hopt) hy

/-- Positive construction curvature gives a unique feasible optimum even if
all scenarios have zero damage or the linear price includes a subsidy. -/
theorem existsUnique_optimal (d : FinDist Ω) (depth : Ω → ℝ) (p : ℝ)
    (ha : ∀ ω, 0 ≤ severity ω) (hk : 0 < k) (hB : 0 ≤ B) :
    ∃! x, x ∈ Set.Icc 0 B ∧ IsMinOn (cost d depth severity p k) (Set.Icc 0 B) x := by
  obtain ⟨x, hx, hs⟩ := exists_sign (d := d) (depth := depth) (severity := severity)
    (p := p) (k := k) hB
  exact ⟨x, ⟨hx, (isMinOn_iff ha hk hx).mpr hs⟩, fun y hy =>
    eq_of_gap hk (gap_of_sign ha hs hy.1) (_root_.isMinOn_iff.mp hy.2 x hx)⟩

/-- A higher unit price cannot increase optimal height. The price change also
bounds the height reduction, including transitions to or from a binding cap. -/
theorem price_sensitivity {q : ℝ} (ha : ∀ ω, 0 ≤ severity ω) (hk : 0 < k)
    (hpq : p ≤ q) (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B)
    (hxopt : IsMinOn (cost d depth severity p k) (Set.Icc 0 B) x)
    (hyopt : IsMinOn (cost d depth severity q k) (Set.Icc 0 B) y) :
    y ≤ x ∧ 2 * k * (x - y) ≤ q - p := by
  have hg : 2 * k * (x - y) ^ 2 ≤ (q - p) * (x - y) := by
    have h₁ := cost_gap ha hk hx hxopt hy
    have h₂ := cost_gap ha hk hy hyopt hx
    unfold cost at h₁ h₂
    linarith only [h₁, h₂]
  rcases lt_trichotomy y x with h | rfl | h
  · rw [sq, ← mul_assoc] at hg
    exact ⟨h.le, le_of_mul_le_mul_right hg (sub_pos.mpr h)⟩
  · exact ⟨le_rfl, by simpa using sub_nonneg.mpr hpq⟩
  · have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpq) (sub_nonpos.mpr h.le)
    exact ((not_lt_of_ge (hg.trans hn))
      (mul_pos (mul_pos zero_lt_two hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)))).elim

/-- Given any feasible reference height, the optimum lies strictly above it
exactly when there is room to expand and marginal avoided damage exceeds marginal
construction cost there. This tests a revised flood law at an existing design
without first computing the new optimum. -/
theorem lt_optimal_iff (ha : ∀ ω, 0 ≤ severity ω) (hk : 0 < k)
    (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B)
    (hyopt : IsMinOn (cost d depth severity p k) (Set.Icc 0 B) y) :
    x < y ↔ x < B ∧ marginalCost d depth severity p k x < 0 := by
  have h₁ := cost_lower_bound (d := d) (depth := depth) (p := p) (k := k) (x := x) (y := y) ha
  have h₂ := cost_gap ha hk hy hyopt hx
  have hm : marginalCost d depth severity p k x * (y - x) + 2 * k * (y - x) ^ 2 ≤ 0 := by
    linarith only [h₁, h₂]
  constructor
  · intro h
    refine ⟨h.trans_le hy.2, lt_of_not_ge fun hn => ?_⟩
    exact (not_lt_of_ge hm) (add_pos_of_nonneg_of_pos
      (mul_nonneg hn (sub_nonneg.mpr h.le))
      (mul_pos (mul_pos zero_lt_two hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne'))))
  · rintro ⟨hb, hn⟩
    rcases lt_trichotomy x y with h | rfl | h
    · exact h
    · exact (hn.not_ge (((isMinOn_iff ha hk hy).mp hyopt).1 hb)).elim
    · exact ((not_lt_of_ge hm) (add_pos_of_pos_of_nonneg
        (mul_pos_of_neg_of_neg hn (sub_neg.mpr h))
        (mul_nonneg (mul_pos zero_lt_two hk).le (sq_nonneg _)))).elim

end MathEconLib.Welfare.FloodProtection
