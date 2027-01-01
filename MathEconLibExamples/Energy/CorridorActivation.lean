/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The activation cost of a saturated corridor

A transport certificate supplies two nonnegative deficit maxima: `U` for
unaffected cuts and `M` for cuts relieved by one directed capacity expansion.
An expansion `x ∈ [0, X]` and deliverable reserve `r` are sufficient exactly
when `r ≥ U` and `r ≥ M - x`. Reserve is a stipulated common one-for-one
shortage offset; this module does not assert that arbitrary geographic reserve
siting has this property.

Reserve costs `p` per unit, expansion costs `c` per unit and a fixed fee `F`
is charged only when expansion is positive. The exact optimal cost is
`p * max U M - max 0 ((p - c) * min X (max 0 (M - U)) - F)`.
This discontinuous activation model is distinct from a divisible linear
project LP. The attaining choice uses the native constrained-program API.

Inspired by the EnergyLib MOL-E009 cutoff certificate, source-only candidate
[8d83b53b](https://github.com/Svyable/EnergyLib/commit/8d83b53b9835db47dd7500b3064e00c12bcfefaa).
This is a mathematical transfer of its supplied cut maxima, not an imported
cross-library proof or claim of compiled dependency. Credit to Alexis Akira
Toda for the native constrained-program interface. No novelty or empirical
grid-safety claim.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Energy.CorridorActivation

open MathEconLib.Optimization

/-- Required reserve before any upgrade. -/
def baseline (U M : ℝ) : ℝ := max U M

/-- Largest useful expansion, clipped to the project limit. -/
def useful (U M X : ℝ) : ℝ := min X (max 0 (M - U))

/-- Resource spending: reserve, variable expansion and a one-time activation fee. -/
def cost (p c F : ℝ) (z : ℝ × ℝ) : ℝ :=
  p * z.2 + c * z.1 + if z.1 = 0 then 0 else F

/-- Maximize negative spending over physically certified reserve/expansion choices. -/
def program (U M X p c F : ℝ) : ConstrainedProgram (ℝ × ℝ) (Fin 4) Empty where
  objective := fun z ↦ -cost p c F z
  ineq := fun i z ↦
    if i = 0 then z.1 else if i = 1 then X - z.1 else
      if i = 2 then z.2 - U else z.2 - (M - z.1)
  eq := fun i _ ↦ nomatch i

theorem mem_feasible_iff (U M X p c F : ℝ) (z : ℝ × ℝ) :
    z ∈ (program U M X p c F).feasible ↔
      0 ≤ z.1 ∧ z.1 ≤ X ∧ U ≤ z.2 ∧ M - z.1 ≤ z.2 := by
  constructor
  · intro h
    have h0 := h.1 0
    have h1 := h.1 1
    have h2 := h.1 2
    have h3 := h.1 3
    norm_num [program] at h0 h1 h2 h3
    exact ⟨h0, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, fun i ↦ nomatch i⟩
    intro i
    fin_cases i <;> norm_num [program] <;> linarith

/-- Exact value of the improvement, with the option not to activate. -/
def saving (U M X p c F : ℝ) : ℝ :=
  max 0 ((p - c) * useful U M X - F)

def minimumCost (U M X p c F : ℝ) : ℝ :=
  p * baseline U M - saving U M X p c F

/-- At a strict gain buy the useful capacity; on a tie choose no activation. -/
def selected (U M X p c F : ℝ) : ℝ × ℝ :=
  if F < (p - c) * useful U M X then
    (useful U M X, baseline U M - useful U M X)
  else (0, baseline U M)

/-- The physical two-cut certificate bounds the possible reduction,
without needing to re-prove a graph max-flow theorem. -/
theorem reduction_bounds {U M X p c F : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ (program U M X p c F).feasible) :
    baseline U M - z.2 ≤ z.1 ∧ baseline U M - z.2 ≤ useful U M X := by
  obtain ⟨hx, hX, hU, hM⟩ := (mem_feasible_iff U M X p c F z).mp hz
  have hQ : baseline U M ≤ z.2 + z.1 :=
    max_le (by linarith) (by linarith)
  have hb : baseline U M - z.2 ≤ z.1 := by linarith
  refine ⟨hb, le_min (hb.trans hX) ?_⟩
  unfold baseline
  rcases le_total M U with h | h
  · rw [max_eq_left h]
    exact (sub_nonpos.mpr hU).trans (le_max_left _ _)
  · rw [max_eq_right h]
    exact (sub_le_sub_left hU M).trans (le_max_right _ _)

/-- Every feasible resource plan costs at least the closed form. -/
theorem minimum_lower {U M X p c F : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hF : 0 ≤ F)
    {z : ℝ × ℝ} (hz : z ∈ (program U M X p c F).feasible) :
    minimumCost U M X p c F ≤ cost p c F z := by
  have hx := ((mem_feasible_iff U M X p c F z).mp hz).1
  obtain ⟨hrx, hrH⟩ := reduction_bounds hz
  have hs : 0 ≤ saving U M X p c F := le_max_left _ _
  by_cases hz0 : z.1 = 0
  · have hQ : baseline U M ≤ z.2 := by linarith
    have hpay := mul_le_mul_of_nonneg_left hQ hp
    unfold minimumCost cost
    rw [ite_eq_left hz0, hz0, mul_zero, add_zero, add_zero]
    linarith
  · unfold minimumCost cost
    rw [ite_eq_right hz0]
    by_cases hpc : p ≤ c
    · have hr := mul_le_mul_of_nonneg_left hrx hp
      have hcx := mul_le_mul_of_nonneg_right hpc hx
      nlinarith only [hr, hcx, hF, hs]
    · have hdiff : 0 ≤ p - c := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hpc))
      have hH := mul_le_mul_of_nonneg_left hrH hdiff
      have hcx := mul_le_mul_of_nonneg_left hrx hc
      have hsave : (p - c) * useful U M X - F ≤ saving U M X p c F :=
        le_max_right _ _
      nlinarith only [hH, hcx, hsave]

theorem useful_nonneg (U M : ℝ) {X : ℝ} (hX : 0 ≤ X) : 0 ≤ useful U M X :=
  le_min hX (le_max_left _ _)

/-- Both the zero-expansion plan and the saturation plan satisfy the constraints.
Their costs alone determine the global optimum. -/
theorem selected_feasible {U M X p c F : ℝ} (hX : 0 ≤ X) :
    selected U M X p c F ∈ (program U M X p c F).feasible := by
  apply (mem_feasible_iff U M X p c F _).mpr
  by_cases h : F < (p - c) * useful U M X
  · rw [selected, ite_eq_left h]
    refine ⟨useful_nonneg U M hX, min_le_left _ _, ?_, ?_⟩
    · change U ≤ baseline U M - useful U M X
      have hu : useful U M X ≤ max 0 (M - U) := min_le_right X _
      unfold baseline
      rcases le_total M U with h' | h'
      · rw [max_eq_left h']
        rw [max_eq_left (sub_nonpos.mpr h')] at hu
        linarith
      · rw [max_eq_right h']
        rw [max_eq_right (sub_nonneg.mpr h')] at hu
        linarith
    · change M - useful U M X ≤ baseline U M - useful U M X
      exact sub_le_sub_right (le_max_right _ _) _
  · rw [selected, ite_eq_right h]
    exact ⟨le_rfl, hX, le_max_left _ _, by simp [baseline]⟩

theorem selected_cost {U M X p c F : ℝ} (hF : 0 ≤ F) :
    cost p c F (selected U M X p c F) = minimumCost U M X p c F := by
  by_cases h : F < (p - c) * useful U M X
  · have hp : 0 < (p - c) * useful U M X - F := sub_pos.mpr h
    have hne : useful U M X ≠ 0 := by
      intro he
      rw [he, mul_zero] at h
      linarith
    rw [selected, ite_eq_left h]
    unfold cost minimumCost saving
    simp only [ite_eq_right hne, max_eq_right hp.le]
    ring
  · have hnonpos : (p - c) * useful U M X - F ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
    rw [selected, ite_eq_right h]
    simp [cost, minimumCost, saving, max_eq_left hnonpos]

/-- An explicit feasible native constrained-program maximizer. -/
theorem selected_solution {U M X p c F : ℝ}
    (hX : 0 ≤ X) (hp : 0 ≤ p) (hc : 0 ≤ c) (hF : 0 ≤ F) :
    selected U M X p c F ∈ (program U M X p c F).solutions := by
  apply (ConstrainedProgram.mem_solutions_iff _).mpr
  refine ⟨selected_feasible hX, ?_⟩
  intro z hz
  change -cost p c F z ≤ -cost p c F (selected U M X p c F)
  rw [selected_cost hF]
  exact neg_le_neg (minimum_lower hp hc hF hz)

/-- Exact affordability, including nonconvex activation cost. -/
theorem budget_iff {U M X p c F : ℝ} (B : ℝ)
    (hX : 0 ≤ X) (hp : 0 ≤ p) (hc : 0 ≤ c) (hF : 0 ≤ F) :
    (∃ z ∈ (program U M X p c F).feasible, cost p c F z ≤ B) ↔
      minimumCost U M X p c F ≤ B := by
  constructor
  · rintro ⟨z, hz, hb⟩
    exact (minimum_lower hp hc hF hz).trans hb
  · intro hb
    exact ⟨selected U M X p c F, selected_feasible hX, (selected_cost hF).trans_le hb⟩

/-- A strict monetary improvement is possible exactly when the avoided
reserve bill, net of marginal expansion spending, exceeds the fixed fee. -/
theorem strict_upgrade_iff {U M X p c F : ℝ}
    (hX : 0 ≤ X) (hp : 0 ≤ p) (hc : 0 ≤ c) (hF : 0 ≤ F) :
    (∃ z ∈ (program U M X p c F).feasible, cost p c F z < p * baseline U M) ↔
      F < (p - c) * useful U M X := by
  constructor
  · rintro ⟨z, hz, hb⟩
    have h := (minimum_lower hp hc hF hz).trans_lt hb
    unfold minimumCost saving at h
    by_contra! hn
    rw [max_eq_left (sub_nonpos.mpr hn), sub_zero] at h
    exact (lt_irrefl _ h)
  · intro h
    refine ⟨selected U M X p c F, selected_feasible hX, ?_⟩
    rw [selected_cost hF, minimumCost, saving, max_eq_right (sub_nonneg.mpr h.le)]
    linarith

end MathEconLib.Examples.Energy.CorridorActivation
