/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum utilities and the value of connecting heat cascades

Each band records demand minus available heat, ordered from high to low
temperature. Residual heat can pass freely down the cascade, never up.
The engineer supplies temperature intervals adjusted for approach temperatures.
This idealized pinch analysis models energy targets, without network sizing.
-/

@[expose] public section

namespace MathEconLibExamples.HeatCascade

/-- External heat enters at the top. Cooling removes the final residual.
Each intermediate residual must be nonnegative. -/
def Feasible : List ℝ → ℝ → ℝ → Prop
  | [], h, c => 0 ≤ h ∧ c = h
  | d :: ds, h, c => 0 ≤ h ∧ Feasible ds (h - d) c

/-- Minimum external heating requirement. -/
noncomputable def hot : List ℝ → ℝ
  | [] => 0
  | d :: ds => max 0 (d + hot ds)

/-- Minimum external cooling requirement. -/
noncomputable def cold (ds : List ℝ) : ℝ := hot ds - ds.sum

theorem hot_nonneg (ds : List ℝ) : 0 ≤ hot ds := by
  cases ds with
  | nil => exact le_rfl
  | cons d ds => exact le_max_left _ _

/-- Exact feasibility, including all intermediate temperature constraints. -/
theorem feasible_iff (ds : List ℝ) (h c : ℝ) :
    Feasible ds h c ↔ hot ds ≤ h ∧ c = h - ds.sum := by
  induction ds generalizing h with
  | nil => simp [Feasible, hot]
  | cons d ds ih =>
    rw [Feasible, ih, hot, max_le_iff, List.sum_cons]
    constructor
    · rintro ⟨h₀, h₁, h₂⟩
      exact ⟨⟨h₀, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h₀, h₁⟩, h₂⟩
      exact ⟨h₀, by linarith, by linarith⟩

/-- One operation attains both minima. -/
theorem minimum (ds : List ℝ) :
    Feasible ds (hot ds) (cold ds) ∧
      ∀ h c, Feasible ds h c → hot ds ≤ h ∧ cold ds ≤ c := by
  refine ⟨(feasible_iff ..).mpr ⟨le_rfl, rfl⟩, ?_⟩
  intro h c hf
  obtain ⟨hh, rfl⟩ := (feasible_iff ..).mp hf
  exact ⟨hh, sub_le_sub hh le_rfl⟩

/-- Joining adjacent temperature ranges preserves the stricter of the
upstream heat target and the downstream target adjusted for net demand. -/
theorem hot_append (u v : List ℝ) :
    hot (u ++ v) = max (hot u) (u.sum + hot v) := by
  induction u with
  | nil => simp [hot, max_eq_right (hot_nonneg v)]
  | cons d u ih =>
    rw [List.cons_append, hot, ih, hot, List.sum_cons, add_max, max_assoc, add_assoc]

/-- A prefix attains the heating target, certifying a zero residual there. -/
theorem pinch (ds : List ℝ) :
    IsGreatest {r | ∃ u v : List ℝ, ds = u ++ v ∧ r = u.sum} (hot ds) := by
  constructor
  · induction ds with
    | nil => exact ⟨[], [], rfl, rfl⟩
    | cons d ds ih =>
      obtain ⟨u, v, he, hu⟩ := ih
      rcases le_total 0 (d + hot ds) with h | h
      · refine ⟨d :: u, v, by simp [← he], ?_⟩
        rw [hot, max_eq_right h, List.sum_cons, hu]
      · exact ⟨[], d :: ds, rfl, by rw [hot, max_eq_left h, List.sum_nil]⟩
  · rintro _ ⟨u, v, rfl, rfl⟩
    rw [hot_append]
    exact le_max_of_le_right (le_add_of_nonneg_right (hot_nonneg v))

theorem cold_nonneg (ds : List ℝ) : 0 ≤ cold ds := by
  exact sub_nonneg.mpr ((pinch ds).2 (show ds.sum ∈ _ from
    ⟨ds, [], (List.append_nil ds).symm, rfl⟩))

/-- Connecting the ranges displaces the same amount of both utilities. -/
theorem savings (u v : List ℝ) :
    hot u + hot v - hot (u ++ v) = min (cold u) (hot v) ∧
    cold u + cold v - cold (u ++ v) = min (cold u) (hot v) := by
  unfold cold
  rw [hot_append, List.sum_append]
  rcases le_total (hot u) (u.sum + hot v) with h | h
  · rw [max_eq_right h, min_eq_left (by linarith : hot u - u.sum ≤ hot v)]
    constructor <;> linarith
  · rw [max_eq_left h, min_eq_right (by linarith : hot v ≤ hot u - u.sum)]
    constructor <;> linarith

/-- Operating bill at the simultaneous utility minima. -/
noncomputable def bill (p q : ℝ) (ds : List ℝ) : ℝ := p * hot ds + q * cold ds

/-- Nonnegative utility prices make the target bill optimal. -/
theorem bill_le {ds : List ℝ} {h c p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : Feasible ds h c) : bill p q ds ≤ p * h + q * c := by
  obtain ⟨hh, hc⟩ := (minimum ds).2 h c hf
  exact add_le_add (mul_le_mul_of_nonneg_left hh hp) (mul_le_mul_of_nonneg_left hc hq)

/-- Exact break-even test for an unrestricted, lossless connection. -/
theorem profitable_iff (u v : List ℝ) (p q fee : ℝ) :
    bill p q (u ++ v) + fee < bill p q u + bill p q v ↔
      fee < (p + q) * min (cold u) (hot v) := by
  obtain ⟨h, c⟩ := savings u v
  have e := congrArg (p * ·) h
  have f := congrArg (q * ·) c
  unfold bill
  constructor <;> intro hlt <;> linarith

/-- The two sections have zero net demand together, yet require external
heat at the top. Joining saves three units of each utility. -/
example : hot [4, -3, 5, -6] = 6 ∧ cold [4, -3, 5, -6] = 6 ∧
    bill 2 1 [4, -3] + bill 2 1 [5, -6] - bill 2 1 [4, -3, 5, -6] = 9 := by
  norm_num [bill, cold, hot, max_def]

end MathEconLibExamples.HeatCascade
