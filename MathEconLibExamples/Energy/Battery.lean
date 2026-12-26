/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A one-unit battery under Markov prices

A price taker chooses the next charge level. Quotes include all conversion costs per
stored unit. Holding is free and the regime law is independent of inventory and action.
Only the clipping result needs the bid to be no greater than the ask.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Battery

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

variable {S : Type*} [Fintype S] [DecidableEq S]
  (P : S → FinDist S) (bid ask : S → ℝ) (β : ℝ≥0) (v : Bool × S → ℝ) (s : S)

/-- True denotes full inventory. The action sets inventory for the next period. -/
def model : Model (Bool × S) Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward z a := if z.1 then (if a then 0 else bid z.2) else (if a then -ask z.2 else 0)
  row z a := (P z.2).map fun t ↦ (a, t)

/-- Discounted marginal value of taking a full battery into tomorrow. -/
def carry {ι : Type*} [Fintype ι] (row : FinDist ι) (b : ℝ≥0) (w : Bool × ι → ℝ) : ℝ :=
  (b : ℝ) * row.expect (fun t ↦ w (true, t) - w (false, t))

private theorem update (z : Bool × S) :
    bellman (model P bid ask) β v z =
      max (score (model P bid ask) β v z false) (score (model P bid ask) β v z true) := by
  apply le_antisymm
  · obtain ⟨a, _, ha⟩ := attained (model P bid ask) β v z
    rw [ha]
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (score_le_bellman _ _ _ _ (Finset.mem_univ _))
      (score_le_bellman _ _ _ _ (Finset.mem_univ _))

omit [DecidableEq S] in
private theorem carry_eq :
    carry (P s) β v = (β : ℝ) * (P s).expect (fun t ↦ v (true, t)) -
      (β : ℝ) * (P s).expect (fun t ↦ v (false, t)) := by
  unfold carry
  rw [← mul_sub, ← FinDist.expect_sub]

/-- Charging from empty attains the Bellman value exactly at or above the ask. -/
theorem charge_iff :
    score (model P bid ask) β v (false, s) true = bellman (model P bid ask) β v (false, s) ↔
      ask s ≤ carry (P s) β v := by
  rw [update, eq_comm, max_eq_right_iff, carry_eq]
  simp only [score, model, FinDist.expect_map, Function.comp_def, Bool.false_eq_true,
    ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- Discharging from full attains the Bellman value exactly at or below the bid. -/
theorem discharge_iff :
    score (model P bid ask) β v (true, s) false = bellman (model P bid ask) β v (true, s) ↔
      carry (P s) β v ≤ bid s := by
  rw [update, eq_comm, max_eq_left_iff, carry_eq]
  simp only [score, model, FinDist.expect_map, Function.comp_def, Bool.false_eq_true,
    ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- The marginal value of inventory after a Bellman update is clipped to the spread. -/
theorem clipped (h : bid s ≤ ask s) :
    bellman (model P bid ask) β v (true, s) - bellman (model P bid ask) β v (false, s) =
      min (ask s) (max (bid s) (carry (P s) β v)) := by
  rw [update, update, carry_eq]
  simp only [score, model, FinDist.expect_map, Function.comp_def, Bool.false_eq_true,
    ↓reduceIte, zero_add]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Stationary marginal inventory values satisfy the same clipped recursion. -/
theorem fixed_clipped (hβ : β < 1) (h : bid s ≤ ask s) :
    let V := valueFunction (model P bid ask) β hβ
    V (true, s) - V (false, s) = min (ask s) (max (bid s) (carry (P s) β V)) := by
  have he := clipped P bid ask β (valueFunction (model P bid ask) β hβ) s h
  rw [fixed] at he
  exact he

/-- A carry value of 50 lies strictly inside the spread. -/
example (d : FinDist Unit) :
    let w : Bool × Unit → ℝ := fun z ↦ if z.1 then 50 else 0
    40 < carry d 1 w ∧ carry d 1 w < 60 := by
  norm_num [carry, FinDist.expect_const]

/-- A carry value exactly at the ask permits charging. -/
example (d : FinDist Unit) (w : Bool × Unit → ℝ) (hw : carry d 1 w = 60) :
    let M := model (fun _ ↦ d) (fun _ ↦ 40) (fun _ ↦ 60)
    score M 1 w (false, ()) true = bellman M 1 w (false, ()) := by
  exact (charge_iff _ _ _ _ _ _).mpr hw.ge

end MathEconLibExamples.Battery
