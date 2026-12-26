/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.DrillingOrder
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Survey-guided sequential drilling with a depletion cost

The report updates the quality of a discovery. Conditional on any quality, the
same independent success probabilities apply, so failures convey no further
quality information. Success ends search and reveals quality. Development
uses one unit of scarce stock. The two continuation values are inputs in
present-value units. Search has a fixed order and no discount between wells.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SurveyDrilling

open MathEconLib.Probability MathEconLibExamples.DrillingOrder

variable {G Y : Type*} [Fintype G] [Fintype Y]

/-- Value relative to conserving the stock, allowing abandonment after discovery. -/
def discovery (net : G → ℝ) (full depleted : ℝ) (g : G) : ℝ :=
  max 0 (net g - (full - depleted))

omit [Fintype G] in
theorem extraction (net : G → ℝ) (full depleted : ℝ) (g : G) :
    full + discovery net full depleted g = max full (net g + depleted) := by
  unfold discovery
  rw [add_max]
  congr 1 <;> linarith

/-- Commit to at most n attempts along the failure path. -/
def plan (v : ℝ) : List Well → ℕ → ℝ
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: xs, n + 1 => drill v a (plan v xs n)

/-- Follow the exact option-adjusted profitability threshold at each well. -/
def attempts (v : ℝ) : List Well → ℕ
  | [] => 0
  | a :: xs =>
    if a.cost ≤ a.p * v + (1 - a.p) * value v xs then attempts v xs + 1 else 0

theorem optimal (v : ℝ) (xs : List Well) :
    plan v xs (attempts v xs) = value v xs ∧ ∀ n, plan v xs n ≤ value v xs := by
  induction xs with
  | nil => simp [plan, value]
  | cons a xs ih =>
    constructor
    · rw [attempts, value]
      split
      · rename_i h
        rw [plan, ih.1, max_eq_right]
        unfold drill
        linarith
      · rename_i h
        rw [plan, max_eq_left]
        unfold drill
        linarith
    · intro n
      cases n with
      | zero => exact le_max_left _ _
      | succ n => exact (drill_mono v a (ih.2 n)).trans (le_max_right _ _)

variable (d : FinDist Y) (Q : Y → FinDist G) (v : G → ℝ) (xs : List Well)

private theorem scale (k : ℝ) (f : Y → ℝ) :
    d.expect (fun y ↦ k * f y) = k * d.expect f := by
  rw [show (fun y ↦ k * f y) = k • f by ext; simp, d.expect_smul, smul_eq_mul]

private theorem plus (f g : Y → ℝ) :
    d.expect (fun y ↦ f y + g y) = d.expect f + d.expect g := d.expect_add f g

/-- For a fixed stopping plan, averaging over reports recovers the prior payoff. -/
theorem blind (n : ℕ) :
    d.expect (fun y ↦ plan ((Q y).expect v) xs n) =
      plan ((d.finMixture Q).expect v) xs n := by
  induction xs generalizing n with
  | nil => simp [plan, FinDist.expect_const]
  | cons a xs ih =>
    cases n with
    | zero => simp [plan, FinDist.expect_const]
    | succ n =>
      simp only [plan, drill]
      rw [plus, FinDist.expect_sub, scale, FinDist.expect_const, scale, ih,
        FinDist.expect_finMixture]

/-- Maximum fee before observing the survey. -/
def fee : ℝ :=
  d.expect (fun y ↦ value ((Q y).expect v) xs) - value ((d.finMixture Q).expect v) xs

theorem fee_nonneg : 0 ≤ fee d Q v xs := by
  let n := attempts ((d.finMixture Q).expect v) xs
  have h := d.expect_mono (fun y ↦ plan ((Q y).expect v) xs n)
    (fun y ↦ value ((Q y).expect v) xs) (fun y ↦ (optimal _ xs).2 n)
  rw [blind, show plan ((d.finMixture Q).expect v) xs n = _ from (optimal _ xs).1] at h
  exact sub_nonneg.mpr h

/-- One contingent plan beats every blind stopping plan exactly up to the fee. -/
theorem affordable (price : ℝ) :
    (∃ policy : Y → ℕ, ∀ n, plan ((d.finMixture Q).expect v) xs n + price ≤
      d.expect (fun y ↦ plan ((Q y).expect v) xs (policy y))) ↔ price ≤ fee d Q v xs := by
  unfold fee
  constructor
  · rintro ⟨policy, h⟩
    have hb := h (attempts ((d.finMixture Q).expect v) xs)
    rw [(optimal _ xs).1] at hb
    have hu := d.expect_mono (fun y ↦ plan ((Q y).expect v) xs (policy y))
      (fun y ↦ value ((Q y).expect v) xs) (fun y ↦ (optimal _ xs).2 _)
    linarith
  · intro h
    refine ⟨fun y ↦ attempts ((Q y).expect v) xs, fun n ↦ ?_⟩
    simp only [(optimal _ xs).1]
    linarith [(optimal ((d.finMixture Q).expect v) xs).2 n]

omit [Fintype Y] in
/-- First-well drilling with optimal continuation weakly beats stopping. -/
theorem drill_iff (net : G → ℝ) (full depleted : ℝ) (a : Well) (y : Y) :
    let u := (Q y).expect (discovery net full depleted)
    (∃ n, 0 ≤ plan u (a :: xs) (n + 1)) ↔
      a.cost ≤ a.p * u + (1 - a.p) * value u xs := by
  intro u
  constructor
  · rintro ⟨n, h⟩
    have hb := h.trans (drill_mono u a ((optimal u xs).2 n))
    unfold drill at hb
    linarith
  · intro h
    refine ⟨attempts u xs, ?_⟩
    rw [plan, (optimal _ xs).1]
    unfold drill
    linarith

private def wildcat : Well := ⟨1 / 2, 3, by constructor <;> norm_num, by norm_num⟩

/-- A successful well earns ten before depletion. A stock rent of five
changes the optimal plan from trying both wells to stopping immediately. -/
example : attempts (discovery (fun _ : Unit ↦ 10) 0 0 ()) [wildcat, wildcat] = 2 ∧
    attempts (discovery (fun _ : Unit ↦ 10) 5 0 ()) [wildcat, wildcat] = 0 := by
  norm_num [attempts, discovery, value, drill, wildcat]

end MathEconLibExamples.SurveyDrilling
