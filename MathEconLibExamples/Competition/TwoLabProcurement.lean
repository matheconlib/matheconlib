/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SharedProcurement
import Mathlib.Tactic.NormNum

/-! # Two-laboratory procurement with private costs -/

@[expose] public section

namespace MathEconLibExamples

open MathEconLibExamples SharedProcurement FieldPortfolio
open MathEconLib.Probability

namespace SharedCheck

abbrev Pair := Bool × Bool

theorem states : (Finset.univ : Finset Pair) =
    {(false,false), (false,true), (true,false), (true, true)} := by
  ext ⟨i,j⟩
  cases i <;> cases j <;> simp

-- Both succeed and both fail with probability 5/16 each. Each exclusive
-- success has probability 3/16, so the covariance is 1/16.
noncomputable def law : FinDist Pair :=
  ⟨fun w ↦ if w.1 = w.2 then 5/16 else 3/16, by
    constructor
    · rintro ⟨i,j⟩; cases i <;> cases j <;> norm_num
    · rw [states]; norm_num⟩

theorem mass (w : Pair) : law.pmf w = (if w.1 = w.2 then 5/16 else 3/16) := rfl

def bit (x : Pair) (i : Bool) := if i then x.2 else x.1

noncomputable def cost (x : Pair) (i : Bool) : ℝ := if bit x i then 2 else 1

noncomputable def m : Model Pair Bool Pair where
  cost := cost
  p _ := 1/2
  win := bit
  value s := if s = ∅ then 0 else if s = {false,true} then 11 else 8
  budget := 6
  costs := by intro x i; unfold cost; split <;> norm_num
  positive := by intro i; norm_num
  cash := by norm_num

theorem subsets (s : Finset Bool) :
    s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = {false,true} := by
  by_cases f : false ∈ s <;> by_cases t : true ∈ s
  · right; right; right; ext j; cases j <;> simp [f, t]
  · right; left; ext j; cases j <;> simp [f, t]
  · right; right; left; ext j; cases j <;> simp [f, t]
  · left; ext j; cases j <;> simp [f, t]

theorem marginal (i : Bool) : ScientificDiversity.hit law (fun w ↦ bit w i) = m.p i := by
  cases i <;> norm_num [ScientificDiversity.hit, FinDist.expect_eq_sum, states, bit, mass,
      -FinDist.pmf_eq_coe, m]

set_option maxHeartbeats 1000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
theorem discovery (s : Finset Bool) :
    m.value s = 16 * ScientificDiversity.hit law
      (fun w ↦ decide (0 < (s.filter fun i ↦ bit w i = true).card)) := by
  rcases subsets s with rfl | rfl | rfl | rfl <;>
    norm_num [ScientificDiversity.hit, FinDist.expect_eq_sum, states, bit, mass,
      -FinDist.pmf_eq_coe, m,
      Finset.filter_insert, Finset.filter_singleton, Finset.ext_iff]

-- Lab A is funded at either cost. Lab B is selected only at the
-- low cost. The tie-break favors A and is one of several minimax rules.
def select (x : Pair) : Finset Bool :=
  if x.2 then {false} else {false,true}

noncomputable def pay (_x : Pair) (i : Bool) : ℝ :=
  if i then 2 else 4

open Model

set_option maxHeartbeats 2000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
theorem truthful : m.Honest select pay := by
  intro i ⟨a,b⟩
  constructor
  · cases i <;> cases a <;> cases b <;> norm_num [utility, m, pay, select, cost, bit]
  · rintro ⟨c,d⟩ h
    have hf := h false
    have ht := h true
    cases i <;> cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [utility, m, pay, select, cost, bit] at hf <;>
      norm_num [m, cost, bit] at ht <;> norm_num [utility, m, pay, select, cost, bit]

theorem safe : m.Solvent select pay := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Market.payout, select, m, pay, bit]

theorem pair_fits (x : Pair) (h : x ≠ (true, true)) :
    m.Affordable x {false,true} := by
  rintro ⟨c,d⟩
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Market.payout, m, bit, cost] at h <;> norm_num [Market.payout, m, bit, cost]

set_option maxHeartbeats 1500000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
theorem upper : m.Within select 1 := by
  rintro ⟨a,b⟩ s hs
  have h := hs (true, true)
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, m, bit, cost, welfare, select, Finset.ext_iff] at h <;>
      norm_num [m, bit, cost, welfare, select, Finset.ext_iff]

theorem lower {a : Pair → Finset Bool} {r : Pair → Bool → ℝ} {D : ℝ}
    (ht : m.Honest a r) (cap : m.Solvent a r) (ok : m.Within a D) : 1 ≤ D := by
  by_contra! small
  have force (x : Pair) (h : x ≠ (true, true)) : a x = {false,true} := by
    have gap := ok x _ (pair_fits x h)
    obtain ⟨i,j⟩ := x
    rcases subsets (a (i,j)) with e | e | e | e
    all_goals try exact e
    all_goals rw [e] at gap
    all_goals cases i <;> cases j <;>
      norm_num [m, cost, bit, welfare, Finset.ext_iff] at h <;>
      norm_num [m, cost, bit, welfare, Finset.ext_iff] at gap <;> linarith
  have ll := force (false,false) (by decide)
  have hl := force (true,false) (by decide)
  have lh := force (false,true) (by decide)
  have left := m.cover a r ht (i := false) (x := (false,false)) (y := (true,false))
    (by intro j hj; cases j <;> first | rfl | exact (hj rfl).elim)
    (by simp [ll]) (by simp [hl])
  have right := m.cover a r ht (i := true) (x := (false,false)) (y := (false,true))
    (by intro j hj; cases j <;> first | rfl | exact (hj rfl).elim)
    (by simp [ll]) (by simp [lh])
  have both := cap (false,false) (true, true)
  rw [ll] at both
  norm_num [Market.payout, m, cost, bit] at left right both
  linarith

theorem sharp (D : ℝ) :
    (∃ a r, m.Honest a r ∧ m.Solvent a r ∧ m.Within a D) ↔ 1 ≤ D := by
  constructor
  · rintro ⟨a, r, ht, cap, ok⟩
    exact lower ht cap ok
  · exact fun h ↦ ⟨select, pay, truthful, safe, fun x s hs ↦ (upper x s hs).trans h⟩

end SharedCheck

end MathEconLibExamples
