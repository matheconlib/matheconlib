/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Approximate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharpness of a production plan's loss certificate

A plant can implement a repair of a solver proposal or switch to another plan.
The two inequality prices are one and `-m`. The equality price is one.
The solver bounds every Lagrangian improvement by `ε`. The proposal leaves at most
`c` unused under the first limit, exceeds the second by at most `v` and misses the
balance equation by at most `w`. The best feasible plan has at most `u` slack in
the second limit. A feasible repair loses at most `R` relative to the proposal.

The largest possible regret is exactly `ε + c + m * (u + v) + w + R`.
All the budgets may be chosen independently. In particular, with fixed positive
`m`, a bound on the second slack matters even for an exact Lagrangian maximizer.
These are synthetic plans and payoffs, with no technology or repair algorithm assumed.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Optimization.Approximate

open MathEconLib.Optimization ConstrainedProgram

/-- The proposed plan, its feasible repair and a feasible optimum. -/
inductive Plan where
  | proposal | repair | best

open Plan

/-- The second reported price has the wrong sign when `m > 0`. -/
def prices (m : ℝ) (i : Bool) : ℝ := if i then -m else 1

/-- Regrets compatible with the observed error bounds on a three-plan menu. -/
def losses (ε c m u v w R : ℝ) : Set ℝ :=
  {loss | ∃ P : ConstrainedProgram Plan Bool Unit,
    best ∈ P.solutions ∧ repair ∈ P.feasible ∧
    (∀ y, P.lagrangian (prices m) (fun _ ↦ 1) y -
      P.lagrangian (prices m) (fun _ ↦ 1) proposal ≤ ε) ∧
    P.ineq false proposal ≤ c ∧ -v ≤ P.ineq true proposal ∧ P.ineq true best ≤ u ∧
    |P.eq () proposal| ≤ w ∧ P.objective proposal - P.objective repair ≤ R ∧
    loss = P.objective best - P.objective repair}

/-- A menu attaining every term at once. -/
def plant (ε c m u v w R : ℝ) : ConstrainedProgram Plan Bool Unit where
  objective
    | proposal => 0
    | repair => -R
    | best => ε + c + m * (u + v) + w
  ineq
    | false, proposal => c
    | true, proposal => -v
    | true, best => u
    | _, _ => 0
  eq _ y := match y with
    | proposal => w
    | _ => 0

/-- Joint sharpness, including zero budgets and an arbitrarily small sign error. -/
theorem worst_loss {ε c m u v w R : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hR : 0 ≤ R) :
    IsGreatest (losses ε c m u v w R) (ε + c + m * (u + v) + w + R) := by
  constructor
  · have hbest : best ∈ (plant ε c m u v w R).solutions := by
      rw [mem_solutions_iff]
      refine ⟨⟨fun i ↦ ?_, fun _ ↦ rfl⟩, fun y _ ↦ ?_⟩
      · cases i <;> simp [plant, hu]
      · have := mul_nonneg hm (add_nonneg hu hv)
        cases y <;> simp [plant] <;> linarith
    refine ⟨plant ε c m u v w R, hbest, ⟨?_, fun _ ↦ rfl⟩, ?_, le_rfl, le_rfl, le_rfl,
      (abs_of_nonneg hw).le, ?_, ?_⟩
    · intro i
      cases i <;> simp [plant]
    · intro y
      have := mul_nonneg hm hv
      cases y <;> simp [plant, lagrangian, prices] <;> linarith
    · simp [plant]
    · simp [plant]
  · rintro _ ⟨P, hbest, _, h, hca, hva, hua, hwa, hr, rfl⟩
    have hy := ((P.mem_solutions_iff).mp hbest).1
    have hb := P.objective_gap_le_after_repair
      (c := fun i ↦ if i then 0 else c) (u := fun _ ↦ u)
      (v := fun i ↦ if i then v else -P.ineq false proposal) (w := fun _ ↦ w)
      hy hr (h best)
      (by intro i; cases i <;> simp [prices, neg_nonpos.mpr hm, hca])
      (by intro i; cases i <;> simp [hva])
      (by intro i; cases i <;> simp [prices, hua])
      (by rintro ⟨⟩; exact hwa)
    simpa [prices, hm, neg_nonpos.mpr hm, add_comm, add_left_comm, add_assoc] using hb

/-- A unit change in each residual can exhaust both repricing allowances.
The Lagrangian was constant at zero prices. -/
theorem repricing_exact (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let P : ConstrainedProgram ℝ Unit Unit := ⟨fun _ ↦ 0, fun _ ↦ id, fun _ ↦ id⟩
    P.lagrangian (fun _ ↦ r) (fun _ ↦ s) 1 -
      P.lagrangian (fun _ ↦ r) (fun _ ↦ s) 0 = r * |(1 : ℝ) - 0| + s * |(1 : ℝ) - 0| ∧
    |r - 0| ≤ r ∧ |s - 0| ≤ s := by
  simp [lagrangian, abs_of_nonneg hr, abs_of_nonneg hs]

/-- Under a cap of `k`, a proposal leaving `c` units idle and a comparison exceeding the
cap by a signed `d` realize the slack and violation terms together at price one. -/
theorem output_gap (k c d : ℝ) (hc : 0 ≤ c) :
    IsGreatest ((fun y ↦ y - (k - c)) '' {y : ℝ | y ≤ k + d}) (c + d) := by
  let P : ConstrainedProgram ℝ Unit Empty := ⟨id, fun _ y ↦ k - y, Empty.elim⟩
  refine ⟨⟨k + d, by simp, by ring⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change y ≤ k + d at hy
  have h : P.lagrangian (fun _ ↦ 1) Empty.elim y -
      P.lagrangian (fun _ ↦ 1) Empty.elim (k - c) ≤ 0 := by
    simp [P, lagrangian]
  have hb := P.objective_gap_le_of_approx (c := fun _ ↦ c) (d := fun _ ↦ d)
    (u := fun _ ↦ 0) (v := fun _ ↦ 0) (w := Empty.elim) h
    (by simp [P]) (fun _ ↦ by change -d ≤ k - y; linarith)
    (by simp [P, hc]) (by simp) (fun j ↦ j.elim)
  simpa [P] using hb

end MathEconLib.Examples.Optimization.Approximate
