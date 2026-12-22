/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DynamicChoice.Information
public import MathEconLibExamples.Econometrics.DynamicChoice.Timing

/-!
# When can we integrate the current shock out of the state?

Given the conditional independence restriction, the full and reduced Bellman
operators factor in opposite orders. Their fixed points correspond even before
we impose a bound on the discount. This is a stationary finite application of
the conditional expectation calculation in Tomasz Strzalecki (2025),
*Stochastic Choice Theory*, [chapter 12](https://doi.org/10.1017/9781009512749.017).
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability
open scoped NNReal

namespace MathEconLib.Examples.Econometrics.DynamicChoice

/-- A finite conditional shock model with additive current utility shocks.
The original transition can be specified directly on the state and shock. -/
structure ShockModel (S E A : Type*) [Fintype S] [Fintype E] where
  /-- Feasible actions in each persistent state. -/
  menu : S → Finset A
  /-- Every persistent state offers an action. -/
  available : ∀ s, (menu s).Nonempty
  /-- Current utility before the transitory shock. -/
  flow : S → A → ℝ
  /-- Additive current private shock to each action. -/
  shock : S → E → A → ℝ
  /-- Original transition on next persistent state and next shock. -/
  joint : S → E → A → FinDist (S × E)
  /-- Candidate transition after conditioning on the persistent state and action. -/
  row : S → A → FinDist S
  /-- Shock distribution conditional on the persistent state. -/
  noise : S → FinDist E
  /-- Discount from one opportunity to the next. -/
  discount : ℝ

namespace ShockModel

variable {S E A : Type*} [Fintype S] [Fintype E] (M : ShockModel S E A)

/-- Current shocks are known when the action is chosen. -/
def full (w : S × E → ℝ) (x : S × E) : ℝ :=
  (menuMax (M.menu x.1) (M.available x.1)).eval
    (fun a => M.flow x.1 a + M.discount * (M.joint x.1 x.2 a).expect w + M.shock x.1 x.2 a)

/-- Integrate over today's shock conditional on today's persistent state. -/
def project (w : S × E → ℝ) (s : S) : ℝ :=
  (M.noise s).expect (fun e => w (s, e))

/-- Reconstruct the value after the shock is observed. -/
def lift (v : S → ℝ) (x : S × E) : ℝ :=
  (menuMax (M.menu x.1) (M.available x.1)).eval
    (fun a => M.flow x.1 a + M.discount * (M.row x.1 a).expect v + M.shock x.1 x.2 a)

/-- Persistent-state problem with the transitory shock integrated out. -/
def reduced : Timing.Model S A where
  setup := M.flow
  flowRate _ _ := 0
  row := M.row
  surplus s := expectedMax (M.menu s) (M.available s) (M.noise s) (M.shock s)
  flowWeight := 0
  discount := M.discount

theorem project_lift (v : S → ℝ) :
    M.project (M.lift v) = M.reduced.problem.step v := by
  funext s
  simp only [reduced, Timing.Model.problem, Problem.step, Problem.score,
    project, lift, expectedMax, mul_zero, add_zero]

variable (hci : ConditionalIndependence M.joint M.row M.noise)

include hci

/-- Compare the two recursions on every candidate continuation. -/
theorem full_eq_lift_project (w : S × E → ℝ) :
    M.full w = M.lift (M.project w) := by
  funext x
  unfold full lift
  congr 1
  funext a
  have he : (M.joint x.1 x.2 a).expect w = (M.row x.1 a).expect (M.project w) :=
    expect_of_conditionalIndependence M.joint M.row M.noise hci
      (fun s e => w (s, e)) x.1 x.2 a
  rw [he]

/-- No loss of stationary solutions from integrating out the shock. -/
def fixedEquiv :
    {w // M.full w = w} ≃ {v // M.reduced.problem.step v = v} where
  toFun w := ⟨M.project w, by
    rw [← M.project_lift, ← M.full_eq_lift_project hci, w.property]⟩
  invFun v := ⟨M.lift v, by
    rw [M.full_eq_lift_project hci, M.project_lift, v.property]⟩
  left_inv w := Subtype.ext ((M.full_eq_lift_project hci _).symm.trans w.property)
  right_inv v := Subtype.ext ((M.project_lift _).trans v.property)

/-- Solve on persistent states only, then recover the unique full solution. -/
theorem existsUnique_full (h0 : 0 ≤ M.discount) (h1 : M.discount < 1) :
    ∃! w, M.full w = w := by
  obtain ⟨v, hv, hu⟩ := M.reduced.existsUnique_value h0 h1
  refine ⟨M.lift v, ?_, ?_⟩
  · change M.full (M.lift v) = M.lift v
    rw [M.full_eq_lift_project hci, M.project_lift, hv]
  · intro w hw
    have hp : M.reduced.problem.step (M.project w) = M.project w := by
      rw [← M.project_lift, ← M.full_eq_lift_project hci, hw]
    exact hw.symm.trans ((M.full_eq_lift_project hci w).trans (congrArg M.lift (hu _ hp)))

end ShockModel

end MathEconLib.Examples.Econometrics.DynamicChoice
