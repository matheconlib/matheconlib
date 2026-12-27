/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.GameTheory.Equilibrium.Problem
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Image

/-!
# Pricing games with firm-specific deviation spaces

The state can be a vector of prices or a profile of probability laws. Each
firm compares its current action with feasible alternatives against that
state. The conversion to the library's equilibrium problem keeps the
reference state fixed when a firm evaluates an alternative.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Strategic

open MathEconLib.GameTheory

/-- A firm may control an entire portfolio or a distribution over actions. -/
structure Game (I P : Type*) (A : I → Type*) where
  /-- Incumbent action of each firm. -/
  current : P → ∀ i, A i
  /-- The admissible unilateral changes against a fixed state. -/
  feasible : P → ∀ i, A i → Prop
  /-- Return to a firm from a candidate action against this state. -/
  value : P → ∀ i, A i → ℝ

namespace Game

variable {I P : Type*} {A : I → Type*} (G : Game I P A)

/-- Feasible incumbents must withstand every feasible deviation. -/
def Equilibrium (p : P) : Prop :=
  ∀ i, G.feasible p i (G.current p i) ∧
    ∀ a, G.feasible p i a → G.value p i a ≤ G.value p i (G.current p i)

/-- Keep the reference state and the proposed actions separately. Only
incumbents are valid candidates. A deviation replaces one proposed action. -/
def problem [DecidableEq I] : EquilibriumProblem I (P × (∀ i, A i)) ℝ where
  valid s := s.2 = G.current s.1 ∧ ∀ i, G.feasible s.1 i (s.2 i)
  deviation i s t := ∃ a, G.feasible s.1 i a ∧ t = (s.1, Function.update s.2 i a)
  value i s := G.value s.1 i (s.2 i)

/-- The library equilibrium predicate exactly recovers the pricing game. -/
theorem problem_iff [DecidableEq I] (p : P) :
    G.problem.IsEquilibrium (p, G.current p) ↔ G.Equilibrium p := by
  constructor
  · intro h i
    refine ⟨h.valid.2 i, fun a ha ↦ ?_⟩
    have hle := h.deviation_le i (p, Function.update (G.current p) i a) ⟨a, ha, rfl⟩
    simpa only [problem, Function.update_self] using hle
  · intro h
    refine ⟨⟨rfl, fun i ↦ (h i).1⟩, ?_⟩
    rintro i t ⟨a, ha, rfl⟩
    simpa only [problem, Function.update_self] using (h i).2 a ha

/-- A profitable deviation rules out an equilibrium without solving the game. -/
theorem rejects {p : P} {i : I} {a : A i} (ha : G.feasible p i a)
    (hg : G.value p i (G.current p i) < G.value p i a) : ¬ G.Equilibrium p :=
  fun h ↦ (not_lt_of_ge ((h i).2 a ha)) hg

end Game

end MathEconLib.Examples.Econometrics.QuantalPricing.Strategic
