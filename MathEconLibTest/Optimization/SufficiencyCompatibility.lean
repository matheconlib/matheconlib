/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

import MathEconLib

/-!
# API pins for sufficiency of the KKT conditions (MM4)

Each `example` restates a public theorem with its full type. This file is a `module` that imports
only `MathEconLib`, so a missing public export fails the build.
-/

open MathEconLib.Optimization Set Topology

namespace MathEconLibTest.Optimization.SufficiencyCompatibility

variable {X I J : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : ConstrainedProgram X I J} {lam : I → ℝ} {mu : J → ℝ} {D : Set X} {x : X}
  {f' : StrongDual ℝ X}

-- The constraints need not be differentiable.
example (h : P.IsKKTPoint lam mu x) (hf : HasFDerivWithinAt P.objective f' D x) {v : X}
    (hv : v ∈ posTangentConeAt {y ∈ D | P.objective y ≤ P.lagrangian lam mu y} x) : f' v ≤ 0 :=
  h.apply_nonpos_of_mem_posTangentConeAt hf hv

-- Quasiconcave objective on a convex set; `z` need not be feasible.
example (h : P.IsKKTPoint lam mu x) (hquasi : QuasiconcaveOn ℝ D P.objective)
    (hcont : ContinuousOn P.objective D) (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D)
    (hz : ∃ z ∈ D, f' (z - x) < 0) (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) :
    IsMaxOn P.objective (P.feasible ∩ D) x :=
  h.isMaxOn_of_quasiconcaveOn hquasi hcont hf hx hz hg hh

-- A star-shaped feasible set replaces the conditions on individual constraints.
example (h : P.IsKKTPoint lam mu x) (hquasi : QuasiconcaveOn ℝ D P.objective)
    (hcont : ContinuousOn P.objective D) (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D)
    (hz : ∃ z ∈ D, f' (z - x) < 0) (hS : StarConvex ℝ x (P.feasible ∩ D)) :
    IsMaxOn P.objective (P.feasible ∩ D) x :=
  h.isMaxOn_of_quasiconcaveOn_of_starConvex hquasi hcont hf hx hz hS

-- Global solutions, with the hypotheses on a neighborhood containing the feasible set.
example (h : P.IsKKTPoint lam mu x) (hquasi : QuasiconcaveOn ℝ D P.objective)
    (hcont : ContinuousOn P.objective D) (hf : HasFDerivAt P.objective f' x) (hf' : f' ≠ 0)
    (hD : D ∈ 𝓝 x) (hsub : P.feasible ⊆ D) (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) : x ∈ P.solutions :=
  h.mem_solutions_of_quasiconcaveOn hquasi hcont hf hf' hD hsub hg hh

-- EME Theorem 12.9 without the Slater condition.
example (h : P.IsKKTPoint lam mu x) (hquasi : QuasiconcaveOn ℝ univ P.objective)
    (hcont : Continuous P.objective) (hf : HasFDerivAt P.objective f' x) (hf' : f' ≠ 0)
    (hg : ∀ i, QuasiconcaveOn ℝ univ (P.ineq i)) (hh : ∀ j, QuasilinearOn ℝ univ (P.eq j)) :
    x ∈ P.solutions :=
  h.mem_solutions_of_quasiconcaveOn_univ hquasi hcont hf hf' hg hh

-- Restricted domain, concave objective.
example (h : P.IsKKTPoint lam mu x) (hconc : ConcaveOn ℝ D P.objective)
    (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D)
    (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) :
    IsMaxOn P.objective (P.feasible ∩ D) x :=
  h.isMaxOn_of_concaveOn hconc hf hx hg hh

-- Concave objective: the derivative may vanish.
example (h : P.IsKKTPoint lam mu x) (hconc : ConcaveOn ℝ D P.objective)
    (hf : HasFDerivWithinAt P.objective f' D x) (hsub : P.feasible ⊆ D)
    (hg : ∀ i, lam i ≠ 0 → QuasiconcaveOn ℝ D (P.ineq i))
    (hh : ∀ j, QuasiconcaveOn ℝ D fun y ↦ mu j * P.eq j y) : x ∈ P.solutions :=
  h.mem_solutions_of_concaveOn hconc hf hsub hg hh

-- Concave objective with a star-shaped feasible set.
example (h : P.IsKKTPoint lam mu x) (hconc : ConcaveOn ℝ D P.objective)
    (hf : HasFDerivWithinAt P.objective f' D x) (hx : x ∈ D)
    (hS : StarConvex ℝ x (P.feasible ∩ D)) : IsMaxOn P.objective (P.feasible ∩ D) x :=
  h.isMaxOn_of_concaveOn_of_starConvex hconc hf hx hS

-- The shared tangent inequality for concave functions (import decision: #878).
example {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f : E → ℝ} {x y : E} {m : ℝ}
    (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasLineDerivWithinAt ℝ f m s x (y - x)) : f y - f x ≤ m :=
  hf.sub_le_of_hasLineDerivWithinAt hx hy hd

end MathEconLibTest.Optimization.SufficiencyCompatibility
