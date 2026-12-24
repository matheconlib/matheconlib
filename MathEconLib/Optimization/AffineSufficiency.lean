/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Optimization.LinearConstraints
public import MathEconLib.Optimization.Sufficiency

/-!
# KKT characterization with affine constraints and a concave objective

When the constraints are continuous affine and the objective is concave on a set containing
the feasible points, a candidate with an objective derivative is a global solution exactly
when it admits KKT multipliers.
-/

@[expose] public section

namespace MathEconLib.Optimization.ConstrainedProgram

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I] [Fintype J]
  {P : ConstrainedProgram X I J} {D : Set X} {x : X} {f' : StrongDual ℝ X}

/-- For a program with continuous affine constraints and an objective concave on a set `D`
containing the feasible set, a point where the objective is Fréchet differentiable is a global
solution if and only if it admits KKT multipliers. -/
theorem mem_solutions_iff_exists_isKKTPoint_of_affine
    (hP : P.HasAffineConstraints) (hconc : ConcaveOn ℝ D P.objective)
    (hf : HasFDerivAt P.objective f' x) (hsub : P.feasible ⊆ D) :
    x ∈ P.solutions ↔ ∃ lam mu, P.IsKKTPoint lam mu x := by
  refine ⟨fun hx ↦ mem_solutions_exists_isKKTPoint_of_affine hP hx hf, ?_⟩
  rintro ⟨lam, mu, h⟩
  have quasilinear (g : X → ℝ)
      (hg : ∃ (a : StrongDual ℝ X) (b : ℝ), ∀ y, g y = a y + b) : QuasilinearOn ℝ D g := by
    obtain ⟨a, b, hab⟩ := hg
    let φ : X →ᵃ[ℝ] ℝ := (a : X →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ X b
    exact (funext hab : g = ⇑φ).symm ▸ φ.quasilinearOn hconc.1
  exact h.mem_solutions_of_concaveOn hconc hf.hasFDerivWithinAt hsub
    (fun i _ ↦ (quasilinear _ (hP.1 i)).2)
    (fun j ↦ (quasilinear _ (hP.2 j)).quasiconcaveOn_const_mul (mu j))

end MathEconLib.Optimization.ConstrainedProgram
