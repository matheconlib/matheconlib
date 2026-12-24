/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Public KKT characterizations for affine programs and household demand
-/

open MathEconLib.GeneralEquilibrium.PureExchange MathEconLib.Optimization
  MathEconLib.Preferences MathEconLib.RevealedPreference

namespace MathEconLibTest.GeneralEquilibrium.PureExchange.HouseholdKKTCompatibility

example {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I] [Fintype J]
    {P : ConstrainedProgram X I J} {D : Set X} {x : X} {f' : StrongDual ℝ X}
    (hP : P.HasAffineConstraints) (hconc : ConcaveOn ℝ D P.objective)
    (hf : HasFDerivAt P.objective f' x) (hsub : P.feasible ⊆ D) :
    x ∈ P.solutions ↔ ∃ lam mu, P.IsKKTPoint lam mu x :=
  ConstrainedProgram.mem_solutions_iff_exists_isKKTPoint_of_affine hP hconc hf hsub

example {L : ℕ} (R : CompletePreference (Orthant L)) (u : Bundle L → ℝ)
    (hu : R.toPreference.IsRepresentedBy (fun y : Orthant L ↦ u y.val))
    (e p : Bundle L) (x : Orthant L) (hconc : ConcaveOn ℝ {y | Nonnegative y} u)
    {f' : StrongDual ℝ (Bundle L)} (hf : HasFDerivAt u f' x.val) :
    x ∈ demand R e p ↔
      ∃ lam, (householdProgram u p (dot p e)).IsKKTPoint lam Empty.elim x.val :=
  mem_demand_iff_exists_isKKTPoint R u hu e p x hconc hf

end MathEconLibTest.GeneralEquilibrium.PureExchange.HouseholdKKTCompatibility
