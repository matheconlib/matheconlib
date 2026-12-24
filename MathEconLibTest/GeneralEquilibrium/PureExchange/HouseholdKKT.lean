/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.GeneralEquilibrium.PureExchange.HouseholdKKT
import MathEconLibTest.Optimization.LinearConstraints

/-!
# Household demand from KKT at a two-good corner

At unit prices and wealth `1`, the bundle `(1, 0)` is demanded by a household with utility
`2 x₀ + x₁`. We use the affine KKT certificate from the two-good program in
[#881](https://github.com/matheconlib/matheconlib/pull/881).
-/

open MathEconLib.GeneralEquilibrium.PureExchange MathEconLib.Preferences
  MathEconLib.RevealedPreference MathEconLibTest.Optimization

namespace MathEconLibTest.GeneralEquilibrium.PureExchange.HouseholdKKT

private def cornerBundle : Orthant 2 := ⟨corner, fun l ↦ corner_feasible.1 (some l)⟩

private noncomputable def householdPreference : CompletePreference (Orthant 2) :=
  CompletePreference.ofUtility (fun x ↦ household.objective x.val)

example : cornerBundle ∈ demand householdPreference corner 1 := by
  have hdot (x : Bundle 2) : dot (1 : Bundle 2) x = x 0 + x 1 := by
    change dotProduct (1 : Bundle 2) x = _
    rw [one_dotProduct, Fin.sum_univ_two]
  have hwealth : dot (1 : Bundle 2) corner = 1 := by
    norm_num [hdot, corner]
  have hprogram : householdProgram household.objective 1 (dot (1 : Bundle 2) corner) =
      household := by
    simp only [householdProgram, household, hwealth, hdot]
    congr 1
    funext i
    cases i <;> rfl
  have hconc : ConcaveOn ℝ {y | Nonnegative y} household.objective := by
    let marginal : StrongDual ℝ (Bundle 2) := (2 : ℝ) • coord 0 + coord 1
    change ConcaveOn ℝ (Set.Ici (0 : Bundle 2)) marginal
    exact marginal.toLinearMap.concaveOn (convex_Ici _)
  obtain ⟨l, m, hkkt⟩ := household.mem_solutions_exists_isKKTPoint_of_affine
    household_hasAffineConstraints corner_mem_solutions (hasFDerivAt_household corner)
  have hm : m = Empty.elim := Subsingleton.elim _ _
  refine (mem_demand_iff_exists_isKKTPoint householdPreference household.objective
    (Preference.isRepresentedBy_ofUtility _) corner 1 cornerBundle hconc
    (hasFDerivAt_household corner)).2 ⟨l, ?_⟩
  simpa only [hprogram, hm, cornerBundle] using hkkt

end MathEconLibTest.GeneralEquilibrium.PureExchange.HouseholdKKT
