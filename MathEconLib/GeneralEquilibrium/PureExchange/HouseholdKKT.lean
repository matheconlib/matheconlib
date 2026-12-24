/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange.HouseholdProgram
public import MathEconLib.Optimization.AffineSufficiency

/-!
# KKT characterization of represented household demand

At endowment wealth, a candidate bundle is demanded exactly when the household program has
Karush–Kuhn–Tucker multipliers there, provided the ambient utility represents the preference,
is concave on nonnegative bundles, and is Fréchet differentiable at the candidate. The budget
and coordinatewise nonnegativity constraints are affine, including at corner bundles.
-/

@[expose] public section

namespace MathEconLib.GeneralEquilibrium.PureExchange

open MathEconLib.Optimization MathEconLib.Preferences MathEconLib.RevealedPreference

variable {L : ℕ}

private theorem householdProgram_hasAffineConstraints
    (u : Bundle L → ℝ) (p : Bundle L) (w : ℝ) :
    (householdProgram u p w).HasAffineConstraints := by
  refine ⟨fun i ↦ ?_, fun j ↦ j.elim⟩
  cases i with
  | none =>
    let expenditure : StrongDual ℝ (Bundle L) :=
      ∑ l : Fin L, p l • ContinuousLinearMap.proj l
    refine ⟨-expenditure, w, fun y ↦ ?_⟩
    simp [householdProgram, expenditure, dot, dotProduct, sub_eq_neg_add]
  | some l =>
    exact ⟨ContinuousLinearMap.proj l, 0, fun y ↦ by simp [householdProgram]⟩

/-- With a concave utility representation that is differentiable at the candidate, household
demand at endowment wealth is equivalent to a KKT certificate for the budget and nonnegativity
constraints. The multiplier indexed by `none` is the budget multiplier. -/
theorem mem_demand_iff_exists_isKKTPoint (R : CompletePreference (Orthant L)) (u : Bundle L → ℝ)
    (hu : R.toPreference.IsRepresentedBy (fun y : Orthant L ↦ u y.val))
    (e p : Bundle L) (x : Orthant L) (hconc : ConcaveOn ℝ {y | Nonnegative y} u)
    {f' : StrongDual ℝ (Bundle L)} (hf : HasFDerivAt u f' x.val) :
    x ∈ demand R e p ↔
      ∃ lam, (householdProgram u p (dot p e)).IsKKTPoint lam Empty.elim x.val := by
  rw [← mem_solutions_iff_mem_demand R u hu e p x]
  have hsub : (householdProgram u p (dot p e)).feasible ⊆ {y | Nonnegative y} :=
    fun _ hy ↦ (mem_feasible_householdProgram_iff.mp hy).1
  rw [ConstrainedProgram.mem_solutions_iff_exists_isKKTPoint_of_affine
    (householdProgram_hasAffineConstraints u p (dot p e)) hconc hf hsub]
  constructor
  · rintro ⟨lam, mu, hkkt⟩
    obtain rfl : mu = Empty.elim := Subsingleton.elim _ _
    exact ⟨lam, hkkt⟩
  · rintro ⟨lam, hkkt⟩
    exact ⟨lam, Empty.elim, hkkt⟩

end MathEconLib.GeneralEquilibrium.PureExchange
