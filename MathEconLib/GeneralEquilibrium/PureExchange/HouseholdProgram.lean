/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange.Basic
public import MathEconLib.Optimization.Basic

/-!
# Represented household demand as a constrained program

An ambient utility that represents the household's preference on the consumption orthant
can be used as the objective of a constrained program. Its constraints encode affordability
and coordinatewise nonnegativity. The solution correspondence agrees with pure-exchange
demand at the household's endowment wealth, including when multiple bundles are optimal.
-/

@[expose] public section

namespace MathEconLib.GeneralEquilibrium.PureExchange

open MathEconLib.Optimization MathEconLib.Preferences MathEconLib.RevealedPreference

variable {L : ℕ}

/-- The household program at prices `p` and wealth `w`. The index `none` is the budget
constraint and `some l` is nonnegativity of good `l`. -/
def householdProgram (u : Bundle L → ℝ) (p : Bundle L) (w : ℝ) :
    ConstrainedProgram (Bundle L) (Option (Fin L)) Empty where
  objective := u
  ineq
    | none => fun x ↦ w - dot p x
    | some l => fun x ↦ x l
  eq := Empty.elim

/-- Feasibility of the household program is nonnegativity and affordability. -/
theorem mem_feasible_householdProgram_iff {u : Bundle L → ℝ} {p x : Bundle L} {w : ℝ} :
    x ∈ (householdProgram u p w).feasible ↔ Nonnegative x ∧ dot p x ≤ w := by
  constructor
  · intro hx
    exact ⟨fun l ↦ hx.1 (some l), sub_nonneg.mp (hx.1 none)⟩
  · rintro ⟨hn, hb⟩
    refine ⟨?_, fun j ↦ j.elim⟩
    intro i
    cases i with
    | none => exact sub_nonneg.mpr hb
    | some l => exact hn l

/-- The household program's feasible set is the shared nonnegative income budget. -/
theorem householdProgram_feasible_eq_nonnegativeBudget (u : Bundle L → ℝ) (p : Bundle L)
    (w : ℝ) : (householdProgram u p w).feasible = nonnegativeBudget p w := by
  ext x
  exact mem_feasible_householdProgram_iff.trans (mem_nonnegativeBudget p w x).symm

/-- At wealth `p · e`, the household program returns every demand bundle when the ambient
utility represents the preference on the orthant. -/
theorem mem_solutions_iff_mem_demand (R : CompletePreference (Orthant L)) (u : Bundle L → ℝ)
    (hu : R.toPreference.IsRepresentedBy (fun y : Orthant L ↦ u y.val))
    (e p : Bundle L) (x : Orthant L) :
    x.val ∈ (householdProgram u p (dot p e)).solutions ↔ x ∈ demand R e p := by
  rw [ConstrainedProgram.mem_solutions_iff, demand, hu.mem_maximizers_iff,
    budgetSet_eq_preimage_nonnegativeBudget, ← householdProgram_feasible_eq_nonnegativeBudget u]
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy ↦ hmax hy⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    let z : Orthant L := ⟨y, (mem_feasible_householdProgram_iff.mp hy).1⟩
    exact @hmax z hy

end MathEconLib.GeneralEquilibrium.PureExchange
