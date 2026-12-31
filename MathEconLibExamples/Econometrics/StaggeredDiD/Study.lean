/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DiDComparison

/-!
# From adjusted comparisons to a weighted DiD study

Following Baker, Callaway, Cunningham, Goodman-Bacon and Sant'Anna (2026),
[Difference-in-Differences Designs: A Practitioner's Guide](https://psantanna.com/files/DiD_JEL.pdf),
Sections 5.2.4–5.2.5, specify the target as a convex average of group-time effects.
The index can select one group, a calendar date or a post-adoption event time.
The caller specifies the index set, any balancing rule and the population weights.
A cell may use its own baseline, control pool and covariates.
The target weights are distinct from the density ratios used inside each cell.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω K X : Type*} [Fintype Ω] [Fintype K] [Fintype X] {D : Panel Ω}

/-- A collection of comparisons on one population, with prespecified convex weights. -/
structure Study (D : Panel Ω) (K X : Type*) [Fintype K] where
  cell : K → Comparison D
  cov : K → Ω → X
  weights : FinDist K

namespace Study

open Strata Adjustment

variable (S : Study D K X)

/-- The target is defined using potential outcomes, independently of how it is estimated. -/
def target : ℝ := S.weights.expect (fun k ↦ (S.cell k).att)

/-- A fixed regression and a fixed density ratio for each cell. -/
def contrast (r ρ : K → X → ℝ) : ℝ :=
  S.weights.expect (fun k ↦ (S.cell k).adjusted (S.cov k) (r k) (ρ k))

/-- Either nuisance can be correct. Which one is correct may differ across cells. -/
def Correct (r ρ : K → X → ℝ) : Prop :=
  ∀ k, r k = (S.cell k).regression (S.cov k) ∨
    ∀ s, marginal (S.cell k).controls (S.cov k) s * ρ k s =
      marginal (S.cell k).target (S.cov k) s

variable (r ρ : K → X → ℝ)

/-- Identification of a fixed weighted ATT by doubly robust population comparisons. -/
theorem identified (valid : ∀ k, (S.cell k).Valid (S.cov k)) (correct : S.Correct r ρ) :
    S.contrast r ρ = S.target := by
  apply congrArg S.weights.expect
  funext k
  exact (S.cell k).dr_eq_att _ (valid k) _ _ (correct k)

end Study

end MathEconLib.Examples.Econometrics.StaggeredDiD
