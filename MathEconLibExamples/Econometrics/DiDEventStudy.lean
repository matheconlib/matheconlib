/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD

/-!
# Cohort aggregation at one event time

Fix a nonnegative lag and an explicit set of adoption dates. Each cohort has a
comparison at that lag. Different cohorts may have different baselines and controls.
Indexing by the set of dates counts each target cohort exactly once.

## References

Liyang Sun and Sarah Abraham (2021), *Estimating dynamic treatment effects in event
studies with heterogeneous treatment effects*, Journal of Econometrics 225(2), 175–199.
[DOI: 10.1016/j.jeconom.2020.09.006](https://doi.org/10.1016/j.jeconom.2020.09.006).
We use the population counterpart of the cohort-share aggregation in Section 4.1
at a single relative time. Each input is identified by a direct comparison.
`DiDEventInference` studies independent draws of blocks with fixed cohort weights.
The interacted regression estimator is outside the scope of these examples.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

variable {Ω : Type*} [Fintype Ω] {D : Panel Ω} {G : Finset ℤ} {lag : ℕ}

/-- An event study on the supplied target cohorts at a common lag since adoption. -/
structure EventStudy (D : Panel Ω) (G : Finset ℤ) (lag : ℕ) where
  baseline : G → ℤ
  control : G → Option ℤ
  a : ℕ
  before : ∀ g : G, baseline g + a < g.val
  safe : ∀ (g : G) k, control g = some k → g.val + lag + a < k
  target_pos : ∀ g : G, 0 < D.law.probEvent {i | D.cohort i = some g.val}
  control_pos : ∀ g : G, 0 < D.law.probEvent {i | D.cohort i = control g}

namespace EventStudy

variable (S : EventStudy D G lag)

/-- The comparison for cohort `g` ends at date `g + lag`. -/
def window (g : G) : Window :=
  ⟨g.val, S.control g, S.baseline g, g.val + lag, S.a, S.before g, by omega, S.safe g⟩

/-- The observed change gap using this cohort's own baseline and control. -/
noncomputable def contrast (g : G) : ℝ :=
  mean D (some g.val) (S.target_pos g) (D.observed (g.val + lag) - D.observed (S.baseline g)) -
    mean D (S.control g) (S.control_pos g) (D.observed (g.val + lag) - D.observed (S.baseline g))

/-- Normalize population masses over the included cohorts. A nonempty set and the
positive target masses ensure a strictly positive denominator. -/
noncomputable def shares (hG : G.Nonempty) : FinDist G := by
  let mass (g : G) := D.law.probEvent {i | D.cohort i = some g.val}
  have h : 0 < ∑ i : G, mass i := by
    obtain ⟨g, hg⟩ := hG
    exact Finset.sum_pos (fun i _ ↦ S.target_pos i) ⟨⟨g, hg⟩, Finset.mem_univ _⟩
  exact ⟨fun i ↦ mass i / ∑ j : G, mass j, fun i ↦ (div_pos (S.target_pos i) h).le,
    by rw [← Finset.sum_div, div_self h.ne']⟩

/-- Each weight equals that cohort's share of all included target mass. -/
theorem shares_apply (hG : G.Nonempty) (g : G) :
    S.shares hG g = D.law.probEvent {i | D.cohort i = some g.val} /
      ∑ j : G, D.law.probEvent {i | D.cohort i = some j.val} := rfl

/-- Identification passes to any fixed convex combination of the comparisons.
Taking `weights := S.shares hG` gives cohort-share weighting at this lag. -/
theorem weightedContrast_eq (weights : FinDist G)
    (consistent : ∀ s i, D.observed s i = D.potential (D.cohort i) s i)
    (anticipation : ∀ s k i, D.cohort i = some k → s + S.a < k →
      D.potential (some k) s i = D.potential none s i)
    (parallel : ∀ g : G,
      mean D (some g.val) (S.target_pos g)
        (D.potential none (g.val + lag) - D.potential none (S.baseline g)) =
      mean D (S.control g) (S.control_pos g)
        (D.potential none (g.val + lag) - D.potential none (S.baseline g))) :
    weights.expect S.contrast =
      weights.expect (fun g ↦ effect D (some g.val) (S.target_pos g) (g.val + lag)) := by
  apply congrArg weights.expect
  funext g
  exact did_eq_att D (S.window g) (S.target_pos g) (S.control_pos g)
    (fun s _ ↦ consistent s) anticipation (parallel g)

end EventStudy

end MathEconLib.Examples.Econometrics.StaggeredDiD
