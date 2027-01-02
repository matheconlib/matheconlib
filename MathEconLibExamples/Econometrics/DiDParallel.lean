/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DiDComparison
import MathEconLib.Probability.FinDist.ConditionalProjection

/-!
# From groupwise adjacent parallel trends to a pooled long difference

The partition `j` may label the control adoption cohorts. To group by adoption cohort,
use `j := Set.rangeFactorization D.cohort` with `Fintype.ofFinite (Set.range D.cohort)`.
The adjacent-date premise then supplies the cohortwise restriction in Baker, Callaway,
Cunningham, Goodman-Bacon and Sant'Anna (2026), *Difference-in-Differences Designs:
A Practitioner's Guide*, [Section 5.2.5](https://psantanna.com/files/DiD_JEL.pdf#page=49).
With `a = 0` and `b = g - 1`, the required dates are `g, …, t`. An earlier baseline
requires the additional dates `b + 1, …, g - 1` as explicit extra premises.
Pooling uses the actual conditional control law, so its group shares are preserved.
The other identification premises must be checked separately.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.StaggeredDiD

open Strata Adjustment

variable {Ω X J : Type*} [Fintype Ω] [Fintype X] [Fintype J]

attribute [local instance] Classical.propDecidable

omit [Fintype X] in
/-- Equal means in every positive-mass group imply that same population mean. -/
theorem expect_eq_of_group_means (d : FinDist Ω) (j : Ω → J) (f : Ω → ℝ) (c : ℝ)
    (h : ∀ k, 0 < marginal d j k → condMean d j f k = c) : d.expect f = c := by
  apply FinDist.IsFiberMean.expect_eq_of_const (g := j)
  intro k hk
  have hmean := h k (by simpa only [marginal_apply] using hk)
  simpa only [condMean, dite_eq_left hk] using hmean

namespace Comparison

variable {D : Panel Ω} (C : Comparison D) (x : Ω → X)

/-- The actual pooled control law within a positive-mass covariate stratum. -/
def controlsAt (s : X) (h : 0 < marginal C.controls x s) : FinDist Ω :=
  C.controls.conditionalOn {i | x i = s} (by simpa only [marginal_apply] using h)

/-- Adjacent parallel trends for each represented control group imply the pooled
long-difference restriction in `Comparison.Valid`. No zero-mass groups are constrained. -/
theorem parallel_of_group_steps (j : Ω → J)
    (overlap : Overlap (marginal C.target x) (marginal C.controls x))
    (steps : ∀ s (hs : 0 < marginal C.target x s) u, C.b < u → u ≤ C.t →
      ∀ k, 0 < marginal (C.controlsAt x s (overlap s hs)) j k →
        condMean (C.controlsAt x s (overlap s hs)) j
          (D.potential none u - D.potential none (u - 1)) k =
        condMean C.target x (D.potential none u - D.potential none (u - 1)) s) :
    ∀ s, 0 < marginal C.target x s →
      condMean C.target x C.untreated s = condMean C.controls x C.untreated s := by
  intro s hs
  have hq : 0 < C.controls.probEvent {i | x i = s} := by
    simpa only [marginal_apply] using overlap s hs
  have adjacent (u : ℤ) (hb : C.b < u) (ht : u ≤ C.t) :
      condMean C.target x (D.potential none u - D.potential none (u - 1)) s =
      condMean C.controls x (D.potential none u - D.potential none (u - 1)) s := by
    have hp := expect_eq_of_group_means (C.controlsAt x s (overlap s hs)) j
      (D.potential none u - D.potential none (u - 1)) _ (steps s hs u hb ht)
    simpa only [controlsAt, condMean, dite_eq_left hq] using hp.symm
  have telescope (n : ℕ) : C.b + (n : ℤ) ≤ C.t →
      condMean C.target x (D.potential none (C.b + n) - D.potential none C.b) s =
      condMean C.controls x (D.potential none (C.b + n) - D.potential none C.b) s := by
    induction n with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      rw [condMean_sub, condMean_sub]
      simp only [Pi.sub_apply, sub_self]
    | succ n ih =>
      intro ht
      have hi := ih (by omega)
      have ha := adjacent (C.b + (n + 1 : ℕ)) (by omega) ht
      have he : C.b + (n + 1 : ℕ) - 1 = C.b + n := by omega
      simp only [he, condMean_sub, Pi.sub_apply] at ha hi ⊢
      linarith
  have hb := C.before
  have ht := C.after
  have he : C.b + ((C.t - C.b).toNat : ℤ) = C.t := by omega
  simpa only [he, untreated] using telescope (C.t - C.b).toNat (by omega)

end Comparison

end MathEconLib.Examples.Econometrics.StaggeredDiD
