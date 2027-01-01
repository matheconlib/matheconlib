/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.DemandInversion.PriceDiagnostic
import Mathlib.Tactic.NormNum

/-!
# Which price sensitivities can explain a single price cut?

One product A becomes cheaper by `Δ > 0`. Which common price disutilities `α > 0`
could explain the observed changes in market shares? Enter every option except
A in the two vectors `s` (before) and `t` (after). Include nonpurchase as a rival.
The residual `1 - ∑ k, s k` is A's initial share. All population shares are positive.

## Economic contract

Conditional choices follow multinomial logit at a fixed scale. Each type has its
own vector of finite baseline utilities. The distribution of that vector is
unrestricted and stays fixed. Only A's price changes. The resulting increase
`α * Δ` in A's utility multiplies its odds against each rival by `r = exp (α * Δ)`.
Setting A's utility to zero subtracts `log r` from every rival's relative utility.

The maintained restriction concerns the **law** of preferences. Independent
cross sections suffice. Individual idiosyncratic logit draws need not be repeated.
A change in relative unobserved product quality, common local tastes, availability
or population composition could also shift demand. A rejection challenges the
joint specification. It cannot by itself distinguish those causes.

## Observable criterion

`hasPriceCutFit_iff_rivalLoss` eliminates the mixing law. First check each
`s k / r < t k < s k`. Only then evaluate the sum

`rivalLoss s t r = ∑ k, s k * (s k - t k) / (r * t k - s k)`.

It must be smaller than A's initial share, or equal with every `t k / s k`
the same. With finite utilities every type assigns positive probability to
every rival. This common support explains the equality rule. The proof uses
a conditional reciprocal-moment inequality and constructs a positive finite
mixture for the reverse implication. A different candidate may require a
different distribution. The conclusion is existence, without uniqueness.

## Try a model

Import this module, then run the following commands in a Lean file.

```lean
open MathEconLib.Examples.Econometrics.DemandInversion
open MathEconLib.Examples.Econometrics.DemandInversion.PriceCutExample
#eval diagnosePriceCut before uneven 3
#eval diagnosePriceCut before uneven 4
#eval diagnosePriceCut before evenLoss (8 / 3)
```

The verdicts are `.excessLoss`, `.fits`, and `.fits`. For a different data set
use two functions from the same finite index type to exact rational shares.
`diagnosePriceCut_eq_fits_iff` links the result to the real population theorem
on valid inputs. The test uses population probabilities. A zero survey count
can occur with a positive probability and calls for separate sampling analysis.

## References

The choice kernel specializes the demand model of Berry, Levinsohn and Pakes
(1995), [Automobile Prices in Market Equilibrium](https://doi.org/10.2307/2171802).
The isolated price experiment and the rival-loss equivalence are the application
developed here. No supply equations, instruments or estimation procedure enter.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.DemandInversion.PriceCutExample

/-- The rival product and nonpurchase each initially have share 2/5. -/
def before : Bool → ℚ := fun _ ↦ 2 / 5

/-- Both alternatives lose 1/10. -/
def evenLoss : Bool → ℚ := fun _ ↦ 3 / 10

/-- The rival product loses 1/20 and nonpurchase loses 3/20. -/
def uneven : Bool → ℚ := fun product ↦ if product then 7 / 20 else 1 / 4

/-- Both experiments move the focal share from 1/5 to 2/5. -/
theorem same_focal_shares :
    1 - (∑ k, before k) = 1 / 5 ∧
    1 - (∑ k, evenLoss k) = 2 / 5 ∧ 1 - (∑ k, uneven k) = 2 / 5 := by
  norm_num [before, evenLoss, uneven, Fintype.sum_bool]

/-- Both rivals pass separately at three. Their combined requirement is 92/455,
which exceeds the available 1/5 by 1/455. -/
theorem uneven_shortfall :
    (∀ k, before k < 3 * uneven k ∧ uneven k < before k) ∧
    (∑ k, before k * (before k - uneven k) / (3 * uneven k - before k)) -
      (1 - ∑ k, before k) = 1 / 455 := by
  norm_num [before, uneven, Fintype.sum_bool, Bool.forall_bool]

/-- Feed the rational diagnostic into the economic statement. -/
theorem check_uneven {r : ℚ} (hr : 1 < r) :
    diagnosePriceCut before uneven r = .fits ↔
      HasPriceCutFit (fun k ↦ (before k : ℝ)) (fun k ↦ (uneven k : ℝ)) (r : ℝ) := by
  apply diagnosePriceCut_eq_fits_iff hr <;>
    norm_num [before, uneven, Bool.forall_bool, Fintype.sum_bool]

/-- No distribution of finite tastes can explain these losses at three. -/
theorem three_fails :
    ¬ HasPriceCutFit (fun k ↦ (before k : ℝ)) (fun k ↦ (uneven k : ℝ)) 3 := by
  have h : diagnosePriceCut before uneven 3 ≠ .fits := by
    norm_num [diagnosePriceCut, before, uneven, Fintype.sum_bool, Bool.forall_bool]
  simpa using mt (check_uneven (r := 3) (by norm_num)).mpr h

/-- Two different multipliers both admit a rationalizing population. -/
theorem four_and_five_fit :
    HasPriceCutFit (fun k ↦ (before k : ℝ)) (fun k ↦ (uneven k : ℝ)) 4 ∧
    HasPriceCutFit (fun k ↦ (before k : ℝ)) (fun k ↦ (uneven k : ℝ)) 5 := by
  constructor
  · simpa using (check_uneven (r := 4) (by norm_num)).mp (by
      norm_num [diagnosePriceCut, before, uneven, Fintype.sum_bool, Bool.forall_bool])
  · simpa using (check_uneven (r := 5) (by norm_num)).mp (by
      norm_num [diagnosePriceCut, before, uneven, Fintype.sum_bool, Bool.forall_bool])

end MathEconLib.Examples.Econometrics.DemandInversion.PriceCutExample
