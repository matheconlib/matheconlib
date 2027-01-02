/-
Copyright (c) 2026 Bo Cowgill, Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Scott Duke Kominers
-/
module

public import MathEconLib.Matching.Classical.Marriage.Basic
public import MathEconLib.Welfare.Choice

/-!
# Men's preferences over partial matchings

A man ranks a partial matching `μ` by his own assignment `μ m`. He can strictly rank all
possible partners and still be indifferent between distinct matchings. For example, two
other couples can exchange partners while he remains single. A woman `w` evaluates the
same outcome using `mkt.symm.matchingPreferenceM w` on `μ.symm`, so her assignment is
`μ.symm w`.

Comparisons in the welfare API run from the current matching `μ` to the alternative `ν`.
Thus `(unanimousPreference mkt.matchingPreferenceM).le μ ν` means that every man weakly
prefers `ν` to `μ`. The marriage API writes this as `mkt.MenWeaklyPrefer ν μ`.

On the stable set, a man-optimal matching is a greatest element for this unanimous
preference and hence Pareto efficient for the men. The characterization of weak Pareto
efficiency below works for any feasible set, including the larger set of matchings that
are individually rational for women. For finite populations with at least one man, see
[PR #327](https://github.com/matheconlib/matheconlib/pull/327) for the proposer-side weak
Pareto optimality proof on this menu.
-/

@[expose] public section

namespace MathEconLib.Matching.MarriageMarket

open Preferences Welfare

variable {M W : Type*} (mkt : MarriageMarket M W)

/-- Pull man `m`'s complete ranking of `Option W` back along `μ ↦ μ m`.

The outside option `none` represents remaining single. It ranks above every partner
whom `m` finds unacceptable. The ranking compares all partial matchings, including
those that fail individual rationality or stability. -/
def completeMatchingPreferenceM (m : M) : CompletePreference (M ≃. W) :=
  (mkt.preferenceM m).comap (fun μ ↦ μ m)

/-- Man `m`'s ranking of partial matchings by the partner they assign to him.

This is the underlying `Preference` of `completeMatchingPreferenceM`. Varying `m` gives
the preference profile used by the welfare API. The relation `.le μ ν` means that
`m` weakly prefers `ν` to `μ`. -/
def matchingPreferenceM (m : M) : Preference (M ≃. W) :=
  (mkt.completeMatchingPreferenceM m).toPreference

/-- Every pair of matchings can be compared, even when the two assignments coincide. -/
instance (m : M) : Std.Total (mkt.matchingPreferenceM m).le :=
  (mkt.completeMatchingPreferenceM m).isTotal

/-- Man `m` weakly prefers `ν` to `μ` exactly when he weakly prefers his assignment
under `ν` to his assignment under `μ`. Either assignment may be `none`. -/
@[simp]
theorem matchingPreferenceM_le (m : M) (μ ν : M ≃. W) :
    (mkt.matchingPreferenceM m).le μ ν ↔ mkt.leM m (μ m) (ν m) :=
  (mkt.leM_iff_preferenceM_le m (μ m) (ν m)).symm

/-- Moving from `μ` to `ν` strictly benefits `m` exactly when his assignment improves.
In particular, if `μ m = none` and `ν m = some w`, this says that `w` is acceptable to `m`. -/
@[simp]
theorem matchingPreferenceM_lt (m : M) (μ ν : M ≃. W) :
    (mkt.matchingPreferenceM m).lt μ ν ↔ mkt.ltM m (μ m) (ν m) :=
  (mkt.ltM_iff_preferenceM_lt m (μ m) (ν m)).symm

/-- Man `m` is indifferent between `μ` and `ν` exactly when both assign him the same
partner or both leave him single.

Weak preference in both directions forces equality in the linear order on `Option W`.
This determines the assignment of `m` alone. Other participants' assignments can differ. -/
@[simp]
theorem matchingPreferenceM_antisymmRel_iff (m : M) (μ ν : M ≃. W) :
    AntisymmRel (mkt.matchingPreferenceM m).le μ ν ↔ μ m = ν m :=
  antisymmRel_iff_eq (r := (mkt.preferenceM m).le)

/-- `MenWeaklyPrefer` takes the preferred matching first. -/
theorem unanimousPreference_matchingPreferenceM_le_iff (μ ν : M ≃. W) :
    (unanimousPreference mkt.matchingPreferenceM).le μ ν ↔ mkt.MenWeaklyPrefer ν μ := Iff.rfl

/-- A matching is weakly Pareto efficient for the men on the feasible set `F` exactly
when it belongs to `F` and no matching in `F` strictly improves every man's assignment.
If one man keeps the same assignment, the change fails this strict improvement test
even when every other man gains.

The equivalence holds for arbitrary populations. If `M` is empty, even `ν = μ` satisfies
the universal strict improvement condition vacuously, so no matching is weakly Pareto
efficient. -/
theorem isWeaklyParetoEfficient_matchingPreferenceM_iff (F : Set (M ≃. W)) (μ : M ≃. W) :
    IsWeaklyParetoEfficient mkt.matchingPreferenceM F μ ↔
      μ ∈ F ∧ ∀ ν ∈ F, ¬ ∀ m, mkt.ltM m (μ m) (ν m) := by
  simp only [isWeaklyParetoEfficient_iff, UnanimousStrictImprovement, matchingPreferenceM_lt]

/-- Man-optimality means that `μ` is stable and every man weakly prefers it to every
stable alternative. This is precisely membership in `Choice.maximizers` for the men's
unanimous preference on the stable set. No existence assumption is needed. -/
theorem isManOptimal_iff_mem_maximizers (μ : M ≃. W) :
    mkt.IsManOptimal μ ↔
      μ ∈ Choice.maximizers (unanimousPreference mkt.matchingPreferenceM)
        {ν | mkt.IsStableMatching ν} :=
  Iff.rfl

variable {mkt}

/-- Among stable matchings, no alternative to a man-optimal `μ` can make one man
strictly better off while leaving every man at least as well off. Only the men's
preferences enter this welfare comparison. Stability restricts the feasible set. -/
theorem IsManOptimal.isParetoEfficient_among_stable {μ : M ≃. W} (hμ : mkt.IsManOptimal μ) :
    IsParetoEfficient mkt.matchingPreferenceM {ν | mkt.IsStableMatching ν} μ :=
  isParetoEfficient_of_mem_maximizers ((mkt.isManOptimal_iff_mem_maximizers μ).mp hμ)

end MathEconLib.Matching.MarriageMarket
