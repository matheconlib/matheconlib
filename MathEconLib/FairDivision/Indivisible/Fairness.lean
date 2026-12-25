/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.FairDivision.Indivisible.Basic
public import MathEconLib.Preferences.Representation.Basic

/-!
# Envy-freeness and proportionality for indivisible goods

`IsEF` asks that no agent value another agent's bundle above its own. With indivisible goods this
can be impossible, and `IsEF1` relaxes it: for every distinct pair of agents `i ≠ j`, whenever
`j`'s bundle is nonempty, removing a suitable good from it removes `i`'s envy.

The distinct-agent condition `i ≠ j` matters for arbitrary preferences over bundles (`IsEF1With`),
where a lone agent who strictly prefers `∅` to its own singleton bundle is not asked to drop a
good from itself; under `NonnegOn`, monotonicity already makes the self-pair automatic. The guard
on nonempty bundles also matters: an empty bundle cannot be envied when weights satisfy `NonnegOn`,
whereas with negative weights (chores) the guard is not equivalent to a disjunctive formulation,
and no claim is made about that case.

Fairness is separate from feasibility, which `Alloc` guarantees by construction.

The comparisons are stated for arbitrary preferences over bundles (`IsEnvyFreeWith` and
`IsEF1With`), so ordinal agents need not have additive valuations. `IsEF` and `IsEF1` are the
additive cases, with `additivePreference w` as the preference represented by bundle values.
Proportionality (`IsProportional`) compares each agent's own bundle value to an equal share of
that agent's value of all available goods.

## Main definitions

* `IsEnvyFreeWith`, `IsEF1With`: envy-freeness and envy-freeness up to one good under supplied
  preferences over bundles.
* `additivePreference w i`: agent `i`'s preference over bundles given by its additive value.
* `IsEF`, `IsEF1`: the additive cases.
* `IsProportional`: every agent's bundle value is at least its proportional share.

## Main statements

* `isEF_iff`, `isEF1_iff`: the additive predicates as inequalities between bundle values.
* `additivePreference_le_iff`: comparisons under `additivePreference`.
* `IsEF.isEF1`: envy-freeness implies envy-freeness up to one good.
* `bundleValue_bundle_le_of_eq_empty`: no agent envies an empty bundle.

## References

* Richard J. Lipton, Evangelos Markakis, Elchanan Mossel, and Amin Saberi (2004),
  *On approximately fair allocations of indivisible goods*, in *Proceedings of the 5th ACM
  Conference on Electronic Commerce (EC '04)*, pages 125-131.
  [DOI: 10.1145/988772.988792](https://doi.org/10.1145/988772.988792).
* Georgios Amanatidis, Haris Aziz, Georgios Birmpas, Aris Filos-Ratsikas, Bo Li, Hervé Moulin,
  Alexandros A. Voudouris, and Xiaowei Wu (2023), *Fair division of indivisible goods: Recent
  progress and open questions*, *Artificial Intelligence* **322**, 103965.
  [DOI: 10.1016/j.artint.2023.103965](https://doi.org/10.1016/j.artint.2023.103965).
* Lean 4 prior art: `EconCSLib` contributors (2026),
  [`EconCSLib.SocialChoice.FairDivision.Indivisible.Fairness`](https://github.com/gametheoryinlean/EconCSLib/blob/7cf3a05abbad108bdda61e018444aa58995e47cc/EconCSLib/SocialChoice/FairDivision/Indivisible/Fairness.lean#L63-L73)
  (commit `7cf3a05`, including
  [`IsProportional`](https://github.com/gametheoryinlean/EconCSLib/blob/7cf3a05abbad108bdda61e018444aa58995e47cc/EconCSLib/SocialChoice/FairDivision/Indivisible/Fairness.lean#L89-L99)).

## Tags

fair division, envy-freeness, EF1, indivisible goods, proportionality
-/

@[expose] public section

namespace MathEconLib.FairDivision

open Preferences

variable {I Good : Type*} [DecidableEq I] {G : Finset Good} {w : I → Good → ℝ} {A : Alloc G I}

/-- Envy-freeness under preferences over bundles: every agent weakly prefers its own bundle to
every other bundle. -/
def IsEnvyFreeWith (R : I → Preference (Finset Good)) (A : Alloc G I) : Prop :=
  ∀ i j, (R i).le (bundle A j) (bundle A i)

/-- The preference over bundles represented by agent `i`'s additive value. -/
def additivePreference (w : I → Good → ℝ) (i : I) : Preference (Finset Good) :=
  .ofUtility (bundleValue w i)

omit [DecidableEq I] in
@[simp]
theorem additivePreference_le_iff (w : I → Good → ℝ) (i : I) (B C : Finset Good) :
    (additivePreference w i).le B C ↔ bundleValue w i B ≤ bundleValue w i C :=
  Iff.rfl

/-- Envy-freeness: every agent values its own bundle at least as highly as any other bundle. -/
def IsEF (G : Finset Good) (w : I → Good → ℝ) (A : Alloc G I) : Prop :=
  IsEnvyFreeWith (additivePreference w) A

/-- Envy-freeness is a family of inequalities between bundle values. -/
theorem isEF_iff :
    IsEF G w A ↔ ∀ i j, bundleValue w i (bundle A j) ≤ bundleValue w i (bundle A i) :=
  Iff.rfl

/-- Proportionality: every agent receives at least an equal share of its value of all goods. -/
def IsProportional [Fintype I] (G : Finset Good) (w : I → Good → ℝ) (A : Alloc G I) : Prop :=
  ∀ i, bundleValue w i G / Fintype.card I ≤ bundleValue w i (bundle A i)

variable [DecidableEq Good]

/-- Envy-freeness up to one good under preferences over bundles: for every other agent `j` with a
nonempty bundle, some good in it can be removed so that agent `i` weakly prefers its own bundle
to the remainder. -/
def IsEF1With (R : I → Preference (Finset Good)) (A : Alloc G I) : Prop :=
  ∀ i j, i ≠ j → (bundle A j).Nonempty →
    ∃ g ∈ bundle A j, (R i).le ((bundle A j).erase g) (bundle A i)

/-- Envy-freeness up to one good: for every other agent `j` with a nonempty bundle, some good in
it can be removed so that agent `i` no longer prefers the remainder to its own bundle. -/
def IsEF1 (G : Finset Good) (w : I → Good → ℝ) (A : Alloc G I) : Prop :=
  IsEF1With (additivePreference w) A

/-- Envy-freeness up to one good is witnessed by inequalities between bundle values. -/
theorem isEF1_iff :
    IsEF1 G w A ↔ ∀ i j, i ≠ j → (bundle A j).Nonempty →
      ∃ g ∈ bundle A j,
        bundleValue w i ((bundle A j).erase g) ≤ bundleValue w i (bundle A i) :=
  Iff.rfl

omit [DecidableEq Good] in
/-- No agent envies an empty bundle when weights are nonnegative on the available goods. -/
theorem bundleValue_bundle_le_of_eq_empty (hw : NonnegOn G w) (i : I) {j : I}
    (hj : bundle A j = ∅) :
    bundleValue w i (bundle A j) ≤ bundleValue w i (bundle A i) := by
  simpa only [hj, bundleValue_empty] using hw.bundleValue_nonneg (bundle_subset A i)

theorem IsEF.isEF1 (h : IsEF G w A) (hw : NonnegOn G w) : IsEF1 G w A := by
  intro i j _ ⟨g, hg⟩
  exact ⟨g, hg, (hw.bundleValue_mono (Finset.erase_subset _ _) (bundle_subset A j)).trans (h i j)⟩

end MathEconLib.FairDivision
