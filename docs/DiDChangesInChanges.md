# One treatment effect, two identifying assumptions

This worked example uses Tetsuya Kaji’s [changes-in-changes draft](https://github.com/matheconlib/matheconlib/pull/1216) at [8bd7dbc](https://github.com/matheconlib/matheconlib/blob/8bd7dbcc44b2f7eeee2906cb60f2c211fa8876eb/MathEconLibExamples/Econometrics/ChangesInChanges.lean).
The [DiD guide](DiDControlSensitivity.md#multiple-dispatch-for-nonnested-assumptions)
explains the general interface. The comparison here is optional and uses the draft
only in a temporary directory.

## What changes the sign?

In Kaji’s `unequalGrowth` example, half the controls start at 0 and half at 1.
Their later outcomes are 1 and 3 with equal probability. Three quarters of the
treated population start at 1. The three observed cells omit the treated
follow-up. For the exercise, consider a **hypothetical** mean of $19/8$. The estimand is the average effect on the treated (ATT).

| Call with the same observed cells | Untreated follow-up prediction | ATT |
|---|---|---:|
| `identify Parallel.trends (Scenario.atMean (19 / 8)) unequalGrowth` | $3/4 + (2 - 1/2) = 9/4$ | $+1/8$ |
| `identify Rank.monotone (Scenario.atMean (19 / 8)) unequalGrowth` | $(1/4)1 + (3/4)3 = 5/2$ | $-1/8$ |

Parallel trends assigns the controls’ **average gain** to the treated population.
Changes-in-changes uses a **common monotone transition**. The higher baseline
outcome gains more, and the treated population has more mass there. Kaji's
theorem pins down the whole untreated distribution under his assumptions.
The example verifies the probability and integrability conditions needed for the means.

Use the question that matches the maintained economic assumption.

* **Either model holds for the whole population.** The attainable effects are
  exactly $\{-1/8,1/8\}$. Neither model delivers zero. A mixture of populations
  governed by different rules would be a different model.
* **Both restrictions must hold.** Exact parallel trends and this distributional
  prediction are incompatible. The smallest tolerated absolute difference in
  untreated mean growth is $1/4$. The boundary is attainable.
* **Only the mean is restricted.** The mean-only rule does not determine the
  counterfactual law. The extra `Law.counterfactual` query below is defined for
  the changes-in-changes rule. A mean comparison needs no such query.

The panel query `Effect.att` takes no number. It reads the post mean from the
observations. Here the record has only three cells, so we use a separate
`Scenario.atMean` query for the hypothetical fourth cell. Only this example
defines that scenario. The law query uses `RankLaw.monotone` on the entire
model class, with no integrability condition. The mean query uses the
finite-mean specialization `Rank.monotone`.

The two signs differ strictly for every treated post mean in $(9/4,5/2)$.
No claim about sampling uncertainty follows from these population calculations.

## Run the comparison

In a checkout of this branch with Git, Bash, Lean and the project dependencies,
run the following block from the repository root. It builds the two local modules,
reads the pinned file from Git and extracts the Lean client below. It neither switches
branches nor adds a dependency to Lake. The output lists the axiom dependencies of
the example theorems. The repository’s usual build and proof audit cover the
library and tests. Run this separate check to include the draft comparison.

```bash
(
  set -euo pipefail
  rev=8bd7dbcc44b2f7eeee2906cb60f2c211fa8876eb
  eco=MathEconLibExamples/Econometrics
  src="$eco/ChangesInChanges.lean"
  if ! git cat-file -e "$rev:$src" 2>/dev/null; then
    git fetch --no-tags https://github.com/matheconlib/matheconlib.git "$rev"
  fi
  test "$(git rev-parse "$rev:$src")" = 4105769742478653de169a023b8470bc209f30bc
  lake build MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch \
    MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityProjection
  work=$(mktemp -d)
  trap 'rm -r "$work"' EXIT
  mkdir -p "$work/$eco"
  git show "$rev:$src" > "$work/$src"
  awk '/^```lean$/ {p=1;next} /^```$/ {p=0} p' docs/DiDChangesInChanges.md > "$work/DiDDispatch.lean"
  test -s "$work/DiDDispatch.lean"
  ln -s "$PWD/.lake/build/lib/lean/$eco/StaggeredDiD" "$work/$eco/StaggeredDiD"
  lake env lean -R "$work" -o "$work/$eco/ChangesInChanges.olean" "$work/$src"
  lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -R "$1" "$1/DiDDispatch.lean"' _ "$work"
)
```

## Checked client

The rule selects the candidate worlds, admissibility and observation map.
The query selects what to measure on each compatible world. The three arguments
to `identify` are always the rule, the question and the recorded data.
The two inputs used for dispatch are the types of the first two arguments.
The common implementation uses [attainable sets](../MathEconLib/Identification.lean)
and the [DiD definitions](../MathEconLibExamples/Econometrics/StaggeredDiD/SensitivityDispatch.lean).
See `parallel_identified` and `rank_identified` for feasibility, `opposite_signs_iff`
for the interval, `alternative_att` for the sharp union and
`compatible_trend_iff` for the joint restrictions.

```lean
/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.ChangesInChanges
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityDispatch
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityProjection
public import Mathlib.Tactic.NormNum

/-!
# Parallel trends and changes in changes on the same population laws

The common observed triple is Tetsuya Kaji's unequal-growth example. Mean parallel
trends and monotone changes in changes identify different counterfactual means.
Both models are feasible, yet neither set of feasible means includes the other.
The observed treated follow-up mean is a hypothetical additional observation.
-/

@[expose] public section

open MeasureTheory MathEconLib.Identification
open MathEconLib.Examples.Econometrics.ChangesInChanges
open MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

namespace DiDDispatch

/-- The observed cells are probability laws with finite first moments. -/
def finiteCells (p : Cells) : Prop :=
  IsProbabilityMeasure p.controlPre ∧ IsProbabilityMeasure p.controlPost ∧
  IsProbabilityMeasure p.treatedPre ∧
  Integrable (fun x : ℝ ↦ x) p.controlPre ∧
  Integrable (fun x : ℝ ↦ x) p.controlPost ∧
  Integrable (fun x : ℝ ↦ x) p.treatedPre

/-- The prediction for the untreated follow-up mean under mean parallel trends. -/
noncomputable def parallelPrediction (p : Cells) : ℝ :=
  (∫ x, x ∂p.treatedPre) + ((∫ x, x ∂p.controlPost) - (∫ x, x ∂p.controlPre))

/-- Mean parallel trends is a restriction on the missing counterfactual mean. -/
inductive Parallel where
  | trends

/-- Monotone changes in changes restricts the latent outcome functions. -/
inductive Rank where
  | monotone

/-- A mean model consists of observed laws and a proposed untreated follow-up mean. -/
noncomputable instance : MeanModel Parallel Cells (Cells × ℝ) where
  admissible := fun _ ↦ {w | finiteCells w.1 ∧ w.2 = parallelPrediction w.1}
  observe := fun _ w ↦ w.1
  untreated := fun _ w ↦ w.2

/-- The law question requires no first moment. -/
inductive RankLaw where
  | monotone

noncomputable instance : DiDModel RankLaw Cells Model where
  admissible _ := monotoneModels
  observe _ := cells

/-- A finite first moment is needed only for the mean specialization. -/
noncomputable instance : MeanModel Rank Cells Model where
  admissible := fun _ ↦ {m | m ∈ monotoneModels ∧
    Integrable (fun x : ℝ ↦ x) (counterfactual m)}
  observe := fun _ ↦ cells
  untreated := fun _ m ↦ ∫ x, x ∂counterfactual m

/-- A further target can request the full counterfactual law. -/
inductive Law where
  | counterfactual

/-- The law target is supported by the CIC model. -/
noncomputable instance : DiDTarget RankLaw Law Cells Model (Measure ℝ) where
  value _ _ _ := counterfactual

/-- A three-cell report omits treated follow-up. Vary the missing fourth mean explicitly. -/
inductive Scenario where
  | atMean (post : ℝ)

noncomputable instance {R W : Type*} [MeanModel R Cells W] :
    DiDTarget R Scenario Cells W ℝ where
  value r s _ w := match s with
    | .atMean post => post - MeanModel.untreated r w

theorem scenario_eq {R W : Type*} [MeanModel R Cells W] (r : R) (post : ℝ) (p : Cells) :
    identify r (Scenario.atMean post) p =
      (fun m ↦ post - m) '' identify r Untreated.mean p := by
  unfold identify identifiedSet
  rw [Set.image_image]
  rfl

/-- Two finite atoms give a finite first moment. -/
theorem integrable_twoPoint {v w : ENNReal} (hv : v ≠ ⊤) (hw : w ≠ ⊤) (a b : ℝ) :
    Integrable (fun x : ℝ ↦ x) (twoPoint v w a b) := by
  exact ((integrable_dirac (by simp)).smul_measure hv).add_measure
    ((integrable_dirac (by simp)).smul_measure hw)

/-- Every observed cell in the common example has a finite first moment and unit mass. -/
theorem unequalGrowth_finite : finiteCells unequalGrowth := by
  have h2 : (1 / 2 : ENNReal) + 1 / 2 = 1 := ENNReal.add_halves 1
  have h4 : (1 / 4 : ENNReal) + 3 / 4 = 1 := by
    rw [ENNReal.div_add_div_same, show (1 : ENNReal) + 3 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  exact ⟨isProbabilityMeasure_twoPoint h2 0 1, isProbabilityMeasure_twoPoint h2 1 3,
    isProbabilityMeasure_twoPoint h4 0 1,
    integrable_twoPoint (by finiteness) (by finiteness) 0 1,
    integrable_twoPoint (by finiteness) (by finiteness) 1 3,
    integrable_twoPoint (by finiteness) (by finiteness) 0 1⟩

/-- The PT prediction for these observations is nine quarters. -/
theorem parallelPrediction_unequalGrowth : parallelPrediction unequalGrowth = 9 / 4 :=
  unequalGrowth_means.2

/-- The mean PT model is feasible and identifies nine quarters. -/
theorem parallel_identified :
    identify Parallel.trends Untreated.mean unequalGrowth = {(9 / 4 : ℝ)} := by
  change identifiedSet {w : Cells × ℝ | finiteCells w.1 ∧ w.2 = parallelPrediction w.1}
    Prod.fst Prod.snd unequalGrowth = _
  ext x
  rw [mem_identifiedSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨p, u⟩, ⟨_, hu⟩, hp, hx⟩
    dsimp at hp hx hu
    subst p
    rw [parallelPrediction_unequalGrowth] at hu
    exact hx.symm.trans hu
  · intro hx
    exact ⟨(unequalGrowth, 9 / 4), ⟨unequalGrowth_finite,
      parallelPrediction_unequalGrowth.symm⟩, rfl, hx.symm⟩

/-- Every compatible monotone model has an integrable counterfactual law. -/
theorem compatible_integrable (m : Model) (hm : m ∈ monotoneModels)
    (hp : cells m = unequalGrowth) : Integrable (fun x : ℝ ↦ x) (counterfactual m) := by
  have h : counterfactual m ∈ identifiedSet monotoneModels cells counterfactual unequalGrowth :=
    mem_identifiedSet.mpr ⟨m, hm, hp, rfl⟩
  rw [unequalGrowth_identified, Set.mem_singleton_iff] at h
  rw [h]
  exact integrable_twoPoint (by finiteness) (by finiteness) 1 3

/-- The law query is exactly the original problem at every triple of cells. -/
theorem rank_law_eq (p : Cells) :
    identify RankLaw.monotone Law.counterfactual p =
      identifiedSet monotoneModels cells counterfactual p := rfl

theorem rank_law_identified :
    identify RankLaw.monotone Law.counterfactual unequalGrowth =
      {twoPoint (1 / 4) (3 / 4) 1 3} :=
  unequalGrowth_identified

/-- The integrable CIC model is feasible and identifies five halves. -/
theorem rank_identified :
    identify Rank.monotone Untreated.mean unequalGrowth = {(5 / 2 : ℝ)} := by
  change identifiedSet {m : Model | m ∈ monotoneModels ∧
    Integrable (fun x : ℝ ↦ x) (counterfactual m)} cells
    (fun m ↦ ∫ x, x ∂counterfactual m) unequalGrowth = _
  ext x
  rw [mem_identifiedSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨m, ⟨hm, _⟩, hp, hx⟩
    have h : counterfactual m ∈ identifiedSet monotoneModels cells counterfactual unequalGrowth :=
      mem_identifiedSet.mpr ⟨m, hm, hp, rfl⟩
    rw [unequalGrowth_identified, Set.mem_singleton_iff] at h
    rw [h, unequalGrowth_means.1] at hx
    exact hx.symm
  · intro hx
    have h : twoPoint (1 / 4) (3 / 4) 1 3 ∈
        identifiedSet monotoneModels cells counterfactual unequalGrowth := by
      rw [unequalGrowth_identified]
      exact Set.mem_singleton _
    obtain ⟨m, hm, hp, hc⟩ := mem_identifiedSet.mp h
    refine ⟨m, ⟨hm, compatible_integrable m hm hp⟩, hp, ?_⟩
    rw [hc, unequalGrowth_means.1, hx]

/-- Both structural models generate the same recorded triple. -/
theorem both_feasible :
    (identify Parallel.trends Untreated.mean unequalGrowth).Nonempty ∧
    (identify Rank.monotone Untreated.mean unequalGrowth).Nonempty := by
  rw [parallel_identified, rank_identified]
  exact ⟨Set.singleton_nonempty _, Set.singleton_nonempty _⟩

/-- The sets of feasible counterfactual means are nonnested on the same observations. -/
theorem means_nonnested :
    ¬ identify Parallel.trends Untreated.mean unequalGrowth ⊆
      identify Rank.monotone Untreated.mean unequalGrowth ∧
    ¬ identify Rank.monotone Untreated.mean unequalGrowth ⊆
      identify Parallel.trends Untreated.mean unequalGrowth := by
  rw [parallel_identified, rank_identified]
  norm_num

/-- Mean PT gives a positive ATT at the hypothetical treated follow-up mean. -/
theorem parallel_att :
    identify Parallel.trends (Scenario.atMean (19 / 8)) unequalGrowth = {(1 / 8 : ℝ)} := by
  rw [scenario_eq, parallel_identified]
  norm_num

/-- Monotone CIC gives a negative ATT at the same treated follow-up mean. -/
theorem rank_att :
    identify Rank.monotone (Scenario.atMean (19 / 8)) unequalGrowth = {(-1 / 8 : ℝ)} := by
  rw [scenario_eq, rank_identified]
  norm_num

/-- PT is positive and CIC is negative exactly between their two untreated means. -/
theorem opposite_signs_iff (post : ℝ) :
    (identify Parallel.trends (Scenario.atMean post) unequalGrowth ⊆ Set.Ioi 0 ∧
      identify Rank.monotone (Scenario.atMean post) unequalGrowth ⊆ Set.Iio 0) ↔
      9 / 4 < post ∧ post < 5 / 2 := by
  simp [scenario_eq, parallel_identified, rank_identified, sub_pos, sub_neg]

/-- Maintaining either whole model gives two possible effects. -/
theorem alternative_att :
    identify (EitherModel.mk Parallel.trends Rank.monotone)
      (Scenario.atMean (19 / 8)) unequalGrowth = {(1 / 8 : ℝ), -1 / 8} := by
  rw [identify_alternative, parallel_att, rank_att]
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]

/-- The union of the two models does not fill the gap between their effects. -/
theorem alternative_excludes_zero :
    (0 : ℝ) ∉ identify (EitherModel.mk Parallel.trends Rank.monotone)
      (Scenario.atMean (19 / 8)) unequalGrowth := by
  rw [alternative_att]
  norm_num

/-- The CIC prediction is attainable under an additional trend bound precisely
when that bound accommodates the difference between the two predictions. -/
theorem compatible_trend_iff (ρ : ℝ) :
    (identifiedSet {m ∈ monotoneModels |
        (∫ x, x ∂counterfactual m) ∈ band (fun _ : Unit ↦ parallelPrediction unequalGrowth)
          (fun _ ↦ ρ)} cells counterfactual unequalGrowth).Nonempty ↔ 1 / 4 ≤ ρ := by
  rw [compatible_point_target_iff unequalGrowth_identified
    (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) (fun _ : Unit ↦ parallelPrediction unequalGrowth) (fun _ ↦ ρ)]
  simp only [parallelPrediction_unequalGrowth, unequalGrowth_means.1, forall_const]
  norm_num

#print axioms compatible_trend_iff
#print axioms parallel_identified
#print axioms rank_identified
#print axioms rank_law_eq
#print axioms rank_law_identified
#print axioms both_feasible
#print axioms means_nonnested
#print axioms parallel_att
#print axioms rank_att
#print axioms opposite_signs_iff
#print axioms alternative_att
#print axioms alternative_excludes_zero

end DiDDispatch
```
