# EC2: realized potential responses

A prototype for [EC2 in the econometrics roadmap](https://github.com/matheconlib/matheconlib/issues/914#issuecomment-7899227104) by Bo Cowgill. See also the [draft companion roadmap](Roadmap.md). Only the shared interface and the two checks below are proposed for EC2.

## What the two designs share

A potential response has type `R → I → V`: regime, unit, value. The shared operation selects the response at each unit’s regime. The question is whether a panel can supply the date at the point of use, leaving IV free of a date argument.

```lean
-- IV: select the outcome at the receipt induced by the instrument.
select (comp M.potentialOutcome M.potentialTreatment) M.instrument

-- DiD: fix the date, then select by adoption cohort.
select (fun g i ↦ P.potential g t i) P.cohort
```

- [PotentialResponse.lean](PotentialResponse.lean.txt) is the proposed shared module. It imports only `Mathlib.Init`. Adapted from [Statlib #41](https://github.com/stat-lib/statlib/pull/41) under Apache 2.0. There is no dependency on Statlib.
- [FiniteIV.lean](FiniteIV.lean.txt) imports Sven Benson’s [finite LATE](https://github.com/Svyable/matheconlib/blob/f2eb606d5a144703fdf39c35a3564e28270b043b/MathEconLibExamples/Econometrics/LATE.lean). The existing receipt and outcome equal the selected responses by definition. Exclusion comes from this model's use of an outcome indexed by receipt alone. The encouraged complier takes treatment and has outcome 2. An encouraged never-taker has outcome 3, whereas plugging the instrument directly into the outcome would give 0.
- [StaggeredDiD.lean](StaggeredDiD.lean.txt) imports Victor Aguiar’s [staggered DiD](https://github.com/matheconlib/matheconlib/blob/e7afd3f8e0d297af6793ce9dc88a3e6a728bfbbc/MathEconLibExamples/Econometrics/StaggeredDiD.lean). At a fixed date, consistency connects the selected response to the recorded panel. The example proves consistency for every date and allows one period of anticipation. At date 1, adoption at 2 and never adopting both imply no current treatment but give outcomes 1 and 0. No function of current receipt and unit can recover the whole date-1 schedule.

These checks concern observation, not identification. The DiD example does not assume parallel trends or claim to identify an ATT.

## Reproduce the two checks

The source files are stored as `.lean.txt` because MathEconLib’s [integrity checker](../../scripts/check-proof-integrity.py) includes all `.lean` files, even outside the library folders. The examples require two different PRs. The commands below copy the sources unchanged to their proposed paths in two fresh worktrees. They do not merge the PRs or change the library imports.

Start in a new directory with Git and Lean’s Elan toolchain manager installed. The pinned checkouts use Lean 4.36.0.

```sh
git clone --branch codex/ec2-prototype https://github.com/matheconlib/matheconlib.git repo
git -C repo fetch --no-tags origin refs/pull/418/head refs/pull/598/head
git -C repo worktree add --detach ../iv f2eb606d5a144703fdf39c35a3564e28270b043b
git -C repo worktree add --detach ../did e7afd3f8e0d297af6793ce9dc88a3e6a728bfbbc
mkdir -p iv/MathEconLib/CausalInference did/MathEconLib/CausalInference
mkdir -p iv/MathEconLibTest/CausalInference did/MathEconLibTest/CausalInference
cp repo/prototypes/EC2/PotentialResponse.lean.txt iv/MathEconLib/CausalInference/PotentialResponse.lean
cp repo/prototypes/EC2/PotentialResponse.lean.txt did/MathEconLib/CausalInference/PotentialResponse.lean
cp repo/prototypes/EC2/FiniteIV.lean.txt iv/MathEconLibTest/CausalInference/FiniteIV.lean
cp repo/prototypes/EC2/StaggeredDiD.lean.txt did/MathEconLibTest/CausalInference/StaggeredDiD.lean
```

In the new `iv/` directory:

```sh
lake exe cache get
lake build MathEconLibTest.CausalInference.FiniteIV
```

In the new `did/` directory:

```sh
lake exe cache get
lake build MathEconLibTest.CausalInference.StaggeredDiD
```

The tests import their respective PR modules directly. No umbrella import changes are needed for these named targets. Do not add either pending example as a dependency of the shared module.

## Verification record

The two targets above compiled separately at the pinned PR revisions. The core also compiled alone on [main at 196ef165](https://github.com/matheconlib/matheconlib/tree/196ef1652a1e49eb440fd2f3810a6c91c28e3800). Both test targets then compiled together there with the unchanged `LATE.lean`, `StaggeredDiD.lean`, `StaggeredDiD/Panel.lean` and `StaggeredDiD/Calendar.lean` example files from those revisions. This combined check was a local source overlay, not a merge of the PRs.

All three prototype files passed file-level compilation with warnings treated as errors. The underlying library emits existing deprecation warnings about `stdSimplex`. Inspection with `#print axioms` found no axioms for the core; the examples used only `propext`, `Classical.choice` and `Quot.sound`. These are focused checks, not repository-wide CI.
