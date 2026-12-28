<!-- roster-status: synthetic -->
<!-- SYNTHETIC TEST FIXTURE. Not approved for live routing.
     Area structure and membership pattern copied from matheconlib/matheconlib#569 at
     def6cace27c24fdab60df54dc8bde1f5bf2d3a63; every login replaced by a placeholder. -->
# Reviewer expertise

Use these subject areas to route MathEconLib design issues and pull requests.
A contribution can span several areas. The linked paths can help identify
the subject of a change.

## Maintaining the roster

Maintainers curate the roster and invite reviewers based on expertise and
coverage needs. Before adding someone, confirm which subject areas they are
willing to review. Under each relevant heading, add one GitHub username per
bullet, without the `@` prefix. Keep availability and individual review
feedback in private maintainer notes.

**Only maintainers edit this file.** Contact a maintainer to suggest a reviewer
or request a correction.

## Subject areas

### Preferences and decision theory

Preference relations, utility representation, risk attitudes, and
decision-making under uncertainty. [Preferences](../MathEconLib/Preferences/) · [Decision](../MathEconLib/Decision/)

- fixture-r03

### Choice and revealed preference

Choice functions, consistency and substitutability, revealed preference axioms,
and rationalization. [Choice](../MathEconLib/Choice/) · [Revealed preference](../MathEconLib/RevealedPreference/)

- fixture-r09
- fixture-r10

### Game theory

Strategic and Bayesian games, equilibrium concepts, and transformations between
games. [Game theory](../MathEconLib/GameTheory/)

- fixture-r01
- fixture-r03
- fixture-r04
- fixture-r06

### Mechanism design

Incentive compatibility, participation, implementation, and allocation and
payment rules. [Mechanisms](../MathEconLib/Mechanism/) · [Bidder problems](../MathEconLib/BidderProblem/)

- fixture-r01
- fixture-r02
- fixture-r03
- fixture-r06
- fixture-r07

### Auctions

Auction formats, bidding behavior, revenue equivalence, and winner and payment
rules. [Auctions](../MathEconLib/Auction/)

- fixture-r02
- fixture-r09

### Matching and market design

Matching with contracts, deferred acceptance, stability, and comparative
properties of stable outcomes. [Matching](../MathEconLib/Matching/)

- fixture-r02
- fixture-r06
- fixture-r07
- fixture-r09

### General equilibrium and welfare

Demand, exchange economies, market clearing, and welfare results for equilibrium
allocations. [General equilibrium](../MathEconLib/GeneralEquilibrium/)

- fixture-r10

### Industrial organization and pricing

Competition models, posted prices, and single-parameter pricing problems.
[Competition](../MathEconLib/Competition/) · [Single-parameter problems](../MathEconLib/SingleParameter/) · [Value distributions](../MathEconLib/ValueDistribution/)

- fixture-r02
- fixture-r09
- fixture-r10

### Comparative statics

Monotonicity, increasing differences, and changes in optimal choices.
[Comparative statics](../MathEconLib/ComparativeStatics/)

- fixture-r01

### Probability and statistics

Finite distributions, conditional probability, order statistics, and stochastic
orders. [Probability](../MathEconLib/Probability/) · [Statistics](../MathEconLib/Statistics/)

- fixture-r05
- fixture-r08

### Econometrics

Identification, estimation, and empirical applications, including the
bounded-exclusion example. [Econometrics examples](../MathEconLibExamples/Econometrics/)

### Mathematical foundations

Reusable results in analysis, order theory, measure theory, and fixed points.
[ForMathlib](../MathEconLib/ForMathlib/)

- fixture-r02
- fixture-r08
- fixture-r09

### Core Docs and Contributor Process

Content affecting the core development, contribution, routing, and review
process, including the repository's outward-facing docs and processes.

Core guidance includes [`README.md`](../README.md),
[`CONTRIBUTING.md`](../CONTRIBUTING.md), the [design principles](../DESIGN.md#design-principles),
[economic modeling guidance](../DESIGN.md#design-principles-for-economic-models),
the [review guide](REVIEWING.md) and its [tooling companion](TOOLING.md),
[reviewer routing instructions](ReviewerRouting.md), and the
[reviewer expertise roster](#reviewer-expertise).

Related proposals cover
[original and unpublished research contributions](https://github.com/matheconlib/matheconlib/pull/430/files),
[adapting work from other Lean libraries](https://github.com/matheconlib/matheconlib/pull/460/files),
and templates for
[design issues](https://github.com/matheconlib/matheconlib/pull/584/files),
[pull requests](https://github.com/matheconlib/matheconlib/pull/585/files), and
[roadmaps](https://github.com/matheconlib/matheconlib/pull/587/files).

- fixture-r02
- fixture-r03
- fixture-r06
- fixture-r08
- fixture-r09

### Lean engineering

Lean and Mathlib upgrades, build tooling, CI, documentation generation, and
deployment.
[Scripts](../scripts/) · [Workflows](../.github/workflows/)

- fixture-r01
- fixture-r03
- fixture-r08

## Architecture

Maintainers designate architecture reviewers and record the specific shared
APIs or layers each reviewer is approved to cover in private maintainer notes.
List those reviewers here using one GitHub username per bullet.

- fixture-r02
- fixture-r03
- fixture-r08
- fixture-r09
