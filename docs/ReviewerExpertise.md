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

- danlyng

### Choice and revealed preference

Choice functions, consistency and substitutability, revealed preference axioms,
and rationalization. [Choice](../MathEconLib/Choice/) · [Revealed preference](../MathEconLib/RevealedPreference/)

- scduko
- vaguiarl

### Game theory

Strategic and Bayesian games, equilibrium concepts, and transformations between
games. [Game theory](../MathEconLib/GameTheory/)

- Arthur742Ramos
- danlyng
- elazarg
- morankor

### Mechanism design

Incentive compatibility, participation, implementation, and allocation and
payment rules. [Mechanisms](../MathEconLib/Mechanism/) · [Bidder problems](../MathEconLib/BidderProblem/)

- Arthur742Ramos
- bocowgill
- danlyng
- morankor
- nikhgarg

### Auctions

Auction formats, bidding behavior, revenue equivalence, and winner and payment
rules. [Auctions](../MathEconLib/Auction/)

- bocowgill
- scduko

### Matching and market design

Matching with contracts, deferred acceptance, stability, and comparative
properties of stable outcomes. [Matching](../MathEconLib/Matching/)

- bocowgill
- morankor
- nikhgarg
- scduko

### General equilibrium and welfare

Demand, exchange economies, market clearing, and welfare results for equilibrium
allocations. [General equilibrium](../MathEconLib/GeneralEquilibrium/)

- vaguiarl

### Industrial organization and pricing

Competition models, posted prices, and single-parameter pricing problems.
[Competition](../MathEconLib/Competition/) · [Single-parameter problems](../MathEconLib/SingleParameter/) · [Value distributions](../MathEconLib/ValueDistribution/)

- bocowgill
- scduko

### Comparative statics

Monotonicity, increasing differences, and changes in optimal choices.
[Comparative statics](../MathEconLib/ComparativeStatics/)

- Arthur742Ramos

### Probability and statistics

Finite distributions, conditional probability, order statistics, and stochastic
orders. [Probability](../MathEconLib/Probability/) · [Statistics](../MathEconLib/Statistics/)

- jingyuanli-hk
- Ruizsolveall

### Econometrics

Identification, estimation, and empirical applications, including the
bounded-exclusion example. [Econometrics examples](../MathEconLibExamples/Econometrics/)

### Mathematical foundations

Reusable results in analysis, order theory, measure theory, and fixed points.
[ForMathlib](../MathEconLib/ForMathlib/)

- Ruizsolveall

### Core Docs and Contributor Process

Public website content, `README.md`, `CONTRIBUTING.md`, design and review
guidance, and issue and PR templates. Review this material for clarity,
consistency, and whether contributors can follow the instructions in practice.

Use [Lean engineering](#lean-engineering) for documentation generation, CI,
and deployment. In a mixed change, record both material areas for outside-area
selection and retain a targeted engineering check where appropriate. For
example, [PR #584](https://github.com/matheconlib/matheconlib/pull/584) combines
an issue form and review guidance with a GitHub Actions workflow.

If the subject slot cannot be filled, follow the
[maintainer triage rule](ReviewerRouting.md#how-requests-are-sent).

### Lean engineering

Lean and Mathlib upgrades, build tooling, CI, documentation generation, and
deployment.
[Scripts](../scripts/) · [Workflows](../.github/workflows/)

- Arthur742Ramos
- danlyng
- Ruizsolveall

## Architecture

Maintainers designate architecture reviewers and record the specific shared
APIs or layers each reviewer is approved to cover in private maintainer notes.
List those reviewers here using one GitHub username per bullet.

- bocowgill
- danlyng
- Ruizsolveall
- scduko
