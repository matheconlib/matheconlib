# Reviewer expertise

Use these subject areas to route MathEconLib design issues and pull requests.
A contribution can span several areas. The linked paths can help identify
the subject of a change.

## Maintaining the roster

Maintainers curate the roster and invite reviewers based on expertise and
coverage needs. Before adding someone, confirm which subject areas they are
willing to review. Under each relevant heading, add one GitHub username per
bullet, without the `@` prefix. Place any topic limits in an indented paragraph
under the corresponding username. Keep availability and individual review
feedback in private maintainer notes.

**Only maintainers edit this file.** Contact a maintainer to suggest a reviewer
or request a correction.

## Subject areas

### Preferences and decision theory

Preference relations, utility representation, risk attitudes, and
decision-making under uncertainty. [Preferences](../MathEconLib/Preferences/) · [Decision](../MathEconLib/Decision/)

- lsy617004926

  Review expected utility and vNM representation, risk aversion, certainty
  equivalents and risk premia, non-expected-utility models of risk and ambiguity,
  and Epstein–Zin recursive utility.

### Choice and revealed preference

Choice functions, consistency and substitutability, revealed preference axioms,
and rationalization. [Choice](../MathEconLib/Choice/) · [Revealed preference](../MathEconLib/RevealedPreference/)

- scduko
- vaguiarl

### Game theory

Strategic and Bayesian games, equilibrium concepts, and transformations between
games. [Game theory](../MathEconLib/GameTheory/)

- Arthur742Ramos
- elazarg
- kpcpark
- morankor

### Mechanism design

Incentive compatibility, participation, implementation, and allocation and
payment rules. [Mechanisms](../MathEconLib/Mechanism/) · [Bidder problems](../MathEconLib/BidderProblem/)

- Arthur742Ramos
- bocowgill
- kpcpark
- morankor

### Contract theory

Contracts under moral hazard, limited liability, auditing, and multitask incentives.
[Contract theory](../MathEconLib/ContractTheory/) · [Contract theory examples](../MathEconLibExamples/ContractTheory/)

- kpcpark

### Auctions

Auction formats, bidding behavior, revenue equivalence, and winner and payment
rules. [Auctions](../MathEconLib/Auction/) · [All-purchase examples](../MathEconLibExamples/AllPurchase/)

- bocowgill
- scduko

### Matching and market design

Matching with contracts, deferred acceptance, stability, and comparative
properties of stable outcomes. [Matching](../MathEconLib/Matching/)

- bocowgill
- morankor
- scduko

### General equilibrium and welfare

Demand, exchange economies, market clearing, and welfare results for equilibrium
allocations. [General equilibrium](../MathEconLib/GeneralEquilibrium/) · [Welfare](../MathEconLib/Welfare/)

- vaguiarl
- flin2

  Review CES demand, price indices, gravity and trade models, and spatial
  equilibrium assumptions and welfare results.

### Industrial organization and pricing

Competition models, posted prices, and single-parameter pricing problems.
[Competition](../MathEconLib/Competition/) · [Pricing](../MathEconLib/Pricing/)

- bocowgill
- scduko
- vaguiarl

### Comparative statics

Monotonicity, increasing differences, and changes in optimal choices.
[Comparative statics](../MathEconLib/ComparativeStatics/)

- Arthur742Ramos
- kpcpark

### Probability and statistics

Finite distributions, conditional probability, order statistics, and stochastic
orders. [Probability](../MathEconLib/Probability/) · [Statistics](../MathEconLib/Statistics/)

- jingyuanli-hk
- kpcpark
- lsy617004926

  Review finite probability spaces and distributions, expectations and moments,
  conditional expectation and variance, covariance and independence identities,
  Gaussian distributions and conditioning, and option-payoff integrals.

- Ruizsolveall

### Econometrics

Identification, estimation, and empirical applications, including the
bounded-exclusion example. [Econometrics](../MathEconLib/Econometrics/) · [Econometrics examples](../MathEconLibExamples/Econometrics/)

- bocowgill
- kajitetsuya
- vaguiarl

### Finance

Asset pricing, portfolio choice, and financial markets.
[Asset pricing examples](../MathEconLibExamples/AssetPricing/)

- lsy617004926

  Review discrete-time asset pricing and portfolio choice, including no-arbitrage
  and option pricing, equilibrium and production-based pricing, financial
  information and market microstructure, fixed income, credit risk, and
  asset-price bubbles.

- raphaelrrcoelho

### Mathematical foundations

Reusable results in analysis, order theory, measure theory, and fixed points.
[ForMathlib](../MathEconLib/ForMathlib/)

- bocowgill
- Ruizsolveall
- scduko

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
[design issues](../.github/ISSUE_TEMPLATE/design-proposal.yml),
[pull requests](../.github/pull_request_template.md), and
[roadmaps](../.github/ISSUE_TEMPLATE/roadmap.yml).

- bocowgill
- morankor
- Ruizsolveall
- scduko

### Lean engineering

Lean and Mathlib upgrades, build tooling, CI, documentation generation, and
deployment.
[Scripts](../scripts/) · [Workflows](../.github/workflows/)

- Arthur742Ramos
- Ruizsolveall

## Architecture

Maintainers designate architecture reviewers and record the specific shared
APIs or layers each reviewer is approved to cover in private maintainer notes.
List those reviewers here using one GitHub username per bullet.

- bocowgill
- Ruizsolveall
- scduko
