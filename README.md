# <a href="https://mathecon.dev"><img src="website/src/assets/favicon.svg" alt="MathEconLib M∃ logo" width="48" height="48" align="absmiddle"></a> MathEconLib

MathEconLib is an effort to build a shared formal foundation for economics in [Lean 4](https://lean-lang.org/), with the long-term scope of microeconomic theory, macroeconomic theory, and econometrics. Current development focuses on microeconomic theory and its mathematical foundations, building on [Mathlib](https://github.com/leanprover-community/mathlib4).

[Project website](https://mathecon.dev) · [Beginner's manual](docs/BeginnersManual.md) · [Documentation](docs/) · [API reference](https://mathecon.dev/docs/) · [Contributing](CONTRIBUTING.md)

## Getting started

New to Lean or to this library? [*Lean 4 and `MathEconLib` — A Beginner's Manual*](docs/BeginnersManual.md) covers installation, reading a real library file, and runnable exercises. It assumes mathematical familiarity but no prior Lean or economics knowledge.

### Use MathEconLib in a project

[Install Lean](https://lean-lang.org/install/) and create a Lean project. Match your project's `lean-toolchain` to [the version used by MathEconLib](lean-toolchain), then add this dependency to your `lakefile.toml`:

```toml
[[require]]
name = "matheconlib"
git = "https://github.com/matheconlib/matheconlib"
rev = "main"
```

From your project directory, fetch the dependency and prebuilt Mathlib files:

```bash
lake update
lake exe cache get
```

Import the library in a Lean file:

```lean
import MathEconLib
```

For reproducible projects, replace `main` with a specific commit and use the toolchain from that revision.

### Build this repository

After installing Lean, run:

```bash
git clone https://github.com/matheconlib/matheconlib.git
cd matheconlib
lake exe cache get
lake build
```

The checkout's `lean-toolchain` selects the Lean version. The default build checks the library, API stability pins, tests, and worked examples.

## Current coverage

The library is organized around shared definitions and results that economic models can reuse. These are broad entry points, rather than an exhaustive module index:

| Area | Selected topics |
| --- | --- |
| Game theory | [Strategic and Bayesian games](MathEconLib/GameTheory/), pure and mixed Nash equilibria, [Nash equilibrium under action translation](MathEconLib/GameTheory/Strategic/Basic.lean) |
| Mechanism design and auctions | [Mechanisms](MathEconLib/Mechanism/), [induced strategic](MathEconLib/Mechanism/Core/Strategic.lean) and [Bayesian games](MathEconLib/Mechanism/Core/Bayesian.lean), [incentive compatibility and payment identities](MathEconLib/BidderProblem/), [revenue equivalence and auction formats](MathEconLib/Auction/) |
| Choice and matching | [Choice functions and substitutability](MathEconLib/Choice/), [matching with contracts and stable outcomes](MathEconLib/Matching/) |
| Revealed equilibrium | [Finite Afriat rationalization](MathEconLib/RevealedPreference/), [Brown–Matzkin equilibrium inequalities](MathEconLib/RevealedPreference/Equilibrium.lean), a [classical welfare implication](MathEconLib/RevealedPreference/EquilibriumWelfare.lean), and a [verified observable equilibrium axiom](MathEconLib/RevealedPreference/EquilibriumElimination.lean); [assumptions and source scope](docs/RevealedEquilibrium.md) |
| General equilibrium | [Finite pure-exchange equilibrium existence](MathEconLib/GeneralEquilibrium/PureExchange.lean) for continuous, convex, strongly monotone preferences and strictly positive individual endowments, allowing multivalued demand |
| Revealed preference | [Finite Afriat rationalization](MathEconLib/RevealedPreference/Afriat.lean), [Reny’s infinite-data characterization](MathEconLib/RevealedPreference/InfiniteAfriat.lean), [WGARP and finite coherent coalitional multi-utility](docs/WGARP.md), observed choices through the existing choice API |
| Comparative statics | [The Milgrom–Shannon characterization of monotone comparative statics](MathEconLib/ComparativeStatics/MilgromShannon.lean), in the [strong set order](MathEconLib/ForMathlib/Order/StrongSetOrder.lean) |
| Pricing | [Single-parameter choice](MathEconLib/Pricing/SingleParameter/), [value distributions, posted-price optimality, and comparative statics](MathEconLib/Pricing/ValueDistribution/) |
| Mathematical foundations | [Probability](MathEconLib/Probability/), [order statistics](MathEconLib/Statistics/), and supporting [analysis, order, and fixed-point results](MathEconLib/ForMathlib/) |

The WGARP characterization covers Theorem 1(i), (ii), and (iv) of Aguiar, Hjertstrand, Serrano, and Evren (2026), *[A Rationalization of the Weak Axiom of Revealed Preference](https://arxiv.org/abs/1906.00296v2)*, using a finite coherent-CMU normal form. Utility-difference bridges recover ordinary utility choice and rationalization; see the [WGARP API migration notes](docs/WGARP.md#api-migration) for the direct `WGARP` and `SignAsymmetric` names.

Browse the [source tree](MathEconLib/) for individual modules and their statements, or see [the architecture overview](docs/BeginnersManual.md#appendix-b--how-matheconlib-is-organised) for how the pieces fit together. See the [API reference](https://mathecon.dev/docs/) for generated documentation of every public declaration and the [signature index](https://mathecon.dev/docs/signatures/README.md) for a plain-Markdown listing of declaration signatures by module.

## Selected examples and applications

- **Econometrics: [instrumental variables with bounded exclusion violations](MathEconLibExamples/Econometrics/BoundedExclusion.lean).** With a binary instrument and a nonzero first stage, the slopes compatible with a mean exclusion violation of at most `δ` form the interval centred on the Wald ratio with half-width `δ / |ΔP|`. A four-observation demand sample is point-identified at `−2` under exact exclusion and first admits a zero slope at `δ = 2`; see the [note](docs/BoundedExclusion.md).
- **Econometrics: [the local average treatment effect](MathEconLibExamples/Econometrics/LATE.lean).** If a binary instrument is independent of the potential treatments and outcomes and there are no defiers, the first stage is the share of compliers; if that share is positive, the Wald ratio is their average treatment effect (Imbens–Angrist). A checked experiment has Wald ratio `2` but average effect `1`, and a population with one defier has a positive effect for every unit but Wald ratio `−1`.
- **Econometrics: [the Frisch–Waugh–Lovell theorem](MathEconLibExamples/Econometrics/FrischWaughLovell.lean).** In any real inner product space and with no rank condition, the coefficients on `x₂` in a regression on `x₁` and `x₂` are exactly the coefficients from regressing residualized `y` on residualized `x₂`, with the same residuals. With an intercept this is the slope on demeaned data, checked as `7 / 2` on a three-observation sample.
- **Game theory: [matching pennies](MathEconLibExamples/GameTheory/MatchingPennies.lean).** A worked example with no pure Nash equilibrium and a unique mixed equilibrium in which both players randomize uniformly.
- **General equilibrium: [two households with linear preferences](MathEconLibExamples/GeneralEquilibrium/PureExchange/Linear.lean).** Applies the preference-based existence theorem and verifies two distinct optimal bundles on the same full budget, illustrating that ordinary convexity permits demand ties. A [zero-income boundary example](MathEconLibExamples/GeneralEquilibrium/PureExchange/ZeroIncome.lean) shows why the capped-demand closed-graph argument requires positive limiting wealth.
- **Matching: [a random-preference benchmark](MathEconLibExamples/Matching/RandomPreferences.lean).** In a two-by-two marriage market with independent uniform complete strict rankings, executable proposer deferred acceptance gives an expected average partner rank of `5/4`, with rank 1 best. This is an exact finite calculation of ordinal positions.
- **Mechanism design: [posted-price games](MathEconLibTest/Mechanism/PostedPriceGames.lean).** Checked examples derive truthful dominance and Nash equilibrium from DSIC, calculate purchase payoffs, and verify agreement with the induced Bayesian game at fixed true types. A separate [interdependent-values example](MathEconLibTest/Mechanism/TruthfulNash.lean) shows that truthful Nash equilibrium at every true type profile need not imply DSIC.
- **Pricing: [posted prices with uniform buyer values](MathEconLib/Pricing/ValueDistribution/UniformPricing.lean).** Optimal pricing within the value-support interval and comparative statics, with [concrete checked applications](MathEconLibTest/Pricing/ValueDistribution/Examples.lean), including the optimal price of `1/2` for uniform values on `[0, 1]` and zero seller continuation value. A [grid certificate](MathEconLib/Pricing/ValueDistribution/UniformPricingGrid.lean) takes a finite grid of prices inside the value interval `[a, b]` that covers it within `δ`, and bounds above by `L * δ` the profit lost by posting the best grid price instead of the optimal price; when the stationary price `(b + r) / 2` lies in `[a, b]`, the loss at a feasible price `q` is exactly `(p* - q)^2 / (b - a)`, so the grid loses at most `δ^2 / (b - a)`, with a [checked four-price example](MathEconLibExamples/Pricing/ValueDistribution/UniformPricingGrid.lean).
- **Comparative statics: [the Milgrom–Shannon characterization](MathEconLib/ComparativeStatics/MilgromShannon.lean).** For real-valued objectives, maximizers rise in the strong set order as the parameter and the feasible set rise exactly when the objective is quasisupermodular and has the single crossing property (Milgrom and Shannon, 1994, Theorem 4). [Boundary examples](MathEconLibTest/ComparativeStatics/Counterexamples.lean) apply necessity and show that each clause is needed. A [checked application](MathEconLibExamples/ComparativeStatics/UniformPricing.lean) shows that the optimal uniform posted price cannot fall when the buyer's value interval and the seller's continuation value rise, even though the feasible price interval moves with them.
- **Revealed preference: [infinitely many observations with a free good](MathEconLibExamples/RevealedPreference/RenyInfinite.lean).** A concrete dataset has infinitely many distinct choices and includes zero income. Applying Reny's characterization yields a nondecreasing, quasiconcave, semistrictly increasing utility rationalization, with strict preference over strictly cheaper alternatives.
- **Price theory: [a Becker-inspired model of crime](MathEconLibExamples/Pricing/SingleParameter/BeckerCrime.lean).** A stylized risk-neutral choice model treats the expected sanction as a price, deriving a cutoff rule, individual deterrence results, and aggregate crime under a fixed distribution of net gains.
- **Revealed equilibrium: [rationalizable and refutable markets](MathEconLibExamples/RevealedEquilibrium.lean).** A joint Afriat certificate yields regular utility-maximizing equilibrium and satisfies the observable generalized axiom. A second two-consumer market clears and exhausts budgets at each observation, but every joint allocation violates GARP and the same observable axiom fails. The certificate also yields weighted welfare maximization and Pareto efficiency of the first allocation. The second is Pareto efficient for sum-of-goods utilities, showing that Pareto efficiency alone does not imply GARE. The ordinal/linear-feasibility strategy has prior art in Brown–Kannan; priority of the exact observable presentation remains open.
- **Revealed preference: [WGARP with a three-observation cycle](MathEconLibExamples/RevealedPreference/WGARP.lean).** Exact data satisfy WGARP and admit a finite coherent-CMU rationalization and regular numerical preference choices, while violating GARP and excluding regular utility rationalization. Further examples retain expenditure ties and rule out rationalization of a binary violation.

Worked demonstrations live in [`MathEconLibExamples/`](MathEconLibExamples/); reusable developments live in the core library, with API and regression checks in [`MathEconLibTest/`](MathEconLibTest/).

The all-purchase welfare API includes actual expected edition welfare, its variance penalty,
and an editions-only Cournot Nash equilibrium with nonnegative purchases; see
`MathEconLib/Auction/AllPurchase/WelfareDecomposition.lean`.

The interior all-purchase pricing results connect actual expected quantity and seller profit
to the distribution-based all-pay moment under explicit strategy conditions. They do not
establish equilibrium existence at other prices. See `docs/AuctionReferences.md` for sources.

## Contributing

Contributions of definitions, proofs, worked applications, and documentation are welcome. Start with the [design principles](DESIGN.md) and [contribution guidelines](CONTRIBUTING.md), which explain where developments belong and when a design discussion is needed.

Browse [open issues](https://github.com/matheconlib/matheconlib/issues) for ongoing work, or look for a [good first issue](https://github.com/matheconlib/matheconlib/issues?q=is%3Aissue+state%3Aopen+label%3A%22good+first+issue%22).

For questions, early ideas, and public project coordination, use [GitHub Discussions](https://github.com/matheconlib/matheconlib/discussions).

Have you built something using MathEconLib, or would you like to get involved? Reach out at [contact@mathecon.dev](mailto:contact@mathecon.dev).

## License

MathEconLib is released under the [Apache License 2.0](LICENSE).
