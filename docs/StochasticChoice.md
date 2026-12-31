# Finite random utility on observed menus

Fix a finite nonempty set of alternatives. The data give choice probabilities on each
observed nonempty menu. Each ranking chooses its best available alternative. Can one
distribution over rankings reproduce every observed menu's probabilities? Its weights
can represent population shares even when each person chooses deterministically.
Four representations give equivalent population restrictions.

| Representation | What to check |
| --- | --- |
| Ranking mixture (V) | The observed probabilities are a convex combination of the deterministic ranking profiles on the observed menus. |
| Observable scores (H) | For every signed reward on menu–alternative pairs, the expected observed reward is at most the best single ranking's reward. |
| Subset flow | One nonnegative unit flow on the subset graph reproduces the probabilities on all observed menus. |
| Block–Marschak | With all menus observed, every coefficient for an alternative $x \in A$ must be nonnegative. On a partial domain, one normalized completion must match all observations and have nonnegative coefficients for every menu $A$ and every $x \in A$. |

For a nonempty finite dictionary, the H representation specializes the supporting-halfspace
description of its convex hull. [Stoye (2019)](https://arxiv.org/abs/1810.10604)

Lean proves the signed-score characterization and its no-sure-gain corollary,
`Probability.FiniteMixture.isMixture_iff_noSureGain`. The integer-trial formulation below is
the classical ARSP interpretation of McFadden and Richter. Repeating an event assigns it a nonnegative integer
reward. No sequence of events can record more expected successes than the maximum achieved by
one admissible type. Normalization within each menu lets one shift a separating rational score and
clear its denominators to obtain such a trial sequence. De Finetti's betting interpretation
prices event claims at the observed probabilities and settles every claim against the same
type. A separating score gives a portfolio with strictly positive net payoff in every admissible
state. [McFadden (2005), Theorem 3.3](https://eml.berkeley.edu/wp/mcfadden0204/stochastic.pdf) · [Clark (1996)](https://doi.org/10.1007/BF01212189)

## How the flow recovers choice

A ranking removes alternatives from best to worst. The edge from $S$ to $S\setminus\{x\}$ carries
the mass $f(S,x)$ of rankings for which the alternatives weakly worse than $x$ are exactly $S$.
One unit leaves the full set. Flow is conserved at each interior subset, and one unit reaches
the empty set. For each observed menu $A$ and $x\in A$, require

$$
p(x\mid A)=\sum_{S\supseteq A}f(S,x).
$$

A ranking chooses $x$ from $A$ precisely when every member of $A$ is still present on removing
$x$. Conversely, decomposing a feasible flow into paths gives a common ranking lottery.
On the full domain, Möbius inversion identifies each edge flow with its Block–Marschak
coefficient. Only $x \in A$ defines an edge out of $A$. The formula also returns values
off the menu. For example, with one alternative chosen for sure, its coefficient at the
empty set is $-1$. The lottery over whole paths can still be nonunique. For observations on a subset
of menus, the equations form a linear feasibility test with auxiliary edge variables. The
graph uses $2^n$ nodes and $n2^{n-1}$ edges on $n$ alternatives.
[Falmagne (1978)](https://doi.org/10.1016/0022-2496(78)90048-2) · [Fiorini (2004)](https://doi.org/10.1016/j.jmp.2003.11.003) · [Turansick (2025), Section 3](https://arxiv.org/abs/2303.14249)

Regularity follows from nonnegativity of the edge weights. For two observed menus
$A\subseteq B$ and $x\in A$, the sum for $p(x\mid B)$ runs over a subset of the terms
in $p(x\mid A)$, so $p(x\mid B)\le p(x\mid A)$.

## Using the library

| Task | Import and declaration |
| --- | --- |
| Represent a point in a real module as one expectation | `MathEconLib.Probability.FinDist.Convex`, `Probability.FinDist.exists_expect_eq_iff_mem_convexHull` |
| Test a finite dictionary with any observable scores | `MathEconLib.Probability.FinDist.ObservableMixture`, `Probability.FiniteMixture.isMixture_iff_forall_exists_dot_ge` |
| Restrict or pool measurements while retaining the same type distribution | `MathEconLib.Probability.FinDist.AffineObservation`, `Probability.FiniteMixture.Affine.isMixture_observe_iff` |
| Test strict rankings on any observed menu family | `MathEconLib.Choice.Stochastic.RankingScores`, `Choice.Stochastic.RandomUtility.partialMenu_iff_scores` |
| Test the Block–Marschak inequalities | `MathEconLib.Choice.Stochastic.RandomUtility`, `Choice.Stochastic.RandomUtility.fullMenu_iff_blockMarschak` |
| Recover a unit flow for an observed menu family | `MathEconLib.Choice.Stochastic.Flow`, `Choice.Stochastic.RandomUtility.Flow.partialMenu_iff_edgeFlow` |
| Derive regularity on nested observed menus | `MathEconLib.Choice.Stochastic.Flow`, `Choice.Stochastic.RandomUtility.Flow.regularity_of_commonMixture` |
| Characterize the score bound by subset recursion | `MathEconLib.Choice.Stochastic.RankingPaths`, `Choice.Stochastic.RankingPaths.commonMixture_iff_bellman` |

Declaration names in the table are relative to `MathEconLib`. The finite-mixture and affine
modules depend only on the probability layer and Mathlib. The generic path theorem
`Probability.PathScores.isMixture_iff_pathPotentials` requires coverage in both directions:
every type must produce a complete path's observable vector and every complete path must
produce a type's vector. The stochastic choice application proves those conditions for subset
deletion. Its Bellman value is noncomputable in Lean. The theorem identifies the attained
score bound and characterizes it by subset recursion. For Kitamura–Stoye patch data, a path
would instead need to encode a rational demand type across **budgets**. One can use a prefix tree of the rational demand matrix; any smaller
graph requires its own coverage proof. [Kitamura and Stoye (2018), Theorems 3.1 and 4.1](https://kitamura.sites.yale.edu/sites/default/files/files/ecta14478_publication%20version.pdf)

The [worked example](../MathEconLibExamples/Choice/StochasticFlow.lean) chooses option one over
zero on their pair, then chooses zero when option two enters. Its Block–Marschak coefficient for
zero on the pair is $-1$. Observing just that pair and the triple already rules out a unit flow.
A second example uses only the three binary menus. A strict ranking can win at most two of
three cyclic comparisons. The order $0 \succ 1 \succ 2$ wins the first two and loses
the third, so the bound is sharp. The observed rule wins all three. A point mass on that
same order admits a unit flow on every observed menu family and passes every full-menu
Block–Marschak inequality for $x \in A$.

The public ranking is a duplicate-free list containing every alternative. Ranking choices and
the ranking-score theorem use this native interface. The Block–Marschak tests expose the
upstream coefficient `Falmagne.blockMarschak`. The adapter converts between the native
ranking lotteries and the upstream ranking laws. The proofs of Möbius inversion and path
decomposition come from the Apache-2.0 formalization by Arthur Freitas Ramos, David Barros
Hulak, and Ruy Jose Guerra Barretto de Queiroz.
The [original proof](https://github.com/Arthur742Ramos/falmagne-block-marschak-lean/tree/e6078b9b11af9010386207890fb79b792617e65e)
uses Lean 4.35.0-rc2. MathEconLib pins the
[compatibility fork](https://github.com/vaguiarl/falmagne-block-marschak-lean/tree/841db4ad57a9c9235f85fcc0e5e548a337c66496)
to use Lean 4.36.0 and Mathlib `fc4f59e`. The port updates three strong-induction case names
and preserves the theorem statements. The changes are proposed in
[upstream PR #1](https://github.com/Arthur742Ramos/falmagne-block-marschak-lean/pull/1).

When an upstream revision supports this toolchain, switch the URL and commit in
`lakefile.toml` together, refresh the manifest, and check both import boundaries and
the worked menu examples.

```sh
lake build +MathEconLib.Choice.Stochastic.FalmagneAdapter \
  +MathEconLibTest.Choice.RankingScorePublicImport \
  +MathEconLibTest.Choice.StochasticPublicImport \
  +MathEconLibExamples.Choice.StochasticFlow
```
