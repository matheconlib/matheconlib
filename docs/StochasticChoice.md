# Finite random utility on observed menus

Fix a finite nonempty set of alternatives. On each observed nonempty menu, the data specify a
lottery over its members. One distribution over strict rankings must account for every observed
menu. Four representations give equivalent population restrictions.

| Representation | What to check |
| --- | --- |
| Ranking mixture (V) | The observed probabilities are a convex combination of the deterministic ranking profiles on the observed menus. |
| Observable scores (H) | For every signed reward on menu–alternative pairs, the expected observed reward is at most the best single ranking's reward. |
| Subset flow | One nonnegative unit flow on the subset graph reproduces the probabilities on all observed menus. |
| Block–Marschak | With all menus observed, every Block–Marschak coefficient is nonnegative. On a partial domain, one normalized completion must satisfy the full set of inequalities. |

For a nonempty finite dictionary, the H representation specializes the supporting-halfspace
description of its convex hull. [Stoye (2019)](https://arxiv.org/abs/1810.10604)

In the finite menu setting this also has the classical ARSP
interpretation of McFadden and Richter. Repeating an event assigns it a nonnegative integer
reward. No sequence of events can record more expected successes than the maximum achieved by
one admissible type. Normalization within each menu lets one shift a separating rational score and
clear its denominators to obtain such a trial sequence. De Finetti's betting interpretation
prices event claims at the observed probabilities and settles every claim against the same
type. A separating score gives a portfolio with strictly positive net payoff in every admissible
state. The library proves both the signed-score characterization and its no-sure-gain corollary,
`Probability.FiniteMixture.isMixture_iff_noSureGain`. [McFadden (2005), Theorem 3.3](https://eml.berkeley.edu/wp/mcfadden0204/stochastic.pdf) · [Clark (1996)](https://doi.org/10.1007/BF01212189)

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
coefficient. The lottery over whole paths can still be nonunique. For observations on a subset
of menus, the equations form a linear feasibility test with auxiliary edge variables. The
graph uses $2^n$ nodes and $n2^{n-1}$ edges on $n$ alternatives.
[Falmagne (1978)](https://doi.org/10.1016/0022-2496(78)90048-2) · [Fiorini (2004)](https://doi.org/10.1016/j.jmp.2003.11.003) · [Turansick (2025), Section 3](https://arxiv.org/abs/2303.14249)

## Using the library

| Task | Import and declaration |
| --- | --- |
| Test a finite dictionary with any observable scores | `MathEconLib.Probability.FinDist.ObservableMixture`, `Probability.FiniteMixture.isMixture_iff_scores_allow_empty` |
| Restrict or pool measurements while retaining the same type distribution | `MathEconLib.Probability.FinDist.AffineObservation`, `Probability.FiniteMixture.Affine.isMixture_observe_iff` |
| Test the Block–Marschak inequalities | `MathEconLib.Choice.Stochastic.RandomUtility`, `Choice.Stochastic.RandomUtility.fullMenu_iff_blockMarschak` |
| Recover a unit flow for an observed menu family | `MathEconLib.Choice.Stochastic.Flow`, `Choice.Stochastic.RandomUtility.Flow.partialMenu_iff_flow` |
| Compute the score bound by subset recursion | `MathEconLib.Choice.Stochastic.RankingPaths`, `Choice.Stochastic.RankingPaths.commonMixture_iff_bellman` |

Declaration names in the table are relative to `MathEconLib`. The finite-mixture and affine
modules depend only on the probability layer and Mathlib. The generic path theorem
`Probability.PathScores.isMixture_iff_pathPotentials` requires coverage in both directions:
every type must produce a complete path's observable vector and every complete path must
produce a type's vector. The stochastic choice application proves those conditions for subset
deletion. For Kitamura–Stoye patch data, a path would instead need to encode a rational demand
type across **budgets**. One can use a prefix tree of the rational demand matrix; any smaller
graph requires its own coverage proof. [Kitamura and Stoye (2018), Theorems 3.1 and 4.1](https://kitamura.sites.yale.edu/sites/default/files/files/ecta14478_publication%20version.pdf)

The [worked example](../MathEconLibExamples/Choice/StochasticFlow.lean) chooses option one over
zero on their pair, then chooses zero when option two enters. Its Block–Marschak coefficient for
zero on the pair is $-1$, and the same rule admits no unit flow. A point mass on a fixed ranking
in the example admits a unit flow on every observed menu family.

The ranking adapter uses the existing Apache-2.0 Lean proofs of Arthur Freitas Ramos, David
Barros Hulak, and Ruy Jose Guerra Barretto de Queiroz for Möbius inversion and path
decomposition. Lake pins their project at the revision linked below. Only its theorem modules
are imported. [Pinned Falmagne formalization](https://github.com/Arthur742Ramos/falmagne-block-marschak-lean/tree/e6078b9b11af9010386207890fb79b792617e65e)
