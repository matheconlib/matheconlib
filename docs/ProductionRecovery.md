# Recovering production possibilities from profits

For an arbitrary technology $Y$ in a real locally convex commodity space, the intersection of all its valid continuous linear price bounds is exactly the closed convex hull of $Y$.

$$
\bigcap_{(p,b):\,p(y)\le b\ \forall y\in Y} \{x:p(x)\le b\}
=\overline{\operatorname{conv}}(Y).
$$

The bounds use real-valued continuous linear prices of any sign. A direction in which revenue is unbounded supplies no finite bound. A technology equals this intersection if and only if it is closed and convex. This characterization also covers prices at which profit has no maximizer. With a restricted family of valid bounds, recovery is exact if and only if every exterior net output violates at least one member of that family. [General recovery theorem](../MathEconLib/Production/Recovery.lean)

## Observed prices and profits at a fixed productivity type

Fix a productivity type and any restricted quantities. At observed prices $p_t$, let $v_t$ be the firm's attained restricted profit. Each observation rules out any net output $y$ with $p_t(y)>v_t$. Their intersection $H=\{y : p_t(y)\le v_t\text{ for every }t\}$ is the largest set consistent with these bounds. A technology generates the reported profits exactly when it lies inside $H$ and meets every observed supporting hyperplane. With sparse prices, $H$ can have recession directions excluded by the model. For a nonempty finite sample in finite dimension with monotone prices, the test constructs a closed, convex, free-disposal technology with a coordinatewise upper bound whenever the candidate netputs pass the own- and cross-price inequalities. [Observed profits](../MathEconLib/Production/ProfitObservations.lean) · [Finite rationalization](../MathEconLib/Production/FiniteTechnology.lean)

At a fixed productivity type, the Lean rich-price result specializes Theorem 3(iii) to strictly positive observed prices. The paper's ray-richness condition also permits observations on the boundary of the nonnegative orthant when the reported profits are attained. For a nonempty closed convex technology with free disposal satisfying the paper's recession condition, the observed intersection equals the actual technology if the interior of the closure of the positive multiples of the observed prices is the strictly positive orthant. For strictly positive observed prices this richness condition is equivalent to their rays being dense throughout the strictly positive orthant (`rich_iff`). Normalizing prices therefore costs no information about their directions. In finite data a proposed counterfactual price, profit and netput can also be tested jointly with unknown baseline netputs by the same inequalities. The finite feasibility results formalize the fixed-type construction in Proposition 1. They take the conditional profits as given. Identification from noisy profits, latent productivity and price proxies is an earlier econometric step in the paper. The recession condition says that asymptotic directions of the technology lie in the nonpositive orthant. The implementation normalizes using the finite-vector sup norm; in finite dimension this geometric condition is independent of the chosen norm. [Rich-price identification](../MathEconLib/Production/RichPrices.lean) · [Counterfactual feasibility](../MathEconLib/Production/CounterfactualProfit.lean) · [Aguiar, Kashaev and Allen (2023)](https://doi.org/10.1016/j.jeconom.2022.06.007)

`RichPrices.profit` uses the totalized real supremum. For empty or unbounded
revenue sets it can return zero, which is not an economic profit value.
`IsProfit` specifies a finite least upper bound; nonemptiness, closedness and
recession ensure attainment at strictly positive prices. A zero price coordinate
can leave an escaping direction unpriced. `attainsProfit_of_recession`
connects these assumptions to the firm interface, while
`profit_eq_of_attainsProfit` identifies any attained value with the supremum
without recession or topological assumptions.

The [checked recovery examples](../MathEconLibExamples/Production/Recovery.lean)
recover coordinatewise capacity technologies from all strictly positive prices. Capacities
`(1,0)` and `(0,1)` both earn one at `(1,1)`, but earn two and one at `(2,1)`.
A separate application of the finite counterfactual test constructs an admissible
technology for the first counterfactual. These are deterministic model examples;
no statistical identification or empirical calibration is asserted.

## Scalar counterfactual profits

For finite data and finitely many goods with monotone prices, a proposed profit $w$
at price $q$ is feasible exactly when some netput in the baseline envelope has value
$w$ at $q$ and each observed face contains a netput valued at most $w$ at $q$.
The rationalizing technology may depend on $w$. In the two-good example, every
real $w$ is feasible at $(2,1)$ given only profit one at $(1,1)$. The netput
$(w-1,2-w)$ witnesses both tests.
[Scalar counterfactual theorem](../MathEconLib/Production/CounterfactualProfit.lean)
