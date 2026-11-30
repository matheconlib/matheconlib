# Recovering production possibilities from profits

For an arbitrary technology $Y$ in a real locally convex commodity space, the intersection of all its valid continuous linear price bounds is exactly the closed convex hull of $Y$.

$$
\bigcap_{(p,b):\,p(y)\le b\ \forall y\in Y} \{x:p(x)\le b\}
=\overline{\operatorname{conv}}(Y).
$$

The bounds use real-valued continuous linear prices of any sign. A direction in which revenue is unbounded supplies no finite bound. A technology equals this intersection if and only if it is closed and convex. This characterization also covers prices at which profit has no maximizer. With a restricted family of valid bounds, recovery is exact if and only if every exterior net output violates at least one member of that family. [General recovery theorem](../MathEconLib/Production/Recovery.lean)

## Observed prices and profits at a fixed productivity type

Fix a productivity type and any restricted quantities. At observed prices $p_t$, let $v_t$ be the firm's attained restricted profit. Each observation rules out any net output $y$ with $p_t(y)>v_t$. Their intersection $H=\{y : p_t(y)\le v_t\text{ for every }t\}$ is the largest set consistent with these bounds. A technology generates the reported profits exactly when it lies inside $H$ and meets every observed supporting hyperplane. With sparse prices, $H$ can have recession directions excluded by the model. For a nonempty finite sample in finite dimension with monotone prices, the test constructs a closed, convex, free-disposal technology with a coordinatewise upper bound whenever the candidate netputs pass the own- and cross-price inequalities. [Observed profits](../MathEconLib/Production/ProfitObservations.lean) · [Finite rationalization](../MathEconLib/Production/FiniteTechnology.lean)

For a nonempty closed convex technology with free disposal satisfying the paper's recession condition, the observed intersection equals the actual technology if the interior of the closure of the positive multiples of the observed prices is the strictly positive orthant. Normalizing prices therefore costs no information about their directions. In finite data a proposed counterfactual price, profit and netput can also be tested jointly with unknown baseline netputs by the same inequalities. These results cover Theorem 3 and the fixed-type construction in Proposition 1. They take the conditional profits as given. Identification from noisy profits, latent productivity and price proxies is an earlier econometric step in the paper. The Lean recession condition uses the sup norm on finite vectors. [Rich-price identification](../MathEconLib/Production/RichPrices.lean) · [Counterfactual feasibility](../MathEconLib/Production/CounterfactualProfit.lean) · [Aguiar, Kashaev and Allen (2023)](https://doi.org/10.1016/j.jeconom.2022.06.007)
