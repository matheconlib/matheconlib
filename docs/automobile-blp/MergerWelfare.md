# When can better pricing after a merger benefit consumers?

Two independent firms sell substitutes. A merger gives one owner control of
both prices. The owner may also have a better pricing system. Compare three
outcomes before attributing any gain to common ownership.

* **Independent firms today.** Fix a pre-merger equilibrium and call its
  expected consumer surplus $B$.
* **Common ownership with unchanged pricing noise.** This isolates the
  change in incentives under the chosen normalization.
* **Common ownership with lower noise.** This gives the full counterfactual.
  If the firms can improve separately, compare that fourth outcome as well.

[The Lean example](../../MathEconLibExamples/Econometrics/QuantalPricing/MergerComparison.lean)
uses the [same mixed-logit evaluator](QuantalPricing.md) at every price vector.
Consumers benefit from the merger precisely when the gain from better pricing
exceeds the loss from common ownership. The example gives an explicit bound,
a unique break-even noise level when a gain is possible, and a region where
no improvement suffices.

## A numerical example with exact comparisons

Each product costs 1 to produce and can be priced at 3 or 4. There is a unit
mass of consumers. The outside attraction is 1. Each product has attraction
$h>0$ at 3 and $h/2$ at 4. Let $h=1/4$. Start with independent firms and
noise $\sigma=1/10$ in profit units. The improved technology reduces noise
to $\tau=1/30$.

| Ownership and pricing | Expected price per product | Consumer surplus | Combined operating profit |
| --- | ---: | ---: | ---: |
| Separate, original | 3.3505 | 0.4955 | 0.6447 |
| Joint, original | 3.4186 | 0.4778 | 0.6403 |
| Joint, improved | 3.2773 | 0.5145 | 0.6494 |
| Separate, improved | 3.1382 | 0.5500 | 0.6582 |

Better joint pricing more than offsets the consumer loss from the change in
ownership. **The source of the improvement matters.** If both firms could
adopt the better technology separately, consumers would prefer that outcome.
The common owner has less incentive to undercut the other product.

The decimals illustrate the symmetric independent equilibrium. The
[Lean tests](../../MathEconLibTest/Econometrics/MergerWelfare.lean) prove
the consumer comparisons and the increase in combined profit from row one
to row three for every selected independent equilibrium, using exact inputs.
They do not certify the rounded numbers. Profit excludes implementation
costs, and the entropy term does not count as consumer surplus or cash flow.

## How to reproduce the calculation

For a price vector $a$, write $z_i=h$ at 3 and $z_i=h/2$ at 4. Shares are
$z_i/(1+z_1+z_2)$. The [market](../../MathEconLibExamples/Econometrics/QuantalPricing/MergerMarket.lean)
sets the price coefficient to $\log 2$ and nonprice utility to
$\log h+3\log 2$. Use the following consumer and operating profit functions.

$$
W(a)=\frac{\log(1+z_1+z_2)}{\log 2},\quad
\pi_i(a)=(a_i-1)\frac{z_i}{1+z_1+z_2},\qquad
\Pi(a)=\pi_1(a)+\pi_2(a).
$$

| Prices | Combined operating profit | Consumer surplus |
| --- | ---: | ---: |
| $(3,3)$ | $4h/(1+2h)$ | $\log(1+2h)/\log 2$ |
| $(3,4)$ or $(4,3)$ | $7h/(2+3h)$ | $\log(1+3h/2)/\log 2$ |
| $(4,4)$ | $3h/(1+h)$ | $\log(1+h)/\log 2$ |

For the symmetric separate-firm rows, let $d_j=\pi_1(3,j)-\pi_1(4,j)$.
Bisect the following scalar equation on $[0,1]$ for the probability $x$ of
price 4, using the row's noise $s$.

$$
x=\frac{1}{1+\exp(((1-x)d_3+x d_4)/s)}.
$$

Average over the product of the two Bernoulli distributions. For joint
ownership average directly over **four** portfolios. The mixed portfolios
are distinct actions and each has positive mass. The joint law is

$$
q_s(a)=\frac{\exp(\Pi(a)/s)}{\sum_b \exp(\Pi(b)/s)}.
$$

[`policy_iff`](../../MathEconLibExamples/Econometrics/QuantalPricing/MergerPrecision.lean)
derives this law from maximizing expected profit plus $s$ times Shannon
entropy over lotteries on complete price vectors. A joint lottery allows
correlated product prices. We keep the same profit units, product menu,
demand and costs. The equal-noise comparison charges the same entropy
coefficient to a portfolio decision and to each separate firm's decision.
This normalization is an assumption. A change in profit scale, menu or error
structure can also affect the dispersion of prices.

## Two different thresholds

**The effect of better optimization under common ownership.** Consumer surplus
always falls when a price rises. The differences in joint profit between
adjacent rows of the table are

$$
\Pi_{33}-\Pi_{34}=\frac{h(1-2h)}{(1+2h)(2+3h)},\qquad
\Pi_{34}-\Pi_{44}=\frac{h(1-2h)}{(1+h)(2+3h)}.
$$

For any strict reduction in positive noise, expected joint profit increases
whenever $h\ne 1/2$. Expected consumer surplus increases **if and only if**
$h<1/2$. Above one half it falls. At equality all four profits equal one
and the joint lottery stays uniform. These are `profits_gain`,
`consumers_gain_iff`, `consumers_lose` and `policy_half`.

**A test in terms of sales.** In this example, let $s_0$ be one minus
the sum of the two products' shares conditional on prices $(3,3)$.
The theorem `consumer_rescue_iff_outside` says a reduction in noise can
make consumers better off than before the merger if and only if
**more than half the market still chooses the outside option at the two
low prices**. Here $s_0=1/(1+2h)$, so $s_0>1/2$ is equivalent to $h<1/2$.
Cutting a price attracts enough buyers to make the cut profitable even
after accounting for sales lost on the other product. The threshold uses
the outside share at a particular price vector. Averaging across observed
prices can give a different answer.

**The effect of the merger relative to independent firms.** At the original
noise $\sigma>0$, let $B$ come from any one independent logit QRE. Write
$C(s)=E_{q_s} W$. The [comparison theorems](../../MathEconLibExamples/Econometrics/QuantalPricing/MergerComparison.lean)
give the following conclusions.

1. `ownership_loss` proves $C(\sigma)<B$ for every $h>0$.
2. For $0<h<1/2$, `merger_cutoff` gives a unique break-even noise $c$. For every $\tau>0$ it satisfies

   $$
   \frac{1-2h}{1+2h}\sigma < c < \sigma,\qquad
   C(c)=B,\qquad C(\tau)>B\ \Longleftrightarrow\ \tau<c.
   $$

   By `fraction_eq_outside`, the lower bound is $(2s_0-1)\sigma$.
   At this noise level `simultaneous_gains` proves a strict gain for
   consumers and for the firms combined. In the numerical example
   $s_0=2/3$, so cutting noise to one third of its old value suffices.
   This can be conservative. Bisection of $C(c)=B$ gives
   $c\approx0.05265$, versus the sufficient $1/30\approx0.03333$.

3. For $h\ge1/2$, `no_rescue` proves $C(\tau)<B$ for **every**
   $0<\tau\le\sigma$. This includes $h=4$ in the original
   [two-price market](QuantalPricing.md#solve-the-two-price-market).
4. `merger_rescue_iff` characterizes when some improvement raises both
   consumer surplus and profit. `independent_alternative` shows why a
   case for the merger must explain why the same improvement is unavailable
   under separate ownership.

The cutoff depends on the selected benchmark $B$. Each theorem is valid for
every choice of the independent equilibrium. The explicit sufficient bound
works for all of them at once.

### Why the comparisons hold

At a rival price of 3 or 4 the independent firm's incentives to reduce its
own price are respectively

$$
d_3=\frac{h}{(1+2h)(2+3h)},\qquad
d_4=\frac{h(2-h)}{2(2+3h)(1+h)}.
$$

[MergerMargins](../../MathEconLibExamples/Econometrics/QuantalPricing/MergerMargins.lean)
proves that each joint incentive is strictly below **both** private
incentives, even at different rival prices. This captures the revenue lost
on the other product. Averaging the private incentive over the rival's
equilibrium prices preserves the comparison. At equal noise the merged
owner therefore has smaller conditional odds of posting the low price
for each product, at either price of the other product.

Below one half, write $f=(1-2h)/(1+2h)$. Each joint incentive exceeds
$f$ times either private incentive. At noise $f\sigma$ the conditional
odds comparison reverses. [BinaryComparison](../../MathEconLibExamples/Econometrics/QuantalPricing/BinaryComparison.lean)
translates these conditional comparisons into expected welfare rankings
without requiring independent prices after the merger. Continuity and
strict monotonicity give the unique cutoff.

## What carries over to other markets?

The following results apply to any finite menu. They separate a test for
a particular change in pricing from a guarantee over an entire class of
possible decisions. $W_a$ may be a group's expected surplus at portfolio
$a$, provided it is fixed when we change the distribution over portfolios.

For example, let a mixed-logit market have size $M$, type weights $w_t$,
positive price sensitivities $\alpha_t$ and utilities $u_{tk}(a)$ before
the logit shocks. With outside utility normalized to zero and utility
linear in money, one choice of expected money-metric surplus is

$$
W_a=M\sum_t\frac{w_t}{\alpha_t}\log\left(1+\sum_k e^{u_{tk}(a)}\right).
$$

The general theorems take the welfare index as an input. The worked
market evaluates its one-type specialization.

### Any two laws, including correlated prices

Let $p$ and $q$ be the joint owner's laws before and after improving its
pricing system. For an arbitrary pre-merger benchmark $B$, define

$$
S(p,q;W)=\sum_{a,b}(q_a p_b-p_a q_b)(W_a-W_b).
$$

[`shift_eq` and `merger_gain_iff`](../../MathEconLibExamples/Econometrics/QuantalPricing/MergerWelfare.lean)
give the exact accounting test

$$
E_q W-B=(E_p W-B)+\tfrac12 S(p,q;W),\qquad
E_q W>B\ \Longleftrightarrow\ S(p,q;W)>2(B-E_p W).
$$

This identity works with zero probabilities. It requires the counterfactual
laws as inputs. It does not recover them from observed prices.

With logit pricing, the sign of each pairwise shift follows from the
change in the scaled profit gap. For a fixed profit table, lowering noise
helps if every surplus-improving pair also weakly raises profit and at least
one such pair strictly raises profit. `precision_gain` proves this sufficient
condition. The sum above also allows gains and losses across pairs to offset.

### If only expected profit is known to improve

[`profit_only_iff_affine`](../../MathEconLibExamples/Econometrics/QuantalPricing/RobustWelfare.lean)
is sharp. On a fixed finite menu, every weak increase in expected profit
under **arbitrary** changes of lottery guarantees a weak increase in expected
consumer surplus exactly when

$$
W_a=b+m\Pi_a\quad\text{for every }a,\qquad m\ge 0.
$$

To see necessity, mix the lowest- and highest-profit actions to match each
action's profit. Equal expected profits force equal expected surplus in both
directions. The line between the two extremes must therefore contain every
action. Ordering the pure actions alone imposes a weaker restriction.

### Any finite joint logit menu, including profit ties

At precision $t=1/\tau>0$, hold profits fixed and compare with the benchmark
$B$. The denominator of the logit law is positive, so the necessary and
sufficient test at **this** precision is

$$
\sum_a (W_a-B)e^{t\Pi_a}>0.
$$

For a test covering **all sufficiently high precisions**, group portfolios
by profit and compute

$$
D(r)=\sum_{a:\Pi_a=r}(W_a-B).
$$

Read levels from highest to lowest, skipping zeros. A strict eventual gain
occurs if and only if the first nonzero $D(r)$ is positive. If all levels
cancel, expected consumer surplus equals $B$ at every precision. In
particular, a unique most profitable portfolio with surplus exactly $B$
leaves the sign to lower profit levels. A test based only on the limiting
choice would miss that case.

[ProfitTier](../../MathEconLibExamples/Econometrics/QuantalPricing/ProfitTier.lean)
factors out the leading exponential.
[PrecisePricing](../../MathEconLibExamples/Econometrics/QuantalPricing/PrecisePricing.lean)
proves `exact_gain_iff` and `eventual_gain_iff`. For a merger with outside
rivals whose behavior changes with precision, their responses can change the
profit table itself. The fixed-table test then needs further justification.

## What data identify a change in optimization?

Orient a pre-merger and a post-merger pair so the known profit gaps
$\Delta\pi_0,\Delta\pi_1$ are positive. Let $\ell_0,\ell_1$ be the
corresponding log probability ratios. Pre-merger profits average over
opponents. Joint profits compare complete portfolios. [MergerOdds](../../MathEconLibExamples/Econometrics/QuantalPricing/MergerOdds.lean)
gives an exact test conditional on both logit fits,

$$
\tau<\sigma\quad\Longleftrightarrow\quad
\Delta\pi_1\ell_0<\Delta\pi_0\ell_1.
$$

`noise_fell_iff` verifies the required profit signs in the low-attraction
market. With all profits tied, even observing the entire choice law leaves
noise unidentified. A single realized price vector cannot supply the odds.
Demand, costs and profit units must be comparable. If costs are unknown,
the [rank test](QuantalPricing.md#identify-cost-and-noise-given-demand)
offers one route under its separate restrictions. Recovering a noise change
leaves open whether independent firms could have adopted the same technology.

For empirical motivation, [DellaVigna and Gentzkow (2017)](https://www.nber.org/papers/w23996)
study near-uniform prices within retail chains and estimate the profits
forgone relative to a different pricing benchmark. Their evidence motivates
examining pricing constraints. The noise change in this example is hypothetical.

## Check the results

```sh
lake build MathEconLibTest.Econometrics.MergerWelfare
```

The public namespace is `MathEconLib.Examples.Econometrics.QuantalPricing.Merger`.
All inputs for the example are specified above. No external data are required.
