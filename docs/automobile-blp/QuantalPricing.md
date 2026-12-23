# One demand system, four pricing rules

What changes when the products, consumers and costs stay fixed? In the
[two-price example](../../MathEconLibExamples/Econometrics/QuantalPricing/MarketExample.lean),
independent firms can both charge 3 or both charge 4. A single owner chooses
4 for both products. With logit errors in pricing, the same industry has one
equilibrium at noise $1/50$ and exactly three at $1/100$. Knowing all consumer
and firm parameters can still leave some policy predictions ambiguous.

The [merger welfare example](MergerWelfare.md) asks whether better pricing
decisions can offset the harm from common ownership. It compares the merged
firm with independent firms both before and after the improvement in pricing.

## Quantities and profits

[Market](../../MathEconLibExamples/Econometrics/QuantalPricing/MixedLogit.lean)
uses the [automobile share calculation](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean).
An action $a_i$ selects a vector of prices for firm $i$. Index products by
$k=(i,j)$. Consumer type $t$ has mass $w_t\ge 0$, with $\sum_t w_t=1$,
and price sensitivity $\alpha_t>0$. Market size is $M>0$. Holding demand
shocks fixed across deviations, define

$$
u_{tk}(a)=\delta_k+\mu_{tk}-\alpha_t P_k(a_i),\qquad
Q_k(a)=M\sum_t w_t\frac{\exp u_{tk}(a)}{1+\sum_h\exp u_{th}(a)}.
$$

The outside option has weight one. `Market.quantity_eq` proves this formula
for the factorized evaluator. `Market.quantity_recenter` shows that changing
its computational reference and shifts leaves quantities unchanged. Given
constant marginal costs, `Market.earnings_eq` gives

$$
\pi_i(a)=\sum_j (P_{ij}(a_i)-c_{ij})Q_{ij}(a).
$$

The same function values every alternative portfolio. Consumer tastes enter
the sum over $t$. Uncertainty about rivals' pricing decisions enters a
separate expectation over their portfolios.

## Change the decision rule

| Lean expression | Decision maker and admissible deviations | Result |
| --- | --- | --- |
| `D.bertrand c` | Each firm can replace its whole portfolio | `bertrand_iff` gives global unilateral profit comparisons on the menu |
| `D.joint c` | One owner can change every portfolio | `joint_iff` maximizes the sum of operating profits |
| `D.pricing c 0` | Independent firms choose lotteries with zero entropy weight | `mixed_nash_iff` gives all mixed Nash inequalities |
| `D.pricing c τ`, all $\tau_i>0$ | Independent firms choose lotteries with an entropy bonus | `qre_iff` gives logit quantal response equilibrium (QRE) |

To add a pricing rule, keep `D.quantity` and `D.earnings`. Choose a state type,
a deviation type for each decision maker and three fields of
[Strategic.Game](../../MathEconLibExamples/Econometrics/QuantalPricing/SolutionConcept.lean).
`current` reads the incumbent decision, `feasible` restricts deviations and
`value` evaluates a deviation at the given state. For example, `D.joint`
takes the entire vector of actions as a single decision and sums profits
over firms. `Strategic.Game.problem_iff` transports the resulting test to
the library's `EquilibriumProblem`. A new rule needs its own economic proof.
The finite menu excludes deviations to prices outside it.

Write $p_i$ for firm $i$'s distribution over actions. With independent
opponents, put $V_i(a_i;p)=E_{p_{-i}}[\pi_i(a_i,A_{-i})]$. Maximizing
$\sum_a q_a V_i(a;p)-\tau_i\sum_a q_a\log q_a$ over the simplex gives

$$
F_i(p)_a=\frac{\exp(V_i(a;p)/\tau_i)}
                 {\sum_b \exp(V_i(b;p)/\tau_i)},\qquad p=F(p).
$$

[Entropy](../../MathEconLibExamples/Econometrics/QuantalPricing/Entropy.lean)
proves both directions for positive weights. At zero, use the maximization
problem directly to avoid division by zero. [Existence](../../MathEconLibExamples/Econometrics/QuantalPricing/Existence.lean)
applies Schauder on the product of finite nonempty simplices. Existence alone
says nothing about selection or the convergence of simultaneous replies.

## Solve the two-price market

There are two firms, each with one product. Set $M=1$, $c_i=1$,
$\delta_i=5\log 2$, $\mu_i=0$ and $\alpha=\log 2$ for the single type.
The inside attractions at prices 3 and 4 are 4 and 2. `market_earnings`
derives the following own profits from the share evaluator.

| Own price | Rival chooses 3 | Rival chooses 4 |
| --- | ---: | ---: |
| 3 | $8/9$ | $8/7$ |
| 4 | $6/7$ | $6/5$ |

If the rival charges 4 with probability $x$, the expected advantage of
charging 4 is $-2/63+(4/45)x$. Set

$$
a=-\frac{2}{63\tau},\quad b=\frac{4}{45\tau},\quad
F(x)=\frac{1}{1+\exp[-(a+bx)]}.
$$

The common reply is increasing. If $x<y$, the requirements $x=F(y)$ and
$y=F(x)$ imply $x\ge y$. Thus every equilibrium is symmetric. Now put
$z=-bx$ and $r=e^a$. Cross multiplication gives the complete solution

$$
z e^z+r z=-rb,\qquad
x=-z/b,\qquad p_1=p_2=(1-x,x).
$$

[Logistic](../../MathEconLibExamples/Econometrics/QuantalPricing/Logistic.lean)
defines the real $r$-Lambert inverse as the set of all such roots.
`binary_pair_iff_lambert` works for any common binary response with increasing
affine log odds. `market_qre_lambert_iff` proves that every branch gives a
valid equilibrium of the original market and every equilibrium appears.
This is a special-function representation. Evaluating the inverse numerically
still requires choosing or isolating branches.

### Test uniqueness before solving

The derivative of $z e^z$ is at least $-e^{-2}$, so $r>e^{-2}$ suffices for
uniqueness. In this market that is $\tau>1/63$, which includes $\tau=1/50$
where the global contraction bound fails. For an **exact test at every
positive noise level**, `market_unique_iff` gives the following rule.

1. If $\tau\ge 1/45$, the equilibrium is unique.
2. Otherwise set $u=(1-\sqrt{1-45\tau})/2$. The equilibrium is unique
   **if and only if** $F(u)>u$. Equality produces a second equilibrium
   at a tangency that a sign-change search could miss.

To see why this is enough, consider $g(x)=\log(x/(1-x))-a-bx$.
Its derivative $1/[x(1-x)]-b$ vanishes at $u$ and $1-u$ in the second
case. The local maximum is $g(u)$, and $g(1/2)<0$. There is always
one root above one half. Below one half, $g(u)<0$ rules out roots,
$g(u)=0$ gives a tangency and $g(u)>0$ gives two crossings.
[TurningPoint](../../MathEconLibExamples/Econometrics/QuantalPricing/TurningPoint.lean)
proves the uniqueness equivalence. [BranchCount](../../MathEconLibExamples/Econometrics/QuantalPricing/BranchCount.lean)
and `market_exactly_three` prove exactly three equilibria at $\tau=1/100$.
In that case the expected price of each product is $3+x$, so its level
depends on selection. The expected price difference is zero under every
selection (`reply_fixed_expected_gap_zero`).

## Solve larger finite games

For any pair of actions of firm $i$, let $C_{ij}\ge 0$ bound the absolute
change in their payoff difference when only firm $j$ changes its action.
The following conclusions are independent of the mixed-logit specification.

* **Exact finite solution.** Suppose every firm has a level in
  $\{0,\ldots,N-1\}$ and $C_{ij}=0$ unless $j$ has a lower level than $i$.
  Starting from any probability profile $p$, the unique solution is
  $F^N(p)$. Each round fixes one more level. There is no small-interaction
  assumption. [Recursive](../../MathEconLibExamples/Econometrics/QuantalPricing/Recursive.lean)
  proves `reply_eq_iff_iterate`. Mutual substitution can produce cycles,
  so the condition must be checked.
* **Controlled approximation.** For weights $w_i>0$ and $0\le\kappa<1$,
  suppose $\sum_j C_{ij}w_j\le 4\kappa\tau_i w_i$ for every firm.
  With $d(p,q)=\max_i\Vert p_i-q_i\Vert_1/w_i$, the equilibrium $p^*$ is
  unique. [Convergence](../../MathEconLibExamples/Econometrics/QuantalPricing/Convergence.lean)
  proves both a geometric bound and a stopping rule,

$$
d(F^n p,p^*)\le\kappa^n d(p,p^*),\qquad
d(p,p^*)\le \frac{d(p,F(p))}{1-\kappa}.
$$

The factor four comes from measuring variation in **differences** of
profits. The change in a rival's distribution contributes half its
$\ell^1$ distance times the oscillation bound, and the logit response
contributes a further $1/(2\tau_i)$. In the example $C_{12}=C_{21}=4/45$
and unit weights give $\kappa=1/(45\tau)$. These bounds use real arithmetic.
A numerical implementation also needs to bound its response evaluation error.

## Identify cost and noise given demand

**Required inputs.** Fix demand, including sales and revenue for every
counterfactual portfolio. Observe positive normalized probabilities of
firms' actions in each market. One realized price vector and consumer
shares alone do not supply those probabilities. Opponents randomize
independently. Costs and positive noise are common across markets for a
given firm. Costs may take any real value.

Against the observed opponents, compute expected quantities and revenues
conditional on setting each own action. Subtract a reference action within
each market. [Supply](../../MathEconLibExamples/Econometrics/QuantalPricing/Supply.lean)
proves that a joint QRE fit is equivalent to all the equations

$$
\Delta Q_{im}(a)^\top c_i+\tau_i\Delta\log p_{im}(a)=\Delta R_{im}(a).
$$

Given a fit, `Market.identified_iff` says costs and noise are unique exactly
when each firm's matrix with rows $[\Delta Q^\top,\Delta\log p]$ has
full column rank. Lean states this as injectivity of the linear map.
A null direction admits a sufficiently small perturbation preserving
positive noise. The result allows multiple equilibria in a market. It fixes
the observed distributions and asks which parameters can fit them.

For two binary markets and one product, write the two rows as
$(q_m,\ell_m,y_m)$. If $D=q_1\ell_2-q_2\ell_1\ne0$,
[Recovery](../../MathEconLibExamples/Econometrics/QuantalPricing/Recovery.lean)
gives the explicit candidate

$$
c=\frac{y_1\ell_2-y_2\ell_1}{D},\qquad
\tau=\frac{q_1y_2-q_2y_1}{D}.
$$

`conditional_scalar_recovery` proves the converse for positive noise.
For the algebraic rows $(-1,1,1)$ and $(-2,3,4)$ this gives $(c,\tau)=(1,2)$.
Changing the last revenue contrast to 1 gives $\tau=-1$, ruling out
positive-noise logit despite full rank. With additional rows, check every
equation. Sampling uncertainty and demand identification require further
assumptions.

## Run the examples

```sh
lake build MathEconLibTest.Econometrics.QuantalPricing
```

The [Lean examples](../../MathEconLibTest/Econometrics/QuantalPricing.lean)
use the public module `MathEconLibExamples.Econometrics.QuantalPricing`.
They require no data files or external solver.

## References

* [Berry, Levinsohn and Pakes (1995)](https://doi.org/10.2307/2171802) motivate the differentiated-products demand system.
* [McKelvey and Palfrey (1995)](https://doi.org/10.1006/game.1995.1023) develop quantal response equilibrium for normal-form games.
* [Mező and Baricz, section 3.2](https://arxiv.org/abs/1408.3999) describe the real branches of the generalized Lambert inverse.
