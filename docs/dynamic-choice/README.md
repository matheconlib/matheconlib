# Dynamic discrete choice at decision opportunities

Does a household buy again because it bought before? Can a firm use the same demand calculation after it changes its price? Does the length of time between decisions matter? The answers depend on different assumptions. This development lets a researcher change each of them separately.

The starting point is Tomasz Strzalecki (2025), *Stochastic Choice Theory*, [chapter 7](https://doi.org/10.1017/9781009512749.011), [chapter 8](https://doi.org/10.1017/9781009512749.012) and [chapter 12](https://doi.org/10.1017/9781009512749.017). Equation references below follow the [author's manuscript](https://tomasz.scholars.harvard.edu/sites/g/files/omnuum5871/files/tomasz/files/manuscript_01.pdf). We select finite versions of the central arguments. The clock comparison, the three-choice diagnostic, the application to repurchase and the firm tests are exercises built on those ideas.

## What can an extra observation tell us?

Suppose a household has a permanent type $t$ and chooses A with probability $p_t$ on each date, independently conditional on type. Put $\mu=E[p_t]\in(0,1)$. The difference in subsequent choice probabilities is

$$
\Pr(A_2\mid A_1)-\Pr(A_2\mid A_1^c)
=\frac{\operatorname{Var}(p_t)}{\mu(1-\mu)}.
$$

A model conditioning only on the last action can match all four two-date cells. Let $a=E[p_t^2]/\mu$ be its probability of A following A. At three dates the permanent-type mixture and this **stationary first-order Markov fit** differ by

$$
\Pr_{\rm type}(AAA)-\Pr_{\rm lag}(AAA)
=E[p_t^3]-\mu a^2=E[p_t(p_t-a)^2]\geq 0.
$$

With equal masses at $1/4$ and $3/4$, both predict $5/8$ after A and $3/8$ after the other action. Their predictions for AAA are $28/128$ and $25/128$. The extra observation can separate this particular pair of models. A richer state-dependent model could still match the longer histories.

[History.lean](../../MathEconLibExamples/Econometrics/DynamicChoice/History.lean) proves `conditional_gap`, `two_period_equivalence`, `transition_mem`, `third_gap` and `third_ge`. The numbers are checked in [Applications.lean](../../MathEconLibTest/Econometrics/DynamicChoice/Applications.lean).

## What a solver needs from demand

Write $z$ for the state, $a$ for an action, and $v$ for a candidate value. The [Bellman problem](../../MathEconLibExamples/Econometrics/DynamicChoice/Bellman.lean) has three inputs.

$$
u_z(a;v)=r(z,a)+C_{za}(v),\qquad (Tv)(z)=G_z(u_z(\cdot;v)).
$$

Here $r$ includes utility through the current holding period, $C$ includes discounting, and $G$ evaluates the current menu. A uniform score increase of at most $c$ raises $G$ by at most $c$. When $|C_{za}(v)-C_{za}(w)|\leq q\|v-w\|_\infty$ with $q<1$, `Problem.existsUnique_value` gives one value for the specified environment. Its proof uses a finite state space. The abstract score operator allows an arbitrary action type.

To predict sales we also need choice probabilities. A [choice rule](../../MathEconLibExamples/Econometrics/DynamicChoice/ChoiceRule.lean) pairs $G$ with a finite action law $L$ satisfying

$$
G(y)\ \geq\ G(u)+\sum_a L_a(u)(y_a-u_a).
$$

This condition ties reported shares to the surplus that values continuation. It permits ties. Implementations include `menuMaxRule`, `logitRule` and [`expectedMaxRule`](../../MathEconLibExamples/Econometrics/DynamicChoice/RandomUtility.lean) for finite random utility. At zero shocks the last rule reproduces the deterministic tie choice. For logit the scale is one and the common location constant is normalized away.

### Information and the state

The order of operations in chapter 8, equation (8.1), matters. The consumer sees tomorrow's shock before choosing from tomorrow's menu. With a current flow fixed, a larger menu weakly raises $r+\beta E[\max_{a\in M}u_a]$ for $\beta\geq0$. See [`menuValue_mono`](../../MathEconLibExamples/Econometrics/DynamicChoice/Information.lean).

For the chapter 12 reduction, assume the next state and shock have the factorization

$$
Q(s',e'\mid s,e,a)=P(s'\mid s,a)\nu(e'\mid s').
$$

Let $B$ average a full value over the current shock and $L$ reconstruct the shock-contingent maximum from the persistent-state continuation. Then $T_{\rm full}=LB$ and $T_{\rm reduced}=BL$. [`ShockModel.fixedEquiv`](../../MathEconLibExamples/Econometrics/DynamicChoice/StateReduction.lean) proves a bijection of the two sets of fixed points. This statement needs no uniqueness assumption. Adding $0\leq\beta<1$ gives a unique full solution. A persistent type or a posterior affecting the transition belongs in the state unless a separate argument justifies eliminating it.

## When continuous and discrete decision times agree

At a decision the consumer can pay a one-time charge and receives a constant flow $f$ until the next opportunity at $\tau$. Fix the continuous discount rate $\rho>0$. For the factorized model the next-state row is held fixed and independent of the wait conditional on state and action. The flow and continuation weights are $w=E[\int_0^\tau e^{-\rho t}dt]$ and $b=E[e^{-\rho\tau}]$.

| Decision clock | Flow weight $w$ | Continuation weight $b$ |
| --- | --- | --- |
| Fixed interval $\Delta>0$ | $(1-e^{-\rho\Delta})/\rho$ | $e^{-\rho\Delta}$ |
| Poisson opportunities at rate $\lambda>0$ | $1/(\lambda+\rho)$ | $\lambda/(\lambda+\rho)$ |

[Clock.lean](../../MathEconLibExamples/Econometrics/DynamicChoice/Clock.lean) evaluates the integrals. [Timing.lean](../../MathEconLibExamples/Econometrics/DynamicChoice/Timing.lean) proves the contraction for either clock and reproduces the existing `StochasticBellman.bellman` operator when its primitives are supplied.

Set $\Delta=\rho^{-1}\log(1+\rho/\lambda)$. **Both weights match.** Holding the other primitives fixed gives identical demand at every quote, including deviations. For any fixed decision-time supply specification the entire set of candidate solutions agrees. See [`same_demand` and `same_candidates`](../../MathEconLibExamples/Econometrics/DynamicChoice/MatchedClock.lean). For $\lambda=\rho=1$, a fixed interval of $\log 2$ and a mean-one exponential wait both give $w=b=1/2$.

This equivalence concerns outcomes indexed by decisions. Calendar-time volumes, data on waiting times, transitions that evolve with elapsed time, or different firm clocks may distinguish the models. The code evaluates continuous-time flows at discrete decision opportunities. A diffusion observed continuously, an optimal stopping boundary or a continuously adjusting price requires additional analysis.

## Recovering the durable purchase equations

Mirlind Mustafa's [repurchase example](https://github.com/matheconlib/matheconlib/pull/957) is inspired by Gautam Gowrisankaran and Marc Rysman (2012), [*Dynamics of Consumer Demand for New Durable Goods*](https://doi.org/10.1086/669540). The [reference checker](https://github.com/matheconlib/matheconlib/blob/efec183ee61ed7e1f52f948b0307ce498457b5b6/docs/dynamic-repurchase/check.py#L78-L128) has two different uses of purchase inclusive values.

**At a grid point**, take the purchase index $x_i$ as given. For one incumbent holding with flow $f$, the conditional update is

$$
(T_xv)_i=\log\left(e^{x_i}+\exp\left[f+\beta\sum_jP_{ij}v_j\right]\right).
$$

[`conditional_step` and `fitted_fixed_iff`](../../MathEconLibExamples/Econometrics/DynamicChoice/Repurchase.lean) identify the update and its fixed points with the existing [fitted AR(1) module](../repurchase-bellman/README.md). The cap, grid neighbors and quadrature nodes enter there. Signed extrapolation can invalidate a probability interpretation. The sufficient contraction check $\max_i\sum_j|\beta P_{ij}|<1$ works for signed rows too.

**At a product menu**, let $h$ be the old holding, $g(j)$ the holding installed by buying $j$, and $c_j$ its one-time cost in utility units. Within a taste type and market, suppress state indices and write

$$
k_h=f(h)+\beta E[v(h,s')],\qquad
b_j=f(g(j))-c_j+\beta E[v(g(j),s')],\qquad
x=\log\sum_j e^{b_j}.
$$

`products_step` proves the identity with the binary update at this endogenous $x$. The identity imposes no time-series law for $x$. In [`exponential_eq_posted`](../../MathEconLibExamples/Econometrics/DynamicChoice/TimedRepurchase.lean), a genuine probability row and Poisson opportunities give exactly these equations with $f$ replaced by $f/(\lambda+\rho)$ for a flow rate $f$ and $\beta=\lambda/(\lambda+\rho)$. The purchase charge is paid only once.

With $m_h$ the current distribution of holdings and $\pi_h=e^x/(e^x+e^{k_h})$, [`retained` and `posted_sales`](../../MathEconLibExamples/Econometrics/DynamicChoice/RepurchaseMarket.lean) yield

$$
m'_{\mathrm{old},h}=m_h(1-\pi_h),\qquad
m'_{\mathrm{new},j}=\left(\sum_h m_h\pi_h\right)e^{b_j-x}.
$$

`nextMass` is a probability distribution on the disjoint union of old holdings and new purchases. Distinct labels can be mapped to a common holding for the next date. The product logit needs computing only once per type. The economic restriction behind this saving is that the incumbent affects the keep score while purchase scores $b_j$ are common across incumbents. An old-product-specific trade-in bonus that differs across replacements calls for a different score model. Relative replacement odds need not be invariant after mixing taste types.

### Conditional recovery of utility

Let $b_{tj}=\delta_j+o_{tj}$, with $o_{tj}$ including the continuation value of the new product. For type weights $\omega_t$, conditional holdings $m_{th}$ and consistent purchase indices $x_t$, define

$$
A_j=\sum_t\omega_t e^{o_{tj}}\sum_h\frac{m_{th}}{e^{x_t}+e^{k_{th}}}.
$$

[`coefficient_pos` and `mixedSales_iff`](../../MathEconLibExamples/Econometrics/DynamicChoice/ConditionalSales.lean) prove $A_j>0$ and, for $s_j>0$,

$$
s_j=e^{\delta_j}A_j
\quad\Longleftrightarrow\quad
\delta_j=\log s_j-\log A_j.
$$

A solver can use the right side as a conditional update. The equivalence with actual mixed choice probabilities requires $x_t=\log\sum_j\exp(\delta_j+o_{tj})$. During iteration yesterday's guess for $x$ need not satisfy this equality. Existence, uniqueness and convergence of the simultaneous panel inversion, including refitting the perceived transition, remain open here. The existing adjoint analyzes the conditional block with its own local smoothness assumptions.

## Changing the firm problem

[`Demand`](../../MathEconLibExamples/Econometrics/DynamicChoice/Market.lean) takes the private state, public state and current quote to individual laws and aggregates them to an outcome $D_v(s,p)$. For a proposed policy $\pi$ the consumer solves for $v$ under future prices $\pi$. To test a deviation today, recompute current demand and the induced transition at $p$, retaining the same future policy. `Demand.consistent_iff` shows that with a conditional contraction we can eliminate the consumer value from the joint test.

[`Supply.Primitives`](../../MathEconLibExamples/Econometrics/DynamicChoice/Supply.lean) takes a payoff, discounted transition weights, feasible profiles and admissible unilateral deviations. For firm $i$, its test is equality at the policy and the following inequality at each feasible deviation.

$$
V_i(s)\geq r_i(s,p,D_v(s,p))+
   \sum_{s'} K(s,p,D_v(s,p),s')V_i(s').
$$

* Zero continuation gives static profit maximization. The static ranking also holds whenever continuation at every feasible unilateral deviation equals continuation at the candidate policy.
* `IsEquilibrium.replace_demand` lets a researcher substitute a demand calculation that agrees at the policy and every feasible unilateral deviation. `on_policy_agreement_insufficient` constructs a counterexample when agreement is checked only at incumbent prices.
* [`deviationReturn_le`](../../MathEconLibExamples/Econometrics/DynamicChoice/Deviation.lean) bounds the return to any feasible time-varying Markov deviation for $n$ dates by $V_i(s)+q^n B$. The discounted weights on deviations must be nonnegative with row sums at most $q$. The terminal payoff can exceed the candidate value by at most $B\geq0$. For $0\leq q<1$, any existing limit of these returns is bounded by $V_i(s)$.

The coupled test is conditional on the primitives supplied by the modeler. A full economic application must align the public state transitions used by consumers and firms, including the law of motion of holdings when it is endogenous. Different beliefs require a stated interpretation. The general results allow multiple price policies and supply no selection rule.

### A checked example

In [Pricing.lean](../../MathEconLibTest/Econometrics/DynamicChoice/Pricing.lean), a firm with zero costs chooses price 1 or 3. A household can keep or buy an identical durable. Purchase disutility is $\log p$, the common continuation is $v/2$, and the two choices have zero flow. Hence sales are $1/(1+p)$. The price increase reduces sales from $1/2$ to $1/4$ and raises revenue from $1/2$ to $3/4$. The firm discounts by $1/2$, so its high-price value is $3/2$. The consumer has positive continuation since $v=v/2+\log(4/3)$. The same values and policy satisfy both clock specifications above. This example checks repricing and the valuation of future opportunities. In this particular example the continuation cancels from relative payoffs.

## Reusing the modules

```lean
import MathEconLibExamples.Econometrics.DynamicChoice
open MathEconLib.Examples.Econometrics.DynamicChoice
```

| To change | Supply or replace | What stays available |
| --- | --- | --- |
| Taste shocks and ties | `ChoiceRule` | Conditional solver and aggregation |
| Learning or anticipation | State, row and continuation | Within-menu choice and firm payoff |
| Decision times | `TimedDemand.Primitives.deterministic` or `.exponential` | Choice rule, payments and aggregation |
| Population or installed base | `Demand.aggregate` and public state | Individual valuation |
| Pricing, costs or investment | `Supply.Primitives` | Consumer response function at any quote |

Use the individual modules under [DynamicChoice](../../MathEconLibExamples/Econometrics/DynamicChoice) when a client needs only one part. For example, `Supply` imports no demand model. Run the worked checks from the repository root.

```sh
lake build MathEconLibExamples.Econometrics.DynamicChoice \
  MathEconLibTest.Econometrics.DynamicChoice.Applications \
  MathEconLibTest.Econometrics.DynamicChoice.Pricing \
  MathEconLibTest.Econometrics.AR1Repurchase \
  MathEconLibTest.Econometrics.AR1Transition
```
