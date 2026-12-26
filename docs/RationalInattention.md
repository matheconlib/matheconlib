# Finite rational inattention

A customer can ignore a product even when it would pay to learn about it. How can we tell whether a zero share is optimal, or the result of starting a solver at zero? When several choices are observed, how can we tell whether the same information cost explains all of them?

The first question takes the price of Shannon information as given. The second asks whether any common cost works. Each has a separate Lean import. The [link between them](../MathEconLib/Choice/RationalInattention/Implications.lean) gives a testable implication of the Shannon model.

## Start with a diagnostic

In [the entry example](../MathEconLibExamples/Choice/RationalInattention/Entry.lean) the outside option pays zero. An inside product pays $\log 3$ in the good state and $-\log 4$ in the bad state. Both states have probability $1/2$. Learning costs one unit of payoff per nat. The product's expected payoff before learning is negative.

Start a conditional logit update with all the weight on the outside option. It returns the same weights. Yet the score of the omitted product is $(3+1/4)/2=13/8$, above the cutoff of one. Giving the product a small positive weight improves the reduced objective. Lean proves a strict improvement in net payoff and verifies the following probabilities of buying the product.

| Policy | Good state | Bad state | Unconditional |
|---|---:|---:|---:|
| Outside option only | $0$ | $0$ | $0$ |
| Optimal policy | $15/22$ | $5/33$ | $5/12$ |

The practical check is to evaluate the scores of **all** feasible products before accepting convergence. A score greater than one at a zero-share product rules out the proposed marginal. Equality at zero is allowed.

## Choose an import

Each module below has the prefix `MathEconLib.Choice.RationalInattention`. Import that prefix alone for the full theory. Declarations live in `MathEconLib.Choice.RI`.

| Task | Module | Main declarations |
|---|---|---|
| Check a policy or construct one | [Optimality](../MathEconLib/Choice/RationalInattention/Optimality.lean) | `optimal_iff`, `policy_optimal`, `exists_optimal` |
| Check shares or bound a solver's loss | [Payoff](../MathEconLib/Choice/RationalInattention/Payoff.lean) | `shares_iff`, `payoff_error` |
| Compare candidate optima | [Uniqueness](../MathEconLib/Choice/RationalInattention/Uniqueness.lean) | `certified_iff_partition_eq`, `certified_unique_of_partition_injective` |
| Allow arbitrary finite signals | [Signals](../MathEconLib/Choice/RationalInattention/Signals.lean) | `information_data_processing`, `optimal_dominates_signals` |
| Test an unknown cost | [CaplinDean](../MathEconLib/Choice/RationalInattention/CaplinDean.lean) | `Revealed.caplin_dean`, `Revealed.ExperimentCost` |
| Derive revealed preference from Shannon choice | [Implications](../MathEconLib/Choice/RationalInattention/Implications.lean) | `optimal_nias_niac` |
| Aggregate consumers who know their types | [Population](../MathEconLib/Choice/RationalInattention/Population.lean) | `aggregate_common_prior`, `welfare_error_bound` in `Population` |

This small client turns action-by-action inequalities into a global comparison with every other choice rule.

```lean
import MathEconLib.Choice.RationalInattention.Optimality

open MathEconLib.Probability MathEconLib.Choice.RI

example {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J)
    (h : ∀ j, score μ u m j ≤ 1) :
    Optimal μ u (policy m u) :=
  policy_optimal μ u m h
```

## The Shannon model

Let $\mu$ be a prior on finite states, $J$ a nonempty finite menu, $V$ the payoffs, and $\kappa>0$ the price per nat. A policy $p_\omega$ is a lottery over actions in state $\omega$. Its marginal is $\bar p=E_\mu p_\omega$. Write $u=V/\kappa$. In normalized units the decision maker maximizes

$$
N(p)=E_\mu[p_\omega\cdot u_\omega]-I(\omega;j),
\qquad I(\omega;j)=E_\mu D_{\mathrm{KL}}(p_\omega\Vert\bar p).
$$

The [signal reduction](../MathEconLib/Choice/RationalInattention/Signals.lean) allows any finite experiment followed by a randomized decision using the signal alone. Recommending the induced action directly preserves gross utility and weakly reduces mutual information. Conversely, any direct rule can be implemented by following the recommendation. This argument requires availability of the direct experiment. A restricted signal technology may exclude it.

### Reduce the problem to action weights

For any proposed lottery $m$ on $J$, define

$$
Z_\omega(m)=\sum_j m_j e^{u_{\omega j}},\quad
T_{\omega j}(m)=\frac{m_j e^{u_{\omega j}}}{Z_\omega(m)},\quad
F(m)=E_\mu\log Z_\omega(m).
$$

[Matějka and McKay (2015)](https://doi.org/10.1257/aer.20130047) derive the conditional choice formula and the optimization over unconditional probabilities. See Theorem 1 and Lemma 2 in the [author version](https://home.cerge-ei.cz/matejka/logit_fm_am.pdf). Two identities give the finite reduction here.

$$
\begin{aligned}
F(\bar p)-N(p)&= E_\mu D_{\mathrm{KL}}(p_\omega\Vert T_\omega(\bar p)),\\
N(T(m))-F(m)&=D_{\mathrm{KL}}(E_\mu T_\omega(m)\Vert m).
\end{aligned}
$$

The first identity bounds any policy by the reduced value at its marginal. The second constructs a policy worth at least the reduced value of any weights. Continuity on the closed simplex gives existence. The [information proof](../MathEconLib/Choice/RationalInattention/Information.lean) uses support domination for each positive-prior row. The finite real expression `kl` represents divergence under that hypothesis. It does not model infinite divergence for unsupported events.

### Check entry, uniqueness and approximation

Define $G_j(m)=E_\mu[e^{u_{\omega j}}/Z_\omega(m)]$. The [criterion proof](../MathEconLib/Choice/RationalInattention/Criterion.lean) differentiates toward each pure action, giving $G_j(m)-1$. The log tangent gives the converse bound $F(n)-F(m)\le n\cdot G(m)-1$ for every competing lottery $n$. Thus `optimal_iff` gives

$$
p\text{ optimal}\quad\Longleftrightarrow\quad
\begin{cases}
p_\omega=T_\omega(\bar p) & \text{whenever }\mu_\omega>0,\\
G_j(\bar p)\le 1 & \text{for every feasible }j .
\end{cases}
$$

* **Only shares observed.** Given the prior and normalized payoffs, `shares_iff` tests whether some optimal rule has marginal $m$. It suffices to test $G_j(m)\le 1$ for every $j$. A fixed point tests only actions with positive weights because $E_\mu T_{\omega j}(m)=m_jG_j(m)$. See [Caplin, Dean and Leahy (2019)](https://doi.org/10.1093/restud/rdy037) on endogenous consideration.
* **Several solutions.** Given optimal weights, another lottery is optimal exactly when it gives the same partitions on positive-prior states. Injectivity of this partition map suffices for unique weights. With identical action payoffs in each state every lottery is optimal.
* **Approximate weights.** If every score is at most $1+\delta$, the policy $T(m)$ loses at most $\kappa\delta$ in the original payoff units, even before convergence. The bound concerns the policy generated by the proposed weights. The theorem requires valid real inequalities. A floating-point calculation needs its own error control.

### A separate pitfall with posterior coordinates

In [the posterior example](../MathEconLibExamples/Choice/RationalInattention/Posterior.lean) a correct match pays $\log a$, $a>1$. Let $p$ be the probability of the first recommendation and $x,y$ the two posterior probabilities of the first state. Bayes plausibility requires $px+(1-p)y=1/2$.

At $(1,1/2,1/2)$ the equality multiplier $\log a$ and zero inequality multipliers give stationarity. The second recommendation is never used. Moving to $(1/2,a/(1+a),1/(1+a))$ raises net payoff from $(\log a)/2$ to $\log((1+a)/2)$. This is the issue with using these posterior first-order conditions as a sufficient test. [Caplin and Dean (2013), section 2.4.1 and Appendix 11](https://www.nber.org/papers/w19318) give the case $a=1+e$. The example checks the strict inequality for every $a>1$.

## Can one cost explain several choices?

Suppose the data are state-dependent choice probabilities $p_t$ and known payoffs $u_t$ across a finite nonempty set of contexts. Keep the state space, prior and feasible actions fixed. Treat each observed rule as a signal that recommends an action. A decision maker who imports the experiment from context $s$ into context $t$ can reassign every recommendation. Its gross value is

$$
B(t,s)=\max_{r:J\to J}\sum_{\omega,j}\mu_\omega p_s(j\mid\omega)u_t(\omega,r(j)).
$$

The [revealed-preference test](../MathEconLib/Choice/RationalInattention/Revealed.lean) has two parts.

1. **No improving action switches (NIAS).** Following each recommendation must be optimal in its own context. The inequalities use joint probabilities, so a recommendation of probability zero imposes no restriction.
2. **No improving attention cycles (NIAC).** On every closed cycle of contexts, the sum of the diagonal values $B(t,t)$ must weakly exceed the sum obtained by giving each context the next experiment in the cycle. Each recipient can adjust the action rule optimally.

The distinction matters in [the two-context example](../MathEconLibExamples/Choice/RationalInattention/Revealed.lean). Two states are equally likely. Matching the state pays one at low stakes and two at high stakes. A mismatch pays zero. The consumer learns the state perfectly at low stakes but always takes the same action at high stakes. Following each recommendation is optimal, including the tie after the uninformative recommendation.

| Context | Value with full information | Value with no information | Restriction on extra cost of information |
|---|---:|---:|---|
| Low stakes, full information chosen | $1$ | $1/2$ | At most $1/2$ |
| High stakes, no information chosen | $2$ | $1$ | At least $1$ |

The cost difference cannot satisfy both inequalities. Lean proves `nias`, `not_niac` and `no_experiment_cost`. This rejection uses no logit formula and no parametric restriction on costs.

### Why the cycle test suffices

[Caplin and Dean (2015)](https://doi.org/10.1257/aer.20140117) develop the revealed-preference approach to costly information. In the finite common-action formulation, `niac_iff_common_costs` uses [Rochet's theorem in MathEconLib](../MathEconLib/Mechanism/CyclicMonotonicity.lean). Read the contexts as types, experiments as outcomes and their costs as payments. The cycle test supplies supporting costs $c_t$ for the observed experiments. NIAS identifies diagonal gross values with the observed gross payoffs.

Let $V_t=B(t,t)-c_t$. For an arbitrary finite experiment $e$, let $B(t,e)$ be its gross value after choosing actions optimally. The [extension](../MathEconLib/Choice/RationalInattention/Extension.lean) starts from

$$
C_0(e)=\max_t\{B(t,e)-V_t\}.
$$

For the chosen supporting net levels this is the smallest cost deterring every deviation. Subtract the common value of $C_0$ on uninformative experiments. [Randomization and garbling](../MathEconLib/Choice/RationalInattention/Garbling.lean) ensure that the resulting cost is nonnegative, vanishes on constant experiments and weakly falls under garbling. It deters randomized decision rules as well.

`Revealed.caplin_dean` proves both directions. The cost is a witness. Passing these tests alone does not identify a unique cost or establish the Shannon specification. If all rules solve the Shannon model in common units, `optimal_nias_niac` derives both tests directly. Context-specific prices require care about which payoff units are being compared. Different feasible menus require a separate treatment of availability.

## Reuse in demand applications

The model distinguishes a consumer's **known type** from the **unknown payoff state** that is costly to learn. Solve the score inequalities within each type before taking population averages. With a common state prior, averaging conditional shares over types and then integrating over states gives the same ex ante share as averaging the type marginals. The population error bound averages type-specific losses in normalized units.

For a positive marginal $m_j$, the tilt looks like ordinary logit with an additive $\log m_j$ in normalized utility. At zero share use the entry inequality instead. This suggests a connection to [mixed-logit recovery in #916](https://github.com/matheconlib/matheconlib/pull/916). The code here tests given payoffs and priors. It does not import that PR, infer structural parameters from aggregate shares or assume a representative consumer.

## Reproduce the examples

Run from a MathEconLib checkout with the pinned Lean toolchain and dependencies. The [public API tests](../MathEconLibTest/Choice/RationalInattention.lean) also check that certified policies across contexts admit a common experiment cost.

```sh
lake build MathEconLib.Choice.RationalInattention \
  MathEconLibExamples.Choice.RationalInattention.Entry \
  MathEconLibExamples.Choice.RationalInattention.Posterior \
  MathEconLibExamples.Choice.RationalInattention.Revealed \
  MathEconLibTest.Choice.RationalInattention
```
