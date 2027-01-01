# Which DiD assumptions sustain the sign?

For a fixed observed contrast, a large departure from parallel trends may erase the effect. A second departure may reinforce the first or offset it. This example computes exactly which conclusions survive together. It treats means as known, with no sampling or optimization claims.

## A worked case

The target mean rises from 0 to 1. The comparison mean stays at 0. The observed DiD is 1. The comparison group may already be treated. Write $d$ for the difference in reference trends, $b$ for the baseline effect in the target group, and $c$ for the change in the comparison group's effect. All effects compare realized to reference assignments. Then

$$
\theta = D - d + b + c
$$

where $\theta$ is the target group's post effect and $D$ is the observed change of the target minus the observed change of the comparison. Put $b=0$ for this example.

| Allowed departures | Sharp set of post effects | Strictly positive throughout? |
|---|---|---|
| Only $d$, bounded by $0.6$ in absolute value | $[0.4,1.6]$ | Yes |
| Only $c$, same allowance | $[0.4,1.6]$ | Yes |
| Both, with every combination allowed | $[-0.2,2.2]$ | No |
| Both, also requiring $\lvert d-c\rvert\le0.8$ | $[0.2,1.8]$ | Yes |
| Both, with $d=c$ | $\{1\}$ | Yes |

An explicit reference table witnesses the reversal. Give both groups baseline reference means of zero. At follow-up set the target reference mean to 1.2 and the comparison reference mean to 0.6. The two observed means stay at 1 and 0. This realizes $d=0.6$, $c=-0.6$ and $\theta=-0.2$. Holding either restriction exact would protect the sign. Neither test in isolation reveals that the joint allowance permits a reversal.

See [the Lean tests](../MathEconLibTest/Econometrics/DiDJointSensitivity.lean), including the exact threshold, disconnected alternatives, two pivotal restrictions and conflicting comparisons.

## The sharp frontier

For a set $S$ of jointly allowed triples, form the scalar bias image $B(S)=\{d-b-c:(d,b,c)\in S\}$. The exact effect set is $D-B(S)$. For the claim $\theta>\tau$ to survive, $S$ must be nonempty and every attainable bias must be strictly below $D-\tau$. This pointwise test works for open or disconnected sets. Treating the supremum as an attained maximum could give the wrong answer at equality.

**Why sharpness holds.** The maintained model allows unrestricted real reference means for distinct target and control groups. Given any admissible triple and candidate $\theta$ satisfying the identity, subtract $b$ from the target baseline observation and $\theta$ from its post observation to obtain its reference means. Give the comparison its observed baseline as its reference baseline and subtract $c$ from its post mean. The implied trend gap equals $d$. With several comparisons the same target reference means must work for every one. This is the construction in `departures_completion`.

If the application fixes a treatment path identical to the reference, restrict its corresponding effects accordingly. Bounded or binary outcomes, overlapping groups, restricted schedules or restrictions on effect levels can invalidate the construction. In a richer application, prove the image of jointly feasible departures or supply a new completion. Marginal allowances alone give only an outer bound for such a model.

### A transparent restriction on co-movement

Take $\lvert d\rvert\le R$, $\lvert b\rvert\le A$, $\lvert c\rvert\le C$ and $\lvert d-c\rvert\le K$, with all allowances nonnegative. Assume all triples satisfying the restrictions are feasible. Then

$$
M=A+\min(R+C,K),\qquad \Theta=[D-M,D+M].
$$

Choosing $K=R+C$ removes any additional restriction. Choosing $K=0$ forces exact cancellation of $d$ and $c$. The link is a substantive assumption. Equal magnitudes alone need not produce cancellation. The strict claim survives iff $M<D-\tau$. Equality permits $\theta=\tau$. The link itself sustains the claim precisely when

$$
A+K < D-\tau \le R+A+C.
$$

### Many underlying sources

A common source can affect several departures. Let the primitive departures be $z_i$ with $\lvert z_i\rvert\le r_i$ in a full Cartesian box. If a map from $z$ into the three departures has total signed bias $\sum_i w_i z_i$, then

$$
M=\sum_i |w_i|r_i,\qquad
\Theta=[D-M,D+M].
$$

First sum the signed loadings of each shared source. A source with identical effects on $d$ and $c$ then has zero net contribution. Adding their separate absolute effects would count that source twice. Allowing the full primitive box suffices for this formula. A smaller feasible set gives the same answer if it attains every bias in the interval. No statistical independence is assumed.

At the stated allowances, fixing source $j$ to zero restores a strict claim that otherwise fails precisely when

$$
M-|w_j|r_j < D-\tau \le M.
$$

With a single pass for $M$, each individual test requires constant additional work. Many restrictions can be pivotal, or none can be individually sufficient. This is an analytical operation count. There is no runtime benchmark. These calculations diagnose dependence on maintained assumptions. They cannot identify the realized violation from observed changes alone.

## Multiple comparisons

For each comparison $i$ let $m_i=\min(R_i+C_i,K_i)$ and $D_i$ its observed DiD. One common baseline effect obeys $\lvert b\rvert\le A$. Allow the other departures to vary by comparison subject to their stated restrictions. Compute

$$
L=\max_i(D_i-m_i),\qquad U=\min_i(D_i+m_i).
$$

The model is compatible iff $L\le U$. In that case the exact post-effect set is $[L-A,U+A]$. The strict claim survives iff $L\le U$ and $L>\tau+A$. A comparison attaining $L$ witnesses a robust claim. If $L>U$, the two comparisons attaining the extremes witness a contradiction. Both extremes can be found in one scan of a finite nonempty control list.

The order matters. First intersect restrictions on the change $\theta-b$. Then restore the common level shift. For $D_1=1,D_2=3$ with $m_1=m_2=0$, every common baseline allowance leaves an empty model. Widening each interval separately by 1 would wrongly admit 2. If the comparison allowances instead equal 1, they meet at 2 and a common baseline allowance of 0.5 yields $[1.5,2.5]$.

## What another model can reuse

Import [`MathEconLib.Identification.DepartureBudget`](../MathEconLib/Identification/DepartureBudget.lean) to use the signed-sum results without importing a DiD model. A new application has two jobs.

1. **Derive its own equation.** Express the discrepancy in the observable restriction as a signed sum of primitive departures. `abs_bias_le` gives a bound from marginal allowances alone.
2. **Show which departures can coexist.** For a full box, `image_eq_Icc` gives every attainable scalar discrepancy and `pivotal_iff` tests whether making one restriction exact rescues a strict sign claim. To call the resulting parameter set sharp, show that each candidate has a feasible model matching the data. With additional joint restrictions, the box bound can be conservative.

In DiD, `Joint.att_drivers` uses the signed-sum result together with the completion argument behind `Joint.mem_att_iff`. The completion builds one reference table for every comparison. With the extra link on $d-c$, the DiD proof computes the smaller image directly.

For a second application, [`ExclusionSensitivity.slopes_eq`](../MathEconLibTest/Econometrics/ExclusionSensitivity.lean) applies the same result to the instrument contrast of a structural residual in [Sven Hardy Benson’s demand example](../MathEconLibExamples/Econometrics/BoundedExclusion.lean). The existing IV model turns that contrast restriction into a set of slopes. Two direct channels with loadings $+1,-1$ and allowances $1/2,1/2$ recover $[-3,-1]$ in the example. A separate test with zero first stage and total allowance $2$ permits every slope. The reduction never divides by the first stage and imports no DiD module.

[Signature tests](../MathEconLibTest/Identification/DepartureBudget.lean) exercise the common results with only the shared import.

## Lean map

| Lean module | Main results |
|---|---|
| [DepartureBudget](../MathEconLib/Identification/DepartureBudget.lean) | Signed finite sums, exact image, coordinate contribution and pivotal test |
| [JointBounds](../MathEconLibExamples/Econometrics/StaggeredDiD/JointBounds.lean) | Rectangular and linked bias images, including every interior point |
| [JointIdentification](../MathEconLibExamples/Econometrics/StaggeredDiD/JointIdentification.lean) | Observation map, common completion, projection and arbitrary joint sets |
| [JointFrontier](../MathEconLibExamples/Econometrics/StaggeredDiD/JointFrontier.lean) | Exact ATT sets, benchmark tests, pivotal links and primitive drivers |
| [JointControls](../MathEconLibExamples/Econometrics/StaggeredDiD/JointControls.lean) | Common shift, control witnesses, incompatibility and recovery of the existing panel result |

This extension uses MathEconLib’s EC1 identified-set definition through [the #1327 model and target interface](https://github.com/matheconlib/matheconlib/pull/1327). The theorem `recover_trend_att` proves equality of the ATT answers with the original finite staggered design at zero baseline and zero comparison change. This is an equality of identified sets, without requiring identical latent models.

[Tetsuya Kaji’s #2142 proposal](https://github.com/matheconlib/matheconlib/issues/2142) motivates the decomposition. The implementation here takes cell means as inputs. A general potential-response result can supply those means, the identity and the required integrability for richer designs. This example does not depend on the proposed #2142 module. Adjustment, fitting and sampling remain separate. See [the roadmap discussion](https://github.com/matheconlib/matheconlib/issues/914#issuecomment-8289194008) and [the earlier sensitivity guide](DiDControlSensitivity.md).
