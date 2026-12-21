# Could a firm gain by changing one price?

**The 200-draw native and PyBLP estimates agree on every flag. Changing the integration rule changes the advice.** A useful test is to choose a price change under one specification and evaluate that *same change* under the others.

Each test holds other prices and the fitted demand and cost primitives fixed within a market. It changes one product's price and accounts for substitution across all products of its owner. Profit is measured per potential buyer in the price units of the sample. Fixed checks try ±1%. The adaptive search covers ±50% with numerical tolerance 1e-11 and flags a gain above 1e-10.

## Four ways to recover the markets

Fit twice, then switch the rules without re-estimating the 16 nonlinear parameters. In each off-diagonal cell invert observed shares again for mean utilities and solve the ownership first-order conditions again for costs. Each line links to the annual residuals and counts.

| Fitted tastes | Rule for recovery | Positive ±1% moves | Flagged product-years | Firm-years | Years |
|---|---|---:|---:|---:|---:|
| Original | [200 supplied draws](results/supply.csv) | 79 | 76 | 54 | 19 |
| Original | [4,096 importance draws](results/to4096.csv) | 9 | 11 | 11 | 8 |
| Richer | [200 supplied draws](results/to200.csv) | 16 | 11 | 9 | 7 |
| Richer | [4,096 importance draws](results/supply4096.csv) | 0 | 0 | 0 | 0 |

On the supplied rule, using the same diagnostic on both fits gave [zero disagreements](results/supply-comparison.csv) in 4,434 fixed moves, 2,217 adaptive decisions and 76 cost-exclusion certificates. Several flagged products can belong to one firm. The last row leaves simultaneous price changes and prices outside the search range open. The screen's numerical upper bounds have no interval guarantee.

**The 98 selected moves were profitable in the cells that selected them. All 294 evaluations in the other three cells produced negative computed gains.** The closest to zero was −7.08e-6. This is a floating-point sensitivity exercise. In [the complete action table](results/price-actions.csv), t denotes the source of the taste parameters, r the rule used for recovery, and a positive price change is an increase.

For example, hold the original taste vector fixed. Only one product-year appears in both adaptive lists, car ID 1059 in 1978. Its preferred direction reverses.

| Candidate price change | Profit change with 200 draws | Profit change with 4,096 draws |
|---|---:|---:|
| Cut 16.59% | +0.003789 | −0.000342 |
| Raise 6.48% | −0.000350 | +0.00000974 |

This comparison changes nodes, weights and total mass. It also changes recovered utilities and costs. The two estimations use different starts. The results do not isolate the effect of draw count, identify the true mixing distribution, or establish which prices should change in practice.

## Can another cost vector rescue a flagged price?

Suppose the firm could choose any of a finite set of deviations $d$. Let $r_d$ denote the change in its revenue, and $s_d$ the vector of quantity changes across its products. With product-specific marginal costs $c$ constant over the deviations, a necessary condition for profit maximization is

$$r_d\le c^\top s_d\qquad\text{for every }d.$$

For each product $j$, find a move in each direction of its quantity change with
$g_{dj}=|s_{dj}|-\sum_{k\ne j}|s_{dk}|>0$. Let $B$ be the maximum of $|r_d|/g_{dj}$ over the chosen witnesses. For a coordinate with maximal absolute cost, take the witness with the opposite sign. Then $r_d\le -\lVert c\rVert_\infty g_{dj}$, so $\lVert c\rVert_\infty\le B$. This bound comes from the comparison moves.

For nonnegative weights $w_d$, the strict inequality

$$
\sum_d w_d r_d > B \sum_j \left|\sum_d w_d s_{dj}\right|
$$

therefore rules out every such cost vector. The weights combine *incentive inequalities*. The firm need not randomize. Small residual changes in quantities are allowed as long as the revenue gain covers their largest possible cost. The conclusion applies to the given demand primitives and feasible prices. It allows multiple equilibria.

The [Lean theorem](../../MathEconLibExamples/Econometrics/MixedLogitCostExclusion.lean) proves the implication. The [portfolio search](supply/certificate.rs) proposes the witnesses and weights. The [C checker](supply/mpfr.c) uses 160-bit outward-rounded intervals for the proposed comparisons, with stored binary64 primitives treated as exact. It checks the inequality for [76 original anchors](results/certificates.csv) and all 11 in each off-diagonal cell. These conditional certificates do not bound uncertainty from estimating tastes, approximating integrals or solving for utilities. They are distinct from the 294 numerical replays.

## Reproduce and interpret the timing

First run [the estimation benchmark](README.md#run-the-benchmark). On the same machine install Homebrew MPFR and GMP with thread-local support. Keep DATA and RUN from the benchmark. To reproduce the richer case, set DENSE to the [generated 4,096-draw CSV](reference/README.md#generate-the-richer-rule).

~~~sh
bash diagnose.sh "$DATA" "$RUN/report" "$RUN/build"
bash sensitivity.sh "$DATA" "$RUN/report" "$RUN/build" "$DENSE"
cat "$RUN/report/cross/actions.txt"
~~~

The original price check took [4.401 s](results/supply-time.txt) for the native endpoint and [4.209 s](results/supply-pyblp-time.txt) for the archived PyBLP endpoint with the same native checker. Adding these one-off timings to the respective median solves gives **approximately 5.14 s versus 114.51 s**, a ratio of 22.3. These sums are estimates. The PyBLP solve itself omits this experiment.

The [4,096-draw fit](results/fit4096.txt) took 29.46 s with seven workers. Its [price check](results/supply4096-time.txt) took another 7.66 s. There is no corresponding full PyBLP timing. The initial weight update uses the original pilot. The [first optimization start](src/starts4096.csv) is a saved first-stage estimate from 2,048 importance draws. Fourteen stage-one and five stage-two trials touched the 0.001 floor. Fitted endpoints stayed above it.

An earlier implementation produced a final objective of 276.79726265 versus 276.79722559 here. The [independent gap](results/common-weight.txt) of 3.71e-5 exceeds the 1e-5 objective threshold used for the original rule. Reusing its final weight reduces the gap below 2.94e-11. Treat this larger-rule run as a sensitivity exercise. The archived comparison is separate from the 51 checks on the original automobile fit.
