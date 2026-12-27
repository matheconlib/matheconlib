# Joint Petrin estimation

The [Lean checks](README.md#lean-checks) run in this checkout. Links to numerical code, data and results point to the [complete companion at `f969e686`](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/README.md).

This is a finite-draw replication of the [Petrin benchmark in Mirlind Mustafa's fork](https://github.com/mmecon/pyblp_unified/blob/6c250494e10d57d15b3abe13a3141ce9a233f605/benchmarks/petrin.py). The [data descriptions in stock PyBLP](https://pyblp.readthedocs.io/en/stable/_api/pyblp.data.html) explain how these files relate to the paper. PyBLP supplies the original product panel and excluded instruments, 1,000 scrambled Halton draws per market with resampled demographics, and rounded survey targets. Petrin's original simulation used a different integration rule. The benchmark estimates the micro covariance from the model. It does not load the separate historical covariance file.

## 1. What is estimated

A market is a year from 1981 to 1993. The 2,407 product rows include firm identifiers and 898 distinct clustering IDs. The outside utility index is zero. Within a market, suppressing the year subscript, define

$$
 q_{ij}=\frac{\exp(\delta_j+\mu_{ij})}{1+\sum_k\exp(\delta_k+\mu_{ik})},
 \qquad \sum_i w_iq_{ij}=s_j,
 \qquad \sum_i w_i=1.
$$

Write $v_{i\ell}$ for the six supplied node columns and $x_j=(1,hpwt,space,air,mpd,fwd)$. With $b_j=(mi,sw,su,pv)$ the four vehicle indicators, the thirteen nonlinear parameters enter as

$$
 \mu_{ij}=\sum_{\ell=1}^6 \sigma_\ell x_{j\ell}v_{i\ell}
   -\alpha_i p_j+\log(fs_i)fv_i\sum_{h=1}^4 \pi_h b_{jh},
 \qquad
 \alpha_i=\frac{\pi_L low_i+\pi_M mid_i+\pi_H high_i}{income_i}.
$$

The price sensitivity is common across products within a draw. The six loadings are signed because the benchmark uses unconstrained BFGS. Taking absolute values changes the finite-draw model. The three price coefficients must be divided by income before interpreting an individual's marginal price response.

The demand design has an intercept and hpwt, space, air, mpd, fwd, mi, sw, su, pv, pgnp, trend and trend2. The log-cost design has an intercept, log hpwt, log wt, log mpg, air, fwd, trend, jp, eu, trend times jp, trend times eu and log q. Each design is appended to the supplied excluded instruments, yielding 35 demand and 28 supply moments. The last log q uses the quantity column in the product file. These are the benchmark's instruments and exclusions. Numerical replication makes no independent claim about their validity.

## 2. Demand and pricing

Write $C_i=\operatorname{diag}(q_i)-q_iq_i^\top$. At fixed observed prices, the share-matching path for a parameter direction obeys

$$
 H=\sum_i w_i C_i,\qquad
 H\dot\delta=-\sum_iw_i C_i\dot\mu_i,\qquad
 \dot q_i=C_i(\dot\delta+\dot\mu_i).
$$

A different derivative moves prices with product quality and the other shifters fixed. Since the price enters utility as $-\alpha_i p_j$, the full demand price Jacobian is

$$D_p s=-\sum_i w_i\alpha_i C_i.$$

For the portfolio of firm $f$, restrict $C_i$ to its principal block $C_{if}$. All inside probabilities still use the **whole** market denominator. Let $M_f=\sum_i w_i\alpha_i C_{if}$ and $\eta_f=p_f-c_f$. The multiproduct Bertrand first-order equations and their parameter derivative at fixed observed $p,s$ give

$$
 M_f\eta_f=s_f,\qquad M_f\dot c_f=\dot M_f\eta_f,\qquad
 \dot{\log c_j}=\dot c_j/c_j.
$$

The plus sign follows because $\dot\eta=-\dot c$. Both the changing price coefficient and the changing probabilities enter

$$
 \dot M_f=\sum_iw_i\left[\dot\alpha_i C_{if}
 +\alpha_i\{\operatorname{diag}(\dot q_{if})
 -\dot q_{if}q_{if}^\top-q_{if}\dot q_{if}^\top\}\right].
$$

For positive probabilities with positive remaining mass, $x^\top C_{if}x$ is the variance of the payoff that equals $x_j$ on the block and zero otherwise. It is strictly positive for nonzero $x$. Positive weights and positive price slopes give invertible blocks. In the Rust runs all final slopes are positive. This argument concerns the linear systems. Global profit maximization and uniqueness of a Nash equilibrium require additional arguments.

## 3. Survey probabilities, derivatives and uncertainty

The first eight ratios are mean age-indicator or family size conditional on each of four vehicle classes. For class $h$ the common denominator is $\sum_{t,j}b_{tjh}s_{tj}$ by share matching. The last two ratios condition purchase on middle or high income. Their denominators count all members of the group, including nonbuyers. All ten conditioning masses are fixed along the exactly inverted path. For a conditional mean, each must also be strictly positive. The [Rust implementation](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/src/petrin.rs#L258-L273) rejects an empty group. Lean defines division by zero to give zero, so the lower-level Jacobian would have a zero row there. The joint theorem explicitly requires positive masses. The numerator can change because the mix of buyers changes.

For market $t$, draw $i$, and choice $j$ including the outside option, let $v_{tij}$ collect the ten numerator contributions followed by their ten denominator contributions. Define $u=\sum_{tij}w_{ti}q_{tij}v_{tij}$ and $B=\sum_{tij}w_{ti}q_{tij}v_{tij}v_{tij}^{\top}$. Residual $r$ equals its target minus $u_r/u_{10+r}$. Row $r$ of the ratio residual Jacobian $R$ has entries $-1/u_{10+r}$ and $u_r/u_{10+r}^2$. Then $Ru=0$. With $T=13$, $N=2407$, and $n_s=29125$,

$$
 S_\text{survey}=\frac{N T}{n_s} R B R^\top .
$$

The factor $T$ arises because the derivative at the equal-market mean $u/T$ is $TR$. The mean correction cancels after applying $R$. Crucially, the denominator is fixed for differentiation **along the inversion path**, but individual denominator contributions are random for survey inference. Dropping them from $B$ would change the standard errors. The Rust code groups identical vehicle indicators to compute the same second moments with fewer operations.

## 4. Two-step GMM and inference

Let $y=(\delta,\log c)$, $X$ and $Z$ be the two block-diagonal designs and instrument matrices, and $b=(\beta,\gamma)$. Stack $Z^\top(y-Xb)/N$ and the ten survey residuals into $g$. For fixed $W$, the objective is $N g^\top Wg$. Append ten zero rows to $Z^\top X/N$ to obtain $A$. With $g_0$ evaluated at $b=0$, solve

$$
 (A^\top WA)b=A^\top Wg_0,\qquad A^\top Wg=0.
$$

The zero survey rows of $A$ mean that changing $b$ directly changes only market residuals. When $W$ has market–survey cross weights, survey residuals still enter $A^\top Wg$ and can change the fitted $b$.

For a differentiable coefficient path satisfying the normal equations at the evaluation point, symmetry of $W$ cancels the term $-2N\dot b^\top A^\top Wg$ in the derivative. With $N>0$ and $W$ positive semidefinite, a solution also minimizes the criterion over $b$ for fixed nonlinear parameters. Positive definiteness of $A^\top WA$ makes that solution unique.

The [Rust solver](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/src/gmm.rs#L71-L116) applies Cholesky solves and one residual correction. It checks the eigenvalue rank at the dimension-scaled machine precision threshold and stops on rank loss. The reference packages use pseudoinverses. No ridge term or cost floor was added.

1. Begin with the same supplied 13 coefficients. The pilot uses the inverse of the separate instrument Gram matrices divided by $N$ before inversion, and zero survey weights. Evaluate the moments and update the weight matrix.
2. Minimize the first weighted criterion with BFGS. Recompute the covariance and invert it for the second-stage weight.
3. Minimize again. Use the **second-stage weight used to fit** and the **covariance recomputed at the final parameters** in inference.

For each product row stack the demand and supply instrument-residual products $g_j^a$. Center each column before summing by clustering ID, $u_c=\sum_{j\in c}(g_j^a-\bar g^a)$. The aggregate block is $\sum_c u_cu_c^\top/N$. The reference specification treats aggregate and survey sampling errors as independent. Hence $S$ is block diagonal with the survey block above. Let $G$ be the full 73-by-38 Jacobian, including $-A$ for the linear coefficients. The stored sensitivity and covariance are

$$
 L=-(G^\top W G)^{-1}G^\top W,\qquad
 \widehat{\mathrm{Var}}(\hat\psi)=LSL^\top/N.
$$

The raw results follow PyBLP in storing $LSL^\top$. The labeled covariance CSV divides by $N$. Reported standard errors use the square root of that scaled diagonal. Curvature of the profiled criterion is a diagnostic only. It never enters this sandwich.

## 5. Why the fast score works

### How the survey signs and weights translate

Let $D_r=u_{10+r}>0$ be a fixed conditioning mass and $u_r$ the pooled numerator. The two Lean results use different coordinates. To compare them, take a symmetric weight and hold it fixed within the GMM stage.

| Quantity | [Survey adjoint](../../MathEconLibExamples/Econometrics/PetrinSurveyAdjoint.lean) | [Joint theorem](../../MathEconLibExamples/Econometrics/PetrinFull.lean) and [Rust score](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/src/petrin.rs#L340-L359) |
|---|---|---|
| Survey residual | $m_{s,r}=u_r/D_r-\mathrm{target}_r$ | $g_{s,r}=\mathrm{target}_r-u_r/D_r$ |
| Objective | $Q_m=m^\top Hm/2$ | $Q_g=N g^\top Wg$ |
| Coefficient on $\dot u_r$ | $(Hm)_{s,r}/D_r$ | $-2N(Wg)_{s,r}/D_r$ |

Let $S$ be diagonal with $+1$ on market rows and $-1$ on survey rows. Set $m=Sg$ and $H=SWS$. Then $Hm=SWg$ and $Q_g=2NQ_m$. This reverses the signs of both market–survey blocks of the weight matrix. The diagonal blocks stay fixed. The [sign check](../../MathEconLibTest/Econometrics/PetrinSurveyAdjoint.lean) proves the underlying matrix identities in any finite dimension. The benchmark uses a block-diagonal weight, so it cannot by itself detect a missed cross-weight sign.

### A constant survey ratio can change the score

The [joint example](../../MathEconLibTest/Econometrics/PetrinFull.lean) applies `joint_profiled_ten_ratio_GMM` to one market, one product and one draw of weight one. Set $\delta=\mu=0$, so $q=s=1/2$. Take observed price $p=2$, cost $c(x)=1+x$ and price sensitivity $\alpha(x)=2/(1-x)$. Near zero the pricing equation holds exactly,

$$
M(x)(p-c(x))=\alpha(x)q(1-q)(1-x)=\tfrac12.
$$

At zero, cost is positive and $M(0)^{-1}=2$. Each of the ten ratios conditions on the whole group, with mass one, numerator $1/2$ and target one. Each survey residual is therefore $1/2$. The two market residuals share a fitted coefficient $b$ and equal $(\log(1+x)-b,-b)$. Use $N=1$ and an identity weight with a symmetric off-diagonal entry $\rho$ linking the first market row and the first survey row.

The normal equation is $\log(1+x)-2b+\rho/2=0$. For $\rho=1/2$, the fitted path has $b(0)=1/8$ and $b'(0)=1/2$. At zero, the two market entries of $Wg$ are $1/8$ and $-1/8$. They sum to zero, so the coefficient derivative cancels. Only the first market row changes when $b$ is held fixed. **Lean checks $Q_g'(0)=2(1/8)=1/4$.**

For comparison, the same equation gives $Q_g'(0)=\rho/2$. Dropping the cross weight gives zero. Reversing only the survey residual and keeping the original cross weight gives $-1/4$. These comparisons concern the synthetic example. The benchmark sets the cross weight to zero.

### Computing the gradient

The optimizer needs one scalar objective gradient. Its coefficients on $\delta$ and $\log c$ are the relevant rows of $2Z Wg$ using the aggregate block of $Wg$. The coefficient on survey numerator $r$ is $-2N(Wg)_{63+r}/u_{10+r}$ using one-based indexing. Denote the first two payoff vectors by $d$ and $b_c$.

For each firm solve $M_f^\top\lambda_f=b_{c,f}/c_f$ with componentwise division. The supply contribution is now $\lambda_f^\top\dot M_f\eta_f$. For one draw on this block let $B_f=q_f^\top\eta_f$ and $L_f=q_f^\top\lambda_f$. Omitting the draw weight, the contribution becomes

$$
 \dot\alpha\left[\sum_{j\in f}q_j\lambda_j\eta_j-B_fL_f\right]
 +\sum_{j\in f}\dot q_j\,\alpha
 \left[\lambda_j(\eta_j-B_f)-\eta_j L_f\right].
$$

Add the survey rewards to the bracketed probability payoff, including the price factor on its supply component, to form $r_i$. Solve once per market for $z$ in $H^\top z=d+\sum_iw_i C_i r_i$. The remaining utility contribution is $\sum_i w_i (C_i(r_i-z))^\top\dot\mu_i$ in addition to the direct price-slope term above. This uses one demand adjoint and one adjoint per firm block regardless of parameter count. It avoids materializing the full probability derivative tensor during optimization.

At every reported stage the code independently evaluates the complete forward Jacobian for inference. The reverse and forward routes share the inversion and pricing equations. The two PyBLP implementations and the central perturbations provide additional checks. Speed differences also include the choice of inversion algorithm, batching, data layout, and native linear algebra.


## 6. Pricing uncertainty after the fit

The [post-estimation calculation](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/src/derived.rs) holds observed prices, shares, characteristics, ownership and simulation nodes fixed. Write $V_\theta$ for the 13-by-13 nonlinear block of the **joint** parameter covariance including division by $N$. For each scalar output $u$, the reported delta-method standard error is $\sqrt{\nabla_\theta u^\top V_\theta\nabla_\theta u}$.

For own-price elasticity $\varepsilon_j=(p_j/s_j)\partial s_j/\partial p_j$, the gradient along the share-matching path uses

$$
 \dot\varepsilon_j=-\frac{p_j}{s_j}\sum_iw_i\left[
 \dot\alpha_i q_{ij}(1-q_{ij})+\alpha_i(1-2q_{ij})\dot q_{ij}\right].
$$

This distinguishes the own-price change, which holds quality fixed, from the parameter perturbation, which re-inverts shares. The log-cost derivative gives $\dot c_j=c_j\dot{\log c_j}$. At fixed prices, markup has the opposite derivative and the same standard error. The standard error of the price-cost margin is the cost standard error divided by price. These quantify the fitted parameter component of uncertainty. They exclude new shocks, resampling of product shares and prices, integration uncertainty, and uncertainty over the equilibrium selection rule.

The files identify vehicles by year and zero-based row position within the year, preserving the product file order. The price Jacobian is stored as contiguous row-major little-endian float64 market blocks in chronological order. Each block has one row per share and one column per price, with dimensions given by the row counts in the product output. There is no cross-market padding.

## 7. Formal coverage

The Lean files extend [PetrinSurveyAdjoint](../../MathEconLibExamples/Econometrics/PetrinSurveyAdjoint.lean) and have [exact example applications](../../MathEconLibTest/Econometrics/PetrinFull.lean). They are independent of the Rust compiler.

- [PetrinFull](../../MathEconLibExamples/Econometrics/PetrinFull.lean) composes finite-logit derivatives, the pricing equations, the target-minus-model survey residual derivatives, and profiled IV into the derivative of the two-block criterion. The ten-ratio result accepts a symmetric fixed weight, including cross-block terms. The application specializes it to a block-diagonal weight. Separate theorems cover sensitivity, cluster outer products and ratio covariance centering.
- [PetrinPullback](../../MathEconLibExamples/Econometrics/PetrinPullback.lean) verifies the firm-level contraction and cancellation of the mean-utility tangent via the share adjoint. Its outside option need not have zero probability.
- [PetrinCurvature](../../MathEconLibExamples/Econometrics/PetrinCurvature.lean) treats the full finite menu and a firm's principal block of the same probability covariance. Positive probabilities, outside mass, draw weights and positive slopes give strict positivity.
- [PetrinElasticities](../../MathEconLibExamples/Econometrics/PetrinElasticities.lean) covers the own-elasticity derivative, the fixed-price transformations of costs and the scalar delta-method covariance identity.

The mathematical derivative statements are conditional on smooth paths, exact local equations, relevant inverse identities, positive conditioning masses and costs, and the IV normal equations. The curvature argument supplies invertibility under its stated hypotheses. The code checks numerical residuals separately. The proofs do not certify hardware arithmetic, successful convergence of BFGS, global optimality of firms' prices, identification, a sampling CLT, or frequentist coverage.

## 8. Comparing two profiled gradients

The [seven-point diagnostic](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/reference/profile_check.py) holds the nonlinear coefficients and the second-stage weight fixed. Label the Rust and local Unified.6 calculations $r$ and $u$. Both evaluate $g_e=g_{0,e}-Ab_e$. The matrix $A$ has zero survey rows. Let $G_r$ be the first 13 columns of the Rust Jacobian, with the 25 linear coefficients held fixed. For symmetric $W$ the profiled normal equations imply that the gradient can be computed with $L_r=2N G_r^\top W$.

Let $d_r,d_u$ be the gradients actually returned. In exact algebra,

$$
d_r-d_u=(d_r-L_rg_r)+L_r(g_r-g_u)+(L_rg_u-d_u).
$$

The first term checks Rust reverse mode against its full Jacobian. The last term compares both derivatives using **the same** moment vector. The middle term contains the contribution $-L_r A(b_r-b_u)$ and the effect of differences in $g_0$. The program computes the contribution of the coefficient difference from the final 25 Jacobian columns, which equal $-A$. The diagnostic never changes an optimizer input.

Across the [seven local evaluations](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/results/profile_check.csv) the maximum coordinate difference was $3.28\times10^{-5}$ or less. The maximum last term was below $3.50\times10^{-8}$. Removing the linear coefficient contribution alone left a discrepancy below $5.31\times10^{-8}$. This local comparison isolates where the discrepancy enters the calculation. It does not attribute every digit to one linear algebra routine. The [archived Unified results](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/results/seven.csv) come from a different environment, so their raw gradients are reported separately.

## 9. One worker pool, two ordered passes

[Mirlind Mustafa’s Unified.6 implementation](https://github.com/mmecon/pyblp_unified/blob/bc502587a6c1b74143aa57128aedabafc6f31fe2/pyblp/_petrin_parallel.py) assigns groups of markets to processes for one GMM step. The [Rust executor](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/src/workers.rs) starts one team at the first market calculation and joins it after the last Hessian. Threads claim the larger markets first, in descending order of product count. Assignment can change between evaluations. Within each evaluation the same thread solves a market and computes its reverse contribution.

### What must travel between markets?

Consider average family size among minivan buyers. A year with twice the mass of minivan buyers should carry twice the weight. Let $a_t$ be the total family size weighted by minivan choice probabilities and $b_t$ the mass of minivan buyers in year $t$. The residual and its differential along the inverted path are

$$
g_r=y_r-\frac{\sum_t a_t}{\sum_t b_t},
\qquad
dg_r=-\frac{\sum_t da_t}{\sum_t b_t}.
$$

Each $b_t$ is fixed by the observed product shares. Averaging the 13 yearly ratios would generally change the model. The same pooling requirement determines the work split for the other nine ratios.

1. **Local calculation.** At the current parameter vector, each worker solves demand and recovers costs. It returns mean utilities, log costs and the 20 numerator and denominator contributions. Draw probabilities, markups and ownership matrices stay on that worker.
2. **Global calculation.** The [Petrin adapter](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/src/petrin.rs) restores year order, pools the ratios, profiles the 25 linear coefficients and forms $Wg$. It sends the weights in Section 5 back to the workers. All markets therefore use the same fitted coefficients and survey denominators.
3. **Local derivative.** Each worker consumes its retained state and returns a 13-component score per market. The coordinator sums these in year order. It uses the same pool for full forward evaluations of the Jacobian and survey covariance at the estimates. The two diagnostic Hessians still use both sides of all 13 perturbations.

### Reuse and verification

The executor takes a cost hint per index and offers `map` and `two_pass`. A second estimator supplies its own local solve, global calculation and reverse function. The local state can even have a Rust type that cannot be sent between threads. A one-worker call runs inline. Every parallel batch uses fresh reply channels and checks that each index occurs once. If a solve or the global calculation fails, closing the return channels cancels the reverse pass. The next trial cannot receive the previous trial's weights.

[OrderedMarketReduction](../../MathEconLibExamples/Econometrics/OrderedMarketReduction.lean) proves that gathering correct indexed replies from a permutation and then folding in canonical order gives the serial result. The two-pass theorem composes this identity through a global calculation and correct retained states. It requires no associativity or commutativity of addition. This matters for floating-point sums. The [two-market Lean example](../../MathEconLibTest/Econometrics/PetrinFull.lean) receives replies in reverse order, computes $1/(2+3)$ and returns $[4/5,1]$ in the original order. The Rust test `global_weight_applies_to_local_residuals` runs the same example with one and two workers.

Lean assumes correct replies for each job. Rust tests cover indexing, same-thread state, cancellation and reuse after errors. The [paired benchmark](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/reference/workers.sh) separately checks the serialized outputs against a fresh serial fit. Equality on these data does not certify the scheduler, the BLAS implementation or arithmetic on another machine.

### Check the proof boundary

Run the following from the repository root in Bash. The compiled audit checks all eight example modules and both test modules. The source audit checks the anonymous examples in each test file.

```bash
out=.lake/petrin-checks
mkdir -p "$out"
modules=(
  MathEconLibExamples.Econometrics.{MixedLogitScore,OrderedMarketReduction,QuadraticGMM}
  MathEconLibExamples.Econometrics.Petrin{Full,Pullback,Curvature,Elasticities,SurveyAdjoint}
  MathEconLibTest.Econometrics.Petrin{Full,SurveyAdjoint}
)
lake build "${modules[@]}"
lake env lean --run scripts/CheckProofIntegrity.lean "$out/compiled.json" "${modules[@]}"
for name in PetrinFull PetrinSurveyAdjoint; do
  lake env lean --run scripts/CheckProofIntegrity.lean --source "$out/$name.json" \
    "MathEconLibTest/Econometrics/$name.lean" "MathEconLibTest.Econometrics.$name"
done
```

The audit permits only `propext`, `Quot.sound` and `Classical.choice`. The numerical checks in [the reproduction instructions](https://github.com/vaguiarl/rust-blp/blob/f969e68699cc7499e46321b25820ace4f42d1e7c/docs/petrin/README.md#reproduction) exercise the separate Rust implementation.
