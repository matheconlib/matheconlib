# From mixed-logit recovery to a fast joint BLP gradient

The [Lean checks](README.md#lean-checks) run in this checkout. Links to numerical code, data and results point to the [complete companion at `10a21b7f`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/README.md).

[Run the estimator](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/README.md#run-the-benchmark) · [Inspect the timing and accuracy checks](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/README.md#timing-and-accuracy) · [Read the five Lean examples](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean) · [Check pricing incentives](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/Supply.md)

**What can we calculate once, and what must we recalculate?** In this example, one table of probabilities serves demand and supply. A linear projection removes eleven coefficients from the nonlinear search. Two adjoint equations replace a separate pair of linearized solves for each parameter direction when the desired output is one gradient. Each saving has a different mathematical justification.

| Question | Lean result | Where the estimator uses the idea |
|---|---|---|
| At fixed tastes, is there a unique normalized utility vector? | [`existsUnique_utility`](../../MathEconLib/Choice/Stochastic/MixedLogit.lean#L79) | Defines the target of [market inversion](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/market.rs#L310) after normalization |
| Can a new trial utility reuse the exponentials? | [`share_eq_mixedLogit`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L119) | [`prepare` and `eval`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/market.rs#L187) |
| Can probabilities also form the pricing matrix? | [`curvature_eq_diagonal_sub_gram`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L138) | [`State::primal`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/engine.rs#L134) and [`gram_solve`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/engine.rs#L32) |
| Can derivatives of the fitted coefficients be omitted? | [`profile_derivative`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L182) | [`Design::profile`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/stats.rs#L241) and [`Profile::eval`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/stats.rs#L415) |
| Can we compute the objective derivative without solving forward in each direction? | [`coupled_adjoint`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L155) | [`State::reverse`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/engine.rs#L199) |
| When can selected feasible deviations rule out all constant marginal costs? | [`no_constant_costs_of_two_sided_dominance`](../../MathEconLibExamples/Econometrics/MixedLogitCostExclusion.lean#L126) | [Separate deviation test](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/Supply.md#can-another-cost-vector-rescue-a-flagged-price) |

The Lean column identifies exact statements. The derivations below connect their hypotheses to the model. Rust implements the numerical method separately. The [five small applications](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean) prove the required inputs on exact examples. From the repository root, with the pinned toolchain and Mathlib cache, run

~~~sh
lake build MathEconLibTest.Econometrics.MixedLogitAutomobile
~~~

This builds the proofs without the automobile files, Apple Accelerate or PyBLP. The core recovery theorem is in `MathEconLib.Choice.Stochastic.MixedLogit`. Computation-specific results live in `MathEconLibExamples.Econometrics.MixedLogitAutomobile` and `MathEconLibExamples.Econometrics.MixedLogitCostExclusion`.

## 1. Recover utilities at fixed tastes

Suppress the market index. Let $i$ index draws with weights $w_i$, income $y_i>0$ and shocks $\nu_i$. Let $j$ index inside products. For the outside option set utility to zero. Write

$$
a_{ij}=x_j^\top L\nu_i-\alpha p_j/y_i,\qquad
q_{ij}=\frac{\exp(\delta_j+a_{ij})}{1+\sum_k \exp(\delta_k+a_{ik})},
\qquad s_j=\sum_i w_i q_{ij}.
$$

Here $\theta=(\operatorname{vech} L,\alpha)$ contains fifteen lower-triangular loadings and a price parameter. At each $\theta$ the target is $s(\delta,\theta)=s^{obs}$. The [Berry, Levinsohn and Pakes (1995) automobile paper](https://www.its.caltech.edu/~mshum/gradio/papers/BerryLevinsohnPakes1995.pdf) motivates this inversion and the joint demand and supply moments. The benchmark specifies its own starts, instruments and numerical controls.

**Existence and uniqueness.** The core Lean proof works with a probability law, a finite menu, measurable real taste shifts and strictly positive target shares. It does not require finite moments of the shifts. In the spirit of [Norets and Takahashi (2013)](https://anorets.github.io/papers/inverseccp.pdf), move to normalized attractions on the closed simplex. The continuous map preserves faces. [A fixed-point argument](../../MathEconLib/Choice/Stochastic/MixedLogit/Recovery.lean#L52) supplies an inverse. If two normalized attraction vectors differ, take the goods whose attractions increased. Their aggregate share rises strictly under mixed logit, contradicting equal shares. This is the [group-gain argument](../../MathEconLib/Choice/Stochastic/MixedLogit/Recovery.lean#L97). [Berry, Gandhi and Haile (2013)](https://www.econometricsociety.org/publications/econometrica/2013/11/01/connected-substitutes-and-invertibility-demand) study injectivity under more general substitution conditions. The Lean proof specializes to its own strict group condition.

**Why the mass matters.** The supplied integration rows sum to $m_w=0.15407041388014$ per market. To use the probability theorem, divide **both** the weights and inside targets by $m_w$ and append outside probability $1-\sum_j s_j^{obs}/m_w$. With positive weights and inside shares and $\sum_j s_j^{obs}<m_w$, these are admissible inputs. Multiplying the inside equations back by $m_w$ gives precisely the original system. Normalizing the weights alone changes the inverse. [Rust](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/market.rs#L116) preserves the supplied mass. This gives conditional recovery for each trial specification. Several taste vectors can fit the shares by changing $\delta$. Estimating tastes requires restrictions across products and markets.

## 2. Separate changes in utility from changes in tastes

Freeze $\theta$ and the draws for one inversion. Use a reference vector $d$ and shifts $b_i$. Define

$$
F_{ij}=\exp(d_j+a_{ij}-b_i),\qquad o_i=\exp(-b_i),\qquad
u_j=\exp(\delta_j-d_j).
$$

The key cancellation is $F_{ij}u_j=o_i\exp(\delta_j+a_{ij})$. The same $o_i$ multiplies the entire denominator, **including the outside option**. Consequently

$$
D=o+Fu,\qquad q_{ij}=F_{ij}u_j/D_i,\qquad
s=u\odot F^\top(w\oslash D).
$$

Here $\odot$ and $\oslash$ on vectors act coordinatewise. [`factor_coordinate` and `scaledDenominator_eq`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean) give the row argument. `share_eq_mixedLogit` sums it for arbitrary real weights. In the [first check](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean#L24) two types choose the product with probabilities $2/3$ and $6/7$. Every reference and every pair of shifts preserve the observed share $16/21$.

In [`prepare`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/market.rs#L187), $d$ is the previous solution and $b_i=\max(0,\max_j(d_j+a_{ij}))$. With $I$ draws and $J$ inside products, each inner update uses $J$ exponentials for $u$ and two matrix-vector products. Directly rebuilding all inside exponentials would use $IJ$ exponentials per update. The arithmetic for the products still scales as $IJ$. In the [median run](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/results/median-run.txt), the [market counter](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/market.rs#L321) recorded 42,779 evaluations, including trial steps. Reuse matters even within one outer evaluation. A change in $\theta$ requires a new $F$. This is related to the exponentiated-utility rearrangement of Brunner, Heiss, Romahn and Weiser (2017) described under [PyBLP's nonlinear fixed point](https://pyblp.readthedocs.io/en/stable/_api/pyblp.Problem.solve.html). PyBLP also offers accelerated alternatives.

**What the solver carries forward.** Set $g=\log s^{obs}-\log s$. For a proposed step $h$ and $y=g(\delta)-g(\delta+h)$, the [inverse Broyden update](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/market.rs#L382) is

$$
C^+=C+\frac{(h-Cy)h^\top C}{h^\top Cy}.
$$

Multiplying by $y$ shows $C^+y=h$ whenever the denominator is nonzero. This secant equation is the reason a small change in tastes can leave useful information for the next solve. The program stores $C$ by market, accepts only a strict decrease in $\lVert g\rVert_\infty$, resets an unreliable update and can try damped Newton steps. It checks the residual again for each trial. See [Broyden (1965)](https://doi.org/10.2307/2003941). [Fukasawa (2024)](https://arxiv.org/abs/2404.04494) studies outside-share corrections and acceleration. The timed [call to `solve`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/engine.rs#L134) sets the optional outside-share correction to `false`. The convergence and timing of this search are empirical questions.

## 3. Use one curvature calculation for two economic problems

The surplus perspective connects integration to substitution. In the finite model define

$$
\Phi(\delta)=\sum_i w_i\log\left(1+\sum_j e^{\delta_j+a_{ij}}\right).
$$

Direct differentiation gives, for column vectors of inside probabilities $q_i$,

$$
\nabla\Phi=s,\qquad A=\nabla^2\Phi=\sum_i w_i D_i,\qquad
D_i=\operatorname{diag}(q_i)-q_iq_i^\top.
$$

This is the logit instance of the gradient representation in [Fosgerau, McFadden and Bierlaire (2010 working paper)](https://transp-or.epfl.ch/documents/technicalReports/FosgMcFaBier10.pdf). The inversion solves the first-order condition for minimizing $\Phi(\delta)-(s^{obs})^\top\delta$, a finite example of the surplus duality discussed by [Chiong, Galichon and Shum (2016)](https://www.its.caltech.edu/~mshum/papers/convexpaper.pdf). The code solves the share equations directly.

For any $h$, $h^\top D_i h$ is the variance of a random payoff equal to $h_j$ on choosing $j$ and zero on choosing the outside option. Every choice has positive conditional probability, so this variance is positive for $h\ne0$. It follows that $A$ is positive definite for nonnegative weights of positive total mass. The outside option anchors the level. This finite-dimensional argument explains local nonsingularity. The global existence argument above has different premises.

Hold $\delta$ fixed for a price deviation. Each draw has the same price slope magnitude $\tau_i=\alpha/y_i$ across products. Thus $-\partial s/\partial p=\sum_i w_i\tau_iD_i$ is symmetric. For a firm selling products $f$, let $Q_f$ contain the corresponding columns of the **full-market** probabilities. Restrict the derivative to the firm's rows and columns. With $a_i^p=w_i\tau_i$ and $R_{ij}=\sqrt{a_i^p}q_{ij}$,

$$
M_f=\operatorname{diag}(Q_f^\top a^p)-R_f^\top R_f,\qquad
M_f m_f=s_f^{obs},\qquad c_f=p_f-m_f.
$$

The last two equations recover margins and costs from the interior multiproduct Bertrand conditions. Restriction to a firm never renormalizes a consumer's probabilities. A rival product still affects the denominator. A principal block of a positive definite matrix is positive definite, so the same argument supports these solves for $\alpha>0$.

**Where Lean enters.** For any nonnegative $a_i$, `curvature_eq_diagonal_sub_gram` rewrites each entry of $\sum_i a_iD_i$ using $\sqrt{a_i}\sqrt{a_i}=a_i$. Take $a_i=w_i$ for the share derivative and $a_i=w_i\tau_i$ for a pricing block. [`gram_solve`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/engine.rs#L32) uses a symmetric rank update and Cholesky solve. In the one-product check, $a=4$ and $q=1/2$ give $4q(1-q)=2-1=1$. The formal statement checks the matrix identity. The variance argument and the derivation from firm incentives are given here. Signed quadrature, product-specific price slopes or general ownership weights require rechecking these steps.

## 4. Eliminate eleven coefficients once per trial

Stack all $n=2{,}217$ observations. Demand has five regressors $X_D$ and 13 instruments $Z_D$. Log costs have six regressors $X_S$ and 18 instruments $Z_S$. Let $\ell(c)=\log(\max(c,0.001))$ componentwise. For one GMM stage form

$$
y(\theta)=\frac1n
\begin{pmatrix}Z_D^\top\delta(\theta)\\ Z_S^\top\ell(c(\theta))\end{pmatrix},
\qquad
T=\frac1n\operatorname{blockdiag}(Z_D^\top X_D,Z_S^\top X_S),
\qquad \eta=(\beta^\top,\gamma^\top)^\top.
$$

The 31 moments are $y-T\eta$. With $W=U^\top U$ fixed, set $Y=Uy$ and $P=UT$. For full column rank of $P$,

$$
\widehat\eta=(P^\top P)^{-1}P^\top Y,\qquad
r=Y-P\widehat\eta,\qquad P^\top r=0,\qquad Q=n\,r^\top r.
$$

This is the concentrated IV step in [Conlon and Gortmaker (2020), as implemented in PyBLP](https://pyblp.readthedocs.io/en/stable/background.html#estimation), and a fixed-design instance of [Golub and Pereyra (1973)](https://doi.org/10.1137/0710036). See also [O’Leary and Rust on variable projection](https://www.cs.umd.edu/~oleary/software/varpro/varpro.pdf#page=4). In [`Design::profile`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/stats.rs#L241), a Cholesky factorization of $W$ and a QR solve build the linear map from $y$ to $\widehat\eta$ once per stage. Each trial applies that map. The moment vector changes. The map remains fixed until the weight changes. The price parameter $\alpha$ enters both the inversion and the pricing matrix and stays in the nonlinear search.

The [abstract profiling result](../../MathEconLibExamples/Econometrics/MixedLogitProfile.lean#L92) proves minimization from the normal equations and a positive semidefinite criterion. For the gradient, consider any differentiable path, with a dot denoting its derivative. The cancellation is

$$
\dot Q=2n\,r^\top(\dot Y-P\dot{\widehat\eta})
      =2n\,r^\top\dot Y-2n\,(P^\top r)^\top\dot{\widehat\eta}
      =2n\,r^\top\dot Y.
$$

[`profile_pairing`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L171) proves the finite-sum cancellation. `profile_derivative` supplies the calculus step for the unscaled squared norm. It needs normality only at the evaluation point and differentiability of **both** paths there. It does not need a rank assumption once those inputs are supplied. For [the checked intercept example](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean#L40), $Y=(0,2t)^\top$, $P=(1,1)^\top$ and $\widehat\eta=t$. The fitted coefficient moves, yet $2r^\top\dot Y=4t$ captures the entire derivative.

Two boundaries matter. If $P$ or $W$ varies within a differentiation step, the corresponding derivative terms must be retained. Also, $\ell$ generally has a kink at $0.001$. [The implementation](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/stats.rs#L415) sets the sensitivity to zero at and below that floor. Agreement of two implementations at the threshold would not prove classical differentiability there. Fitted endpoints in the recorded run are above the floor.

**Connection to FRAC.** The [Salanié and Wolak (2022) approximation](https://bsalanie.github.io/files/FRAC_17June2022.pdf#page=74) and our [two-type worked example](../MixedLogitFRAC.md) explain why expanding the inverse can preserve conditional linear IV while introducing nonlinear restrictions across higher-order coefficients. For example, freeing $v$ and $v^2$ as unrelated regressors changes the feasible set. The automobile run reuses projection and evaluates the full finite-draw shares. Its timing excludes FRAC initialization and the separate scalar posterior solver.

## 5. Differentiate the equations in reverse

The objective is scalar. Computing its gradient by propagating every direction through every solve would repeat much of the same work. The adjoint method described by [Giles and Pierce (2000)](https://people.maths.ox.ac.uk/gilesm/old/adjoint.html) gives a way to eliminate the unknown directional responses. Here the two restrictions are the share equation and the firms' pricing conditions. For the economic derivatives see [PyBLP, equations (18)–(22)](https://pyblp.readthedocs.io/en/stable/background.html#the-gradient).

Work in a single market at fixed observed shares, prices, draws and ownership. Stack $M_f$ into $M$ and let $m=p-c$. For a direction $h$ in $\theta$, define

$$
b=(\partial_\theta s)h,\qquad
Bu=\bigl(\partial_\delta M[u]\bigr)m,\qquad
e=\bigl(\partial_\theta M[h]\bigr)m.
$$

The derivatives in $b,e$ hold $\delta$ fixed. The matrix $B$ records the indirect effect of changing utilities, with the current margin vector held fixed in its definition. Differentiating $s=s^{obs}$ and $Mm=s^{obs}$ gives

$$
A\dot\delta=-b,\qquad
M\dot c=B\dot\delta+e.
$$

The sign in the second equation follows from $\dot m=-\dot c$. At the current profiled fit, write $g_\delta,g_c$ for the two partial derivatives of the objective delivered by [`Profile::eval`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/stats.rs#L415). The only dependence of this criterion on the nonlinear parameters within a stage runs through $\delta$ and $c$. Solve in reverse order,

$$
M^\top\lambda=g_c,\qquad
A^\top z=g_\delta+B^\top\lambda.
$$

These two right sides are independent of $h$. Transpose the pairings to obtain the derivative contributed by this market,

$$
\begin{aligned}
g_\delta^\top\dot\delta+g_c^\top\dot c
&=g_\delta^\top\dot\delta+\lambda^\top(B\dot\delta+e)\\
&=(A^\top z)^\top\dot\delta+\lambda^\top e\\
&=\lambda^\top e-z^\top b.
\end{aligned}
$$

**The Lean statement follows the computation.** [`coupled_adjoint`](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L155) takes the four displayed equations as hypotheses. Reassociating the dot products with Mathlib's `Matrix.dotProduct_mulVec` eliminates $\dot\delta$ and $\dot c$. The proof uses neither symmetry nor an explicit inverse. It remains valid for any solutions of those equations. Existence of derivatives, solvability and floating-point accuracy are distinct application obligations.

To read the [proof](../../MathEconLibExamples/Econometrics/MixedLogitAutomobile.lean#L160), follow its first rewrite. The equality $\lambda^\top (B\dot\delta)=(B^\top\lambda)^\top\dot\delta$ moves the cost sensitivity to the demand side. The hypothesis `hutility` then replaces $g_\delta+B^\top\lambda$ by $A^\top z$. The hypothesis `hdemand` supplies the minus sign. The final line uses `hcost` and `hsupply` to recover the direct cost term. This order tells the implementer which quantities to compute before constructing the demand right side.

As a sign check, take $A=2$, $M=3$, $B=5$, $b=4$, $e=7$ and $(g_\delta,g_c)=(2,6)$. The forward equations give $(-2,-1)$, the adjoints give $(\lambda,z)=(2,6)$ and both calculations give $-10$. [Lean checks all four equations](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean#L78).

### How the program avoids a tensor of pricing derivatives

For each draw and firm compute $L_{if}=\sum_{j\in f}q_{ij}\lambda_j$ and $P_{if}=\sum_{j\in f}q_{ij}m_j$. Holding $\lambda,m$ fixed while differentiating $M$, the scalar contraction is

$$
\lambda^\top M m
=\sum_i w_i\tau_i
\left(\sum_j q_{ij}\lambda_jm_j-\sum_f L_{if}P_{if}\right).
$$

Call the term in parentheses $K_i$. For product $j$ of firm $f$, its derivative with respect to $q_{ij}$ is

$$
v_{ij}=\lambda_j m_j-m_j L_{if}-\lambda_j P_{if}.
$$

Let $u_i=w_i\tau_iD_i v_i$. Then $B^\top\lambda=\sum_i u_i$. The derivative with respect to the vector of taste offsets $a_i$ after the share adjoint is $t_i=u_i-w_iD_i z$. Each multiplication by $D_i$ uses $D_i v=q_i\odot(v-\mathbf 1(q_i^\top v))$. Thus the market contributes

$$
\nabla_L Q=\sum_i\left(\sum_j t_{ij}x_j\right)\nu_i^\top,\qquad
\partial_\alpha Q=\sum_i\frac{w_i K_i-p^\top t_i}{y_i}.
$$

Keep only the lower triangle for $L$ and sum over markets. The first term in the price derivative comes from differentiating $\tau_i$ directly. Dropping that term would ignore the effect of $\alpha$ on markups even at fixed probabilities. [`State::reverse`](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/engine.rs#L199) reuses the ownership factors, forms the share Jacobian at the returned probabilities and performs these contractions. The approximate inverse from the Broyden iteration does **not** enter the analytic derivative. The componentwise formulas here explain the inputs of the Lean adjoint identity. They have a separate [forward numerical check](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/forward.rs#L61).

## 6. From a gradient to a two-step estimate

The [driver](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/fit.rs#L210) evaluates a pilot using the initial instrument weight. Each of the two subsequent minimizations holds its own weight fixed. For observation-level moment contributions $g_l$, sample mean $\bar g$ and cluster $\mathcal{C}$, the [weight update](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/stats.rs#L313) uses

$$
u_{\mathcal{C}}=\sum_{l\in\mathcal{C}}(g_l-\bar g),\qquad
S=\frac1n\sum_{\mathcal{C}}u_{\mathcal{C}}u_{\mathcal{C}}^\top,\qquad
W_{\mathrm{next}}=S^\dagger.
$$

A scalar gradient suffices during search. Standard errors need more information. At the endpoints the [forward calculation](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/forward.rs) propagates all sixteen nonlinear directions. Appending $-T$ gives the 31 by 27 Jacobian $G$ of the unprofiled moments. With $H=(G^\top W G)^\dagger G^\top W$, the [sandwich calculation](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/stats.rs#L340) uses the diagonal of $HSH^\top/n$. Pseudoinverses are numerical conventions here. One loading is on its bound and the system is ill-conditioned. Matching standard errors provides a computational check, leaving validity of inference as a separate question.

**How to read the speedup.** In the [recorded seven-worker median](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/results/median-run.txt), inversion and pricing took 397 ms, profiling took 19 ms and reverse differentiation took 236 ms. The remaining 89 ms include weight updates, forward checks, inference and optimizer overhead. The [one-worker comparison](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/results/summary.csv) gives $110.297/2.450\approx45.0$. Parallelizing markets gives another factor of $2.450/0.742\approx3.3$. The [parallel reduction](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/src/engine.rs#L404) sorts contributions back into market order. These are ratios of medians from one machine. The experiment does not assign a causal speedup to an individual proof, algorithm or language.

For a discrepancy, first compare [independent fits](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/results/accuracy.csv), then hold $W$ fixed, then hold both $W$ and $\theta$ fixed. The second-stage objective gaps are $7.47\times10^{-6}$, $6.31\times10^{-11}$ and $5.02\times10^{-11}$ respectively. Holding $W$ fixed removes most of the observed difference. The [two-step perturbation result](../../MathEconLibExamples/Econometrics/MixedLogitGMM.lean) explains why weight error enters separately in a demand example. Its hypotheses include bounds on numerical error and approximate global minimization. The automobile benchmark establishes neither a bound on the global optimum nor identification of the taste parameters.

Finally, a fitted price first-order condition is a local restriction. The [pricing note](https://github.com/vaguiarl/rust-blp/blob/10a21b7fa963d54a6a45c9c6b53b91e90f53768b/docs/automobile-blp/Supply.md) asks whether finite deviations can rule out every vector of constant marginal costs. In the [last Lean example](../../MathEconLibTest/Econometrics/MixedLogitAutomobile.lean#L97) both deviations raise revenue by one while quantities change by $+1$ and $-1$. Their inequalities require $1\le c$ and $1\le-c$. No choice of cost works. The two-sided condition is sufficient for rejection. A single feasible deviation raising revenue at unchanged quantities would also exclude every cost vector, without any strict movement in quantity. This exact example shows why deviations can add information after estimation. The empirical search and interval computations have their own assumptions and are timed separately.
