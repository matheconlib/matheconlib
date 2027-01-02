# How the value of keeping a durable changes

For a consumer who already owns a durable, an extra unit of flow utility matters
today only if the consumer keeps it. Keeping it also preserves the option to enjoy
that flow tomorrow. The Bellman adjoint accounts for both effects.

This example takes the purchase inclusive values as inputs. It follows the fitted
AR(1) case of [Mirlind Mustafa's repurchase example in #957](https://github.com/matheconlib/matheconlib/pull/957),
inspired by [Gowrisankaran and Rysman (2012)](https://doi.org/10.1086/669540).
The results concern a finite grid and a specified quadrature rule.

## A checked comparative static

Take one grid point, purchase index zero, discount factor $1/2$ and a certain
return to the same state. Let the incumbent's per-period flow be
$f(s)=s-(\log 2)/2$. Its ex ante value solves

$$
v(s)=\log(1+\exp(f(s)+v(s)/2)).
$$

At $s=0$ the unique value is $\log 2$. Buying and keeping are equally likely.
The immediate derivative is $1/2$ and the derivative through continuation is
$(1/2)(1/2)=1/4$ times the total derivative. Hence

$$
v'(0)=\frac{1/2}{1-1/4}=\frac23.
$$

[The Lean application](../../MathEconLibTest/Econometrics/AR1Repurchase.lean)
constructs the solution by contraction and derives this number using the fitted
adjoint theorem. The one-point grid deliberately isolates the flow channel.
[The two-point checks](../../MathEconLibTest/Econometrics/AR1Transition.lean)
exercise the transition channel. A forecast of $3$ on $[0,2]$ gives weights
$(-1/2,3/2)$. When the forecast and upper endpoint both rise at unit speed, the
upper weight changes at rate $-1/4$. Holding the endpoints fixed would give $+1/2$.

## One solve per scalar objective

Fix a type and an incumbent. Write $x_i$ for the option value of buying on grid
point $i$, $f$ for the flow from keeping the incumbent, and $P$ for the matrix
that integrates future values using interpolation. Define

$$
k_i=f+\beta(Pv)_i,\qquad
T_i(v)=\log(e^{x_i}+e^{k_i}),\qquad
r_i=\frac{e^{k_i}}{e^{x_i}+e^{k_i}}.
$$

The value satisfies $v=T(v)$. For a scalar parameter path, dots denote derivatives.
Differentiating the update gives $\dot v=J\dot v+b$ with

$$
J_{ij}=r_i\beta P_{ij},\qquad
b_i=(1-r_i)\dot x_i+
 r_i\bigl(\dot f+\dot\beta (Pv)_i+\beta(\dot P v)_i\bigr).
$$

For $L=C+g^\top v$ with fixed $g$, solve

$$
(I-J^\top)\lambda=g,\qquad
\dot L=\dot C+\lambda^\top b.
$$

At the same solution and objective weights, reuse $\lambda$ for every parameter
direction. Each direction still needs its own source $b$. The formula follows
by pairing the forward equation with $\lambda$. The identity itself only needs
the two linear equations. Existence and uniqueness follow if every absolute
row sum of $J$ is below one.

A stronger sufficient condition for the value and its derivative is a common
$q<1$ with $\sum_j|\beta(s)P_{ij}(s)|\le q$ for every row near the evaluation
point $t$. The logit aggregator is 1-Lipschitz in $k$, so the Bellman update
contracts in the sup norm. To see why the solution is differentiable, solve
for the tangent $d$ and set $a(s)=v(t)+(s-t)d$. The tangent equation makes
the residual $T_s(a(s))-a(s)$ first-order zero. The bound

$$
\|v(s)-a(s)\|_\infty
\le \frac{\|T_s(a(s))-a(s)\|_\infty}{1-q}
$$

then proves $v'(t)=d$. This argument uses the derivative of a single update
evaluated on an affine path. It avoids differentiating a sequence of iterations.

## Where the transition derivative comes from

Form $n>2$ lag–lead pairs $(u_m,y_m)$ from a type's purchase inclusive values.
With nonzero lag variation, fit the raw slope, cap it at $\pm c$ with $c>0$,
then refit the intercept and innovation scale using that slope.

$$
\rho_0=\frac{\sum_m (u_m-\bar u)(y_m-\bar y)}{\sum_m (u_m-\bar u)^2},
\quad \rho=\max(-c,\min(c,\rho_0)),\quad
a=\bar y-\rho\bar u,\quad
\sigma^2=\frac{\sum_m(y_m-a-\rho u_m)^2}{n-2}.
$$

Strictly inside the interval, $\dot\rho=\dot\rho_0$. Strictly outside,
$\dot\rho=0$. Even with an active cap, $a$ and $\sigma$ may move. The proof
requires positive residual variance and excludes equality at either threshold.
For instance, the path $(0,1,0,2)$ yields $\rho_0=-3/2$. A cap of $19/20$
fixes the fitted slope at $-19/20$ in a neighborhood.

At quadrature node $z_m$ with fixed weight $w_m$, form
$y=a+\rho x_i+\sigma z_m$. For distinct fixed neighbors with coordinates $l,h$,
use the upper weight $u=(y-l)/(h-l)$. Its derivative is

$$
\dot u=\frac{\dot y-\dot l-u(\dot h-\dot l)}{h-l},\qquad
\dot y=\dot a+\dot\rho x_i+\rho\dot x_i+\dot\sigma z_m.
$$

The lower and upper entries receive $w_m(1-u,u)$ and their derivatives receive
$w_m(-\dot u,\dot u)$. Equal neighbor indices mean a clamped endpoint with
derivative zero. Thus normalized weights give row mass one and derivative row
mass zero. Signed extrapolation can increase the absolute row sum, so check
the bound on the assembled matrix.

### A diagnostic for the shared example

Using the four columns of `fitted.inclusive_values` in the pinned
[synthetic fixture](https://github.com/matheconlib/matheconlib/blob/efec183ee61ed7e1f52f948b0307ce498457b5b6/docs/dynamic-repurchase/reference.json),
recompute the [fitted transition](https://github.com/matheconlib/matheconlib/blob/efec183ee61ed7e1f52f948b0307ce498457b5b6/docs/dynamic-repurchase/check.py#L12-L38)
with $c=0.95$, ten grid points, five normal quadrature nodes and $\beta=0.4$.
The last column counts node forecasts strictly above the top of the grid.

| Type index | Raw slope | Fitted slope | Upper extrapolations out of 50 |
| --- | ---: | ---: | ---: |
| 0 | −0.438742 | −0.438742 | 1 |
| 1 | −0.833272 | −0.833272 | 4 |
| 2 | −1.023725 | −0.950000 | 2 |
| 3 | −1.048470 | −0.950000 | 4 |

These are floating-point diagnostics at the stored paths. The maximum discounted
absolute row sum is approximately 0.4 after aggregating nodes. A point check
alone cannot certify a uniform neighborhood. The diagnostic also explains why
a gradient check should include both active caps and moving endpoints.

## Using the Lean modules

Import `MathEconLibExamples.Econometrics.AR1Repurchase`. The namespaces below
are relative to `MathEconLib.Examples.Econometrics`.

| Module | Entry point | Use |
| --- | --- | --- |
| `BellmanAdjoint` | `existsUnique_adjoint`, `existsUnique_tangent`, `pullback` | Finite signed linear systems |
| `ContractivePath` | `hasDerivAt_fixedPoint` | Transfer an affine approximation to any locally uniformly contractive fixed point |
| `RepurchaseBellman` | `hasDerivAt_step`, `adjoint_derivative` | Logit update with a supplied differentiable transition and value path |
| `RepurchaseFixedPoint` | `existsUnique_fixedPoint`, `differentiableAt_value` | Construct the value and prove differentiability under contraction |
| `AR1Fit` | `clippedSlope_hasDerivAt`, `fit_hasDerivAt` | Differentiate the capped fit, intercept and residual scale |
| `AR1Transition` | `hasDerivAt_transition`, `sum_transitionDeriv` | Propagate grid and fit changes through fixed interpolation branches |
| `AR1Repurchase` | `hasDerivAt_kernel`, `adjoint_of_fitted_path` | Compose the fitted transition and the value adjoint |

Run the application and interpolation checks from the repository root.

```sh
lake build MathEconLibTest.Econometrics.AR1Repurchase MathEconLibTest.Econometrics.AR1Transition
```

### Scope and extension to learning

To use the result with the checker, verify that its lag-variation fallback and
scale floor are inactive, supply derivatives of its grid construction, and check
that neighbor choices are locally stable. At a kink, test the two sides separately.
The theorem treats a fixed grid size and fixed quadrature weights and nodes.

For Bayesian learning, index a state by the pair of grid point and posterior.
Supply the resulting transition and its derivative, including belief updates
and changes in mixture probabilities, to `RepurchaseBellman` and
`RepurchaseFixedPoint`. Those two modules do not import the AR(1) fit.

The simultaneous update of purchase values, holdings, sales equations and
mean utilities still needs its own derivative and stability analysis. No claim
about full inversion, estimator accuracy or runtime follows from this block.
