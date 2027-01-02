# Structural gravity in Lean

Import `MathEconLibExamples` and open `MathEconLib.Examples.Trade`. Rows are origins,
columns are destinations, and the diagonal records domestic sales. The examples
use finite nonempty sets and real values.

## What does doubling the cost of crossing a border do?

Give each of two regions income 3. Let domestic costs be 1 and the elasticity
of substitution be 2. With no border friction each destination spends 3/2
on each good. With international costs of 2 the equilibrium is

| Origin | Destination A | Destination B | Revenue |
| --- | ---: | ---: | ---: |
| A | 2 | 1 | 3 |
| B | 1 | 2 | 3 |
| Spending | 3 | 3 | 6 |

The [worked test](../MathEconLibTest/Trade/AndersonVanWincoop.lean) constructs
the equilibrium, checks all four cells, and rules out explaining the second table
with a unit kernel and new origin and destination factors alone.

For arbitrary incomes $y,z$ write $r=K_{11}K_{22}/(K_{12}K_{21})$. Balanced
trade implies equal bilateral sales $x$ in value terms in both directions. Cancelling country
factors gives $(y-x)(z-x)=rx^2$. The [two-region solution](../MathEconLibExamples/Trade/TwoRegion.lean)
is well defined even at $r=1$.

$$
x=\frac{2yz}{y+z+\sqrt{(y-z)^2+4ryz}}.
$$

## Given nominal incomes

The [Anderson and van Wincoop (2003) example](../MathEconLibExamples/Trade/AndersonVanWincoop.lean)
uses [equations (9)–(13)](https://doi.org/10.1257/000282803321455214).
With positive incomes $Y_i$, positive symmetric costs $\tau_{ij}$,
$\sigma>1$, and $W=\sum_i Y_i$, the fitted flows are

$$
X_{ij}=\frac{Y_iY_j}{W}\left(\frac{\tau_{ij}}{P_iP_j}\right)^{1-\sigma}.
$$

* `AVW.existsUnique_equilibrium` gives unique positive common inward and outward
  resistance indices $P$. `AVW.Equilibrium.clears` recovers both margins.
* `existsUnique_gravity_table` allows different origin and destination sets.
  Positive balanced margins and a positive kernel determine a unique table
  $X_{ij}=u_i v_j K_{ij}$. The [existence proof](../MathEconLibExamples/Trade/Scaling.lean)
  applies the library's Schauder theorem. The [uniqueness proof](../MathEconLibExamples/Trade/Gravity.lean)
  also allows zero kernel entries when a fit exists. The factors admit reciprocal rescaling.
* `gravity_iff_tetrads` tests exact fit for positive flows and a positive kernel.
  Each two-by-two rectangle must have the same cross-product ratio in $X$ and $K$.

## What identifies the border effect?

For $\log \tau_{ij}=\rho d_{ij}+\kappa b_{ij}$, a four-cell log contrast
cancels both country effects. Two rectangles with linearly independent contrasts
in log distance and the border indicator recover $(1-\sigma)\rho$ and
$(1-\sigma)\kappa$ by `AVW.Equilibrium.recover_costs`. With two regions on both
sides, every rectangle gives zero or a signed copy of the same contrast, so no
pair can identify both coefficients. Extra rectangles must agree.

[Identification](../MathEconLibExamples/Trade/Identification.lean) also shows
why the elasticity requires additional information. One can change $\sigma$
and rescale both cost coefficients to preserve the entire kernel.
These statements concern exact positive tables. A recorded zero in a noisy
sample calls for a separate observation model or estimation criterion.

## When nominal incomes adjust

Fix quantities $q_i>0$ and taste weights $w_i>0$. Write $a=\sigma-1>0$,
$v_i$ for log producer prices, and $K_{ij}=\tau_{ij}^{-a}$ for the positive
symmetric kernel. Nominal income is now $q_i e^{v_i}$. The normalized
[price system](../MathEconLibExamples/Trade/PriceAdjustment.lean) is

$$
e^{(a+1)v_i}=\sum_j A_{ij} e^{-a v_j},
\qquad A_{ij}=\frac{w_i}{q_i}K_{ij}w_j.
$$

The log update is order reversing. Raising all log prices by $t$ lowers
every updated log price by $at/(a+1)$. Together these properties imply
a contraction in the sup norm with modulus $a/(a+1)$.

* [Endowment](../MathEconLibExamples/Trade/Endowment.lean) proves existence
  and uniqueness under the displayed normalization and verifies both value margins.
  [Numeraire](../MathEconLibExamples/Trade/Numeraire.lean) proves all clearing
  log prices agree up to a common additive constant.
* [Armington](../MathEconLibExamples/Trade/Armington.lean) proves that the
  proposed spending vector solves each destination's CES problem, including
  comparisons with feasible alternatives on the boundary.

## Evaluating a counterfactual

At baseline equilibrium let $s_{ij}=X_{ij}/Y_i$ be **origin sales shares**.
Multiply each coefficient by $L_{ij}>0$. For changes in trade costs alone,
$L_{ij}=(\tau'_{ij}/\tau_{ij})^{-a}$. The [exact change equations](../MathEconLibExamples/Trade/HatAlgebra.lean)
give the normalized log price changes $h$ directly.

$$
e^{(a+1)h_i}=\sum_j s_{ij}L_{ij} e^{-a h_j}.
$$

The algebraic system has a unique solution for any positive coefficient changes.
To apply the symmetric CES clearing results, check that both kernels are symmetric.
For any proposed solution, the sup-norm error is at most $a+1$ times the
sup-norm difference between the proposal and one log update. This bound concerns
the mathematical residual. A floating-point implementation must also account for rounding.

Holding quantities, tastes, elasticity and domestic kernel entries fixed,
[real income](../MathEconLibExamples/Trade/RealIncome.lean) satisfies
$\Delta\log(Y_i/P_i)=-\Delta\log(X_{ii}/Y_i)/a$, where $P_i$ is the CES
consumption price index. The [public-import tests](../MathEconLibTest/Trade/PriceChanges.lean)
start from unit quantities and taste weights, elasticity two and a constant
kernel of one half. They check the baseline and exercise the change equations,
residual bound, spending optimum and domestic-share formula.
