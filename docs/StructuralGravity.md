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
trade implies equal shipments $x$ in both directions. Cancelling country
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
$(1-\sigma)\kappa$ by `AVW.Equilibrium.recover_costs`. One two-country
rectangle alone cannot identify both coefficients. Extra rectangles must agree.

[Identification](../MathEconLibExamples/Trade/Identification.lean) also shows
why the elasticity requires additional information. One can change $\sigma$
and rescale both cost coefficients to preserve the entire kernel.
These statements concern exact positive tables. A recorded zero in a noisy
sample calls for a separate observation model or estimation criterion.
