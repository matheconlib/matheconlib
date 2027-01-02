/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.RevealedPreference.Afriat
public import MathEconLib.RevealedPreference.AfriatGeometry
public import MathEconLib.RevealedPreference.Basic
public import MathEconLib.RevealedPreference.Choice
public import MathEconLib.RevealedPreference.GARP
public import MathEconLib.RevealedPreference.HomotheticIntegrability
public import MathEconLib.RevealedPreference.InfiniteAfriat
public import MathEconLib.RevealedPreference.WGARP

/-!
# Revealed preference and homothetic demand

Afriat's theorem connects GARP, positive-multiplier Afriat inequalities, and a continuous,
concave, strictly increasing utility rationalization of finite observations. The rationalizing
utility is an explicit finite lower envelope of affine functions. The choice interface embeds
observed utility maximization in the library's existing `ChoiceFunction` API.

`AfriatGeometry` contains the certificate definitions and affine-envelope construction,
independently of GARP. `GARP` constructs certificates from the revealed-preference graph;
`Afriat` combines these ingredients into the economic equivalences.

`InfiniteAfriat` proves Reny's characterization for arbitrarily many observations,
nonnegative nonzero prices, and nonnegative choices. Its utility is nondecreasing,
quasiconcave, and semistrictly increasing; rationalization includes strict comparisons
for strictly cheaper alternatives. The proof fixes positive rational-pair margins
before taking finite subfamilies and applies compactness in an ordinary real utility
cube. No continuity, concavity, or uniqueness conclusion is asserted for infinite data.

`WGARP` reuses finite Afriat on each pair of observations to characterize WGARP by
continuous, strictly increasing, sign-asymmetric numerical preferences and finite
coherent coalitional multi-utility. Its choice interface accommodates cyclic preferences.

For homothetic demand, the Slutsky conditions on unit-income demand construct
one utility whose unique maximizer is the observed bundle at every positive income
and every price in the supplied open convex domain of strictly positive prices.
Clients with unit expenditure and supporting Hicksian demand can import
`UnitExpenditure` directly. This gives the same choice conclusion on their
supplied open domain of strictly positive prices. For strictly positive prices summing
to one, `maximizers_unitExpenditureUtility_normalized` uses only derivatives along
the simplex directions `uᵢ - p`, together with global support and contact.

See the leaf modules for hypotheses, sources, and proof provenance, and
`MathEconLibExamples.RevealedPreference` for checked applications.
-/
