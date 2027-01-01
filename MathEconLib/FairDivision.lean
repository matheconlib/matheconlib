/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.FairDivision.Indivisible.Basic
public import MathEconLib.FairDivision.Indivisible.Fairness
public import MathEconLib.FairDivision.Indivisible.RoundRobin

/-!
# Fair division of indivisible goods

`Alloc G I` records the owner of every good in a finite set `G`, so allocations are complete and
disjoint by construction. `IsEF` and `IsEF1` state envy-freeness for additive valuations, and
under `NonnegOn G w`, `exists_isEF1` obtains an EF1 allocation for any finite nonempty set of
agents from round-robin picking.
-/
