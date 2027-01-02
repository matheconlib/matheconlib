/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

import MathEconLib

/-!
# Barycenters of countably supported measures: API pin

The public result keeps the support in the convex hull itself, not just its closure.
-/

open Filter Topology

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : ℕ → ℝ} {x : ℕ → E} {z : E} (hν0 : ∀ i, 0 ≤ ν i)
    (hν : HasSum ν 1) (hz : HasSum (fun i => ν i • x i) z) :
    z ∈ convexHull ℝ (x '' {i | 0 < ν i}) :=
  HasSum.mem_convexHull (E := E) (ν := ν) (x := x) (z := z) hν0 hν hz
