/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

import MathEconLib

/-!
# Systems with positive matrices: API pins

This client imports only the public `MathEconLib` umbrella. The pins restate the definition and the
exact types. `MathEconLibTest/Spatial/Gravity/PriceSystemExponents.lean` applies the main theorem.
-/

-- This module only contains `example`s.
set_option linter.privateModule false

open MathEconLib.BirkhoffHopf

namespace MathEconLibTest.ForMathlib.BirkhoffHopfSystems

universe uH uS

variable {H : Type uH} {S : Type uS} [Fintype H] [Fintype S]

example (A : H → Matrix S S ℝ) (α : H → H → ℝ) (z : H → S → ℝ) (k : H) (i : S) :
    logMulVecSystem A α z k i =
      Real.log ((A k).mulVec (Real.exp ∘ fun j ↦ ∑ l, α k l * z l j) i) := rfl

example [Nonempty S] : ∀ {A : H → Matrix S S ℝ}, (∀ k i j, 0 < A k i j) → ∀ {q : H → ℝ},
    (∀ k, 1 ≤ q k) → (∀ k, CrossRatioBound (A k) (q k)) →
    ∀ (α : H → H → ℝ) (x y : H → S → ℝ) (k : H),
    spread (logMulVecSystem A α x k - logMulVecSystem A α y k) ≤
      ∑ l, (q k - 1) / (q k + 1) * |α k l| * spread (x l - y l) :=
  spread_logMulVecSystem_sub_le

example : ∀ (o : S) {A : H → Matrix S S ℝ}, (∀ k i j, 0 < A k i j) → ∀ {q : H → ℝ},
    (∀ k, 1 ≤ q k) → (∀ k, CrossRatioBound (A k) (q k)) → ∀ {α : H → H → ℝ} {w : H → ℝ},
    (∀ k, 0 < w k) → ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
    (∀ k, (q k - 1) / (q k + 1) * ∑ l, |α k l| * w l ≤ θ * w k) →
    ∃! z : H → S → ℝ, ∀ k, z k o = 0 ∧
      ∀ i, logMulVecSystem A α z k i = z k i + logMulVecSystem A α z k o :=
  existsUnique_logMulVecSystem

end MathEconLibTest.ForMathlib.BirkhoffHopfSystems
