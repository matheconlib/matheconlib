/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib

/-! Pins of the convex comparison under doubly stochastic mixing, through the umbrella import. -/

public section

namespace MathEconLibTest.ForMathlib.Analysis.Convex.DoublyStochasticMatrix

open Matrix

variable {𝕜 n : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype n]

theorem mulVec_apply_mem_of_mem_doublyStochastic_pin [DecidableEq n] {s : Set 𝕜} {A : Matrix n n 𝕜}
    {x : n → 𝕜} (hs : Convex 𝕜 s) (hA : A ∈ doublyStochastic 𝕜 n) (hx : ∀ i, x i ∈ s) (i : n) :
    (A *ᵥ x) i ∈ s :=
  mulVec_apply_mem_of_mem_doublyStochastic hs hA hx i

theorem sum_map_mulVec_le_pin [DecidableEq n] {s : Set 𝕜} {A : Matrix n n 𝕜} {x : n → 𝕜} {f : 𝕜 → 𝕜}
    (hf : ConvexOn 𝕜 s f) (hA : A ∈ doublyStochastic 𝕜 n) (hx : ∀ i, x i ∈ s) :
    ∑ i, f ((A *ᵥ x) i) ≤ ∑ i, f (x i) :=
  hf.sum_map_mulVec_le hA hx

theorem uniform_mem_doublyStochastic_pin [DecidableEq n] [Nonempty n] :
    Matrix.of (fun _ _ ↦ (Fintype.card n : 𝕜)⁻¹) ∈ doublyStochastic 𝕜 n :=
  uniform_mem_doublyStochastic

theorem card_mul_map_sum_div_card_le_pin [Nonempty n] {s : Set 𝕜} {x : n → 𝕜} {f : 𝕜 → 𝕜}
    (hf : ConvexOn 𝕜 s f) (hx : ∀ i, x i ∈ s) :
    Fintype.card n * f ((∑ i, x i) / Fintype.card n) ≤ ∑ i, f (x i) :=
  hf.card_mul_map_sum_div_card_le hx

end MathEconLibTest.ForMathlib.Analysis.Convex.DoublyStochasticMatrix
