/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

import MathEconLib

/-!
# Public checks for weighted Chebyshev inequalities
-/

namespace MathEconLibTest.Probability

open MathEconLib.Probability

variable {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {f g : Ω → ℝ}

example (h : AntivaryOn f g (p.support : Set Ω)) :
    p.expect (f * g) ≤ p.expect f * p.expect g :=
  p.expect_mul_le_mul_expect_of_antivaryOn h

example (h : AntivaryOn f g (p.support : Set Ω)) {i j : Ω}
    (hi : i ∈ p.support) (hj : j ∈ p.support) (hf : f j < f i) (hg : g i < g j) :
    p.expect (f * g) < p.expect f * p.expect g :=
  p.expect_mul_lt_mul_expect_of_antivaryOn h hi hj hf hg

end MathEconLibTest.Probability
