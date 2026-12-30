/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

import MathEconLibExamples.Spatial.Gravity.PriceSystemExponents

/-!
# Two cities whose output responds to prices

Both elasticities are one, and the supply shifters are one and eight. The trade kernel is one at
home and one half between the cities.
-/

-- This module only contains `example`s and private declarations.
set_option linter.privateModule false

open MathEconLib.BirkhoffHopf MathEconLib.Examples.Spatial.Gravity

namespace MathEconLibTest.Spatial.Gravity.PriceSystemExponents

/-- The kernels of the income equation, `K i j * c j / c i`, and of the price index equation. -/
private noncomputable def kernels : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1, 4; 1 / 16, 1], !![1, 1 / 2; 1 / 2, 1]]

private theorem kernels_pos (k i j : Fin 2) : 0 < kernels k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [kernels]

/-- The income kernel is `K i j * c j / c i` with shifters one and eight. The second kernel is the
transpose of `K`. This fixes the direction of the shifters. -/
example (i j : Fin 2) : kernels 0 i j = kernels 1 j i * ![1, 8] j / ![1, 8] i := by
  fin_cases i <;> fin_cases j <;> norm_num [kernels]

/-- The supply shifters rescale rows and columns, so both kernels have the largest cross ratio
four. -/
private theorem crossRatioBound_kernels (k : Fin 2) : CrossRatioBound (kernels k) 2 := by
  intro i i' j j'
  fin_cases k <;> fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    norm_num [kernels]

/-- The transformed price system has exactly one anchored solution. -/
example : ∃! z : Fin 2 → Fin 2 → ℝ, ∀ k, z k 0 = 0 ∧ ∀ i,
    logMulVecSystem kernels (priceSystemExponents 1 1) z k i =
      z k i + logMulVecSystem kernels (priceSystemExponents 1 1) z k 0 :=
  existsUnique_priceSystem 0 kernels_pos (by norm_num) crossRatioBound_kernels one_pos
    zero_le_one

end MathEconLibTest.Spatial.Gravity.PriceSystemExponents
