/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resources per worker

The reduced resource law in equation (16) uses positive income and positive child time.
The expression below is total in Lean. Economic statements require viability.

Scalar resource update after substituting the household time rule.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

/-- K = h^α, p = 1−α, d = (1+g')*(τq+τe*e'). -/
def resource (K p c γ d x : ℝ) := d / min γ (1 - c / (K * x ^ p)) * x

end MathEconLibExamples.Macroeconomics.GalorWeil
end
