/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ResourceCore

/-!
# Local stability of the resource map

Local behavior on a stationary education/innovation branch.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil
variable {K p c γ d x : ℝ}

theorem local_attraction (hK : 0 < K) (hx : 0 < x) (hp : 0 < p)
    (hd : 0 < d) (hγ : γ < 1) (hl : d < γ) (he : 1 - c / (K * x ^ p) = d)
    (hcrit : p / (2 + p) < d) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r < 1 ∧
      ∀ y, |y - x| < δ → ∀ t : ℕ, |(resource K p c γ d)^[t] y - x| ≤ r ^ t * |y - x| := by
  obtain ⟨hf, hder⟩ := resource_derivative hK hx hd hl he
  exact slope_attractor hf hder ((stability_threshold hp hd (hl.trans hγ)).1.mpr hcrit)

theorem local_repulsion (hK : 0 < K) (hx : 0 < x) (hp : 0 < p)
    (hd : 0 < d) (hγ : γ < 1) (hl : d < γ) (he : 1 - c / (K * x ^ p) = d)
    (hcrit : d < p / (2 + p)) :
    ∃ δ r : ℝ, 0 < δ ∧ 1 < r ∧ ∀ y, 0 < |y - x| → |y - x| < δ →
      r*|y - x| < |resource K p c γ d y - x| ∧ (resource K p c γ d y - x) * (y - x) < 0 := by
  obtain ⟨hf, hder⟩ := resource_derivative hK hx hd hl he
  exact slope_repeller hf hder ((stability_threshold hp hd (hl.trans hγ)).2.1.mpr hcrit)

end MathEconLibExamples.Macroeconomics.GalorWeil
end
