/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Fertility
public import MathEconLibExamples.Macroeconomics.GalorWeil.MalthusBasic

/-!
# Recovering cohort size from the household optimum

The individual time allocation in equation (10) implements the population law (13).

Optional optimization foundation for the population law.
A demographic application supplies the unit time cost directly.
It needs no assumption about which educational investments produced it.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLibExamples.Macroeconomics.GalorWeil
namespace Malthus

def childProblem (M : Malthus) : Fertility := ⟨M.γ, M.c, M.k⟩

theorem fertility_eq_quantity (M : Malthus) (x : ℝ) :
    M.fertility x = M.childProblem.quantity (M.income x) := rfl

/-- At any viable stock the demographic law is the unique household optimum
for every positive value per child. The growth factor does not enter the choice. -/
theorem fertility_optimal_iff {M : Malthus} {x b n : ℝ} (hr : M.Regular)
    (v : M.Viable x) (hb : 0 < b) :
    M.childProblem.IsChoice (M.income x) b n ↔ n = M.fertility x := by
  have h : M.childProblem.Regular := ⟨hr.hγ, hr.hγ1, hr.hc, hr.hk⟩
  rw [Fertility.isChoice_iff h (hr.hc.trans v.2) hb]
  exact and_iff_right v.2.le

/-- A population recursion based on optimizing families agrees with the scalar
model at every date, even if the positive value per child varies across dates. -/
theorem cohort_path {M : Malthus} {x L : ℝ} (hr : M.Regular)
    (hv : ∀ t, M.Viable (M.orbit x t)) {b n N : ℕ → ℝ} (hb : ∀ t, 0 < b t)
    (hopt : ∀ t, M.childProblem.IsChoice (M.income (M.orbit x t)) (b t) (n t))
    (hinit : N 0 = L) (hnext : ∀ t, N (t + 1) = n t * N t) (t : ℕ) :
    N t = M.population x L t := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    rw [hnext, (fertility_optimal_iff hr (hv t) (hb t)).mp (hopt t), ih, population]

end Malthus
end MathEconLibExamples.Macroeconomics.GalorWeil
