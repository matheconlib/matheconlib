/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# Education responses along a population path

Equations (8) and (12). The input sequence can be supplied by a population model.
Monotonicity here is conditional on ordered inputs at every date.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

namespace MathEconLibExamples.Macroeconomics.GalorWeil

structure Education where
  policy : ℝ → ℝ
  innov : ℝ → ℝ → ℝ

namespace Education

def next (U : Education) (e L : ℝ) : ℝ := U.policy (U.innov e L)

def path (U : Education) (scale : ℕ → ℝ) (e₀ : ℝ) : ℕ → ℝ
  | 0 => e₀
  | n + 1 => U.next (U.path scale e₀ n) (scale n)

theorem next_monotone (U : Education) (hp : Monotone U.policy)
    (L : ℝ) (hi : Monotone (fun e => U.innov e L)) :
    Monotone (fun e => U.next e L) := hp.comp hi

/-- Ordered scale sequences preserve education order at every date. -/
theorem path_le_path (U : Education) (hp : Monotone U.policy)
    (he : ∀ L, Monotone (fun e => U.innov e L))
    (hL : ∀ e, Monotone (U.innov e))
    {scale₁ scale₂ : ℕ → ℝ} (hs : ∀ n, scale₁ n ≤ scale₂ n)
    {e₁ e₂ : ℝ} (hinit : e₁ ≤ e₂) :
    ∀ n, U.path scale₁ e₁ n ≤ U.path scale₂ e₂ n := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
      exact hp ((he (scale₁ n) ih).trans (hL _ (hs n)))

end Education
end MathEconLibExamples.Macroeconomics.GalorWeil
