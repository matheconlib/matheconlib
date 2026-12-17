/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

public import MathEconLib

/-!
# Four-functions relation and update lattice lemmas: checks

This client imports only the public `MathEconLib` umbrella.

* `FourFunctionsLE` is the hypothesis of Mathlib's `four_functions_theorem`, in the same slot
  order, so the finite inequality applies to it directly.
* The one-dimensional integral inequality is applied to a non-constant quadruple.
* The update lemmas are stated with `Function.update` and with the scoped notation.
-/

open MeasureTheory
open scoped FinsetFamily

@[expose] public section

namespace MathEconLibTest.FourFunctions

/-! ## Agreement with Mathlib's finite four functions theorem -/

example {α : Type*} [DistribLattice α] [DecidableEq α] {f₁ f₂ f₃ f₄ : α → ℝ}
    (h : FourFunctionsLE f₁ f₂ f₃ f₄) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃) (h₄ : 0 ≤ f₄)
    (s t : Finset α) :
    (∑ a ∈ s, f₁ a) * ∑ a ∈ t, f₂ a ≤ (∑ a ∈ s ⊼ t, f₃ a) * ∑ a ∈ s ⊻ t, f₄ a :=
  four_functions_theorem f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ h s t

example : ∀ {α : Type*} [Lattice α] {f₁ f₂ f₃ f₄ g₁ g₄ : α → ℝ},
    FourFunctionsLE f₁ f₂ f₃ f₄ → 0 ≤ f₁ → 0 ≤ f₂ → 0 ≤ g₄ →
      (∀ x y, 0 < f₁ x * f₂ y → g₁ x ≤ g₄ (x ⊔ y)) →
      FourFunctionsLE (fun x ↦ g₁ x * f₁ x) f₂ f₃ (fun x ↦ g₄ x * f₄ x) :=
  @FourFunctionsLE.mul_left_mul_sup

/-! ## Relation to the likelihood-ratio orders -/

example (p q : ℝ → ℝ) : LatticeLikelihoodRatioLE p q ↔ LikelihoodRatioLE p q :=
  latticeLikelihoodRatioLE_iff p q

example {α : Type*} [Lattice α] (p q : α → ℝ) :
    LatticeLikelihoodRatioLE p q ↔ FourFunctionsLE q p p q :=
  latticeLikelihoodRatioLE_iff_fourFunctionsLE p q

/-! ## The integral inequality on a non-constant quadruple

With `a = 1_[0, 1]` and `b = 1_[0, 2]` the quadruple `(a, b, a, b)` satisfies the relation,
because `z ⊓ w ∈ [0, 1]` and `z ⊔ w ∈ [0, 2]` whenever `z ∈ [0, 1]` and `w ∈ [0, 2]`. The
quadruple `(b, a, a, b)` also satisfies it, and there the roles of meet and join matter. -/

/-- The indicator of `[0, c]`. -/
noncomputable def ind (c : ℝ) : ℝ → ℝ := (Set.Icc (0 : ℝ) c).indicator 1

/-- `0 ≤ ind c`. -/
theorem ind_nonneg (c : ℝ) : 0 ≤ ind c :=
  fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- `ind c` is Lebesgue integrable. -/
theorem integrable_ind (c : ℝ) : Integrable (ind c) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

/-- The quadruple `(ind 2, ind 1, ind 1, ind 2)` satisfies the four-functions relation. -/
theorem fourFunctionsLE_ind : FourFunctionsLE (ind 2) (ind 1) (ind 1) (ind 2) := by
  intro z w
  by_cases hz : z ∈ Set.Icc (0 : ℝ) 2
  · by_cases hw : w ∈ Set.Icc (0 : ℝ) 1
    · have hinf : z ⊓ w ∈ Set.Icc (0 : ℝ) 1 := ⟨le_inf hz.1 hw.1, inf_le_right.trans hw.2⟩
      have hsup : z ⊔ w ∈ Set.Icc (0 : ℝ) 2 :=
        ⟨hz.1.trans le_sup_left, sup_le hz.2 (hw.2.trans one_le_two)⟩
      simp [ind, hz, hw, hinf, hsup]
    · have h0 : ind 1 w = 0 := Set.indicator_of_notMem hw _
      rw [h0, mul_zero]
      exact mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  · have h0 : ind 2 z = 0 := Set.indicator_of_notMem hz _
    rw [h0, zero_mul]
    exact mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)

example : (∫ s, ind 2 s) * (∫ s, ind 1 s) ≤ (∫ s, ind 1 s) * (∫ s, ind 2 s) :=
  integral_mul_integral_le_of_fourFunctionsLE fourFunctionsLE_ind (ind_nonneg 2) (ind_nonneg 1)
    (ind_nonneg 1) (ind_nonneg 2) (integrable_ind 2) (integrable_ind 1) (integrable_ind 1)
    (integrable_ind 2)

/-! ## Update lemmas -/

example (u v : Fin 3 → ℝ) (j : Fin 3) (s t : ℝ) :
    Function.update u j s ⊔ Function.update v j t = Function.update (u ⊔ v) j (s ⊔ t) :=
  Function.update_sup_update u v j s t

example (u v : Fin 3 → ℝ) (j : Fin 3) (s t : ℝ) :
    Function.update u j s ⊓ Function.update v j t = Function.update (u ⊓ v) j (s ⊓ t) :=
  Function.update_inf_update u v j s t

section
open scoped Function

example (u : Fin 3 → ℝ) (i j : Fin 3) (y : ℝ) : Monotone fun s : ℝ ↦ u[i ↦ s][j ↦ y] :=
  Function.update_update_mono u i j y

/-- The scoped notation does not interfere with list indexing. -/
example (l : List ℕ) (h : 0 < l.length) : l[0] = l[0]'h := rfl

/-- The scoped notation does not interfere with application to a list literal. -/
example : List.length (id [1, 2]) = 2 := rfl

end

end MathEconLibTest.FourFunctions

end
