/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefSavings
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Double counting in industrial upgrades

X and Y are the technologies after each separate project, Z after both.
The same physical cut A − X must take Y to Z. Each term of the overlap
measures a different change in the valuation of that cut.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I]
  {A X Y Z : Matrix I I ℝ} {B : Matrix R I ℝ} {d : I → ℝ}

/-- The excess of standalone over joint savings splits into lost
upstream multipliers and lost downstream volume. -/
theorem savings_overlap (ha : IsUnit (1 - A)) (hx : IsUnit (1 - X))
    (hy : IsUnit (1 - Y)) (hz : IsUnit (1 - Z)) (he : A - X = Y - Z)
    (B : Matrix R I ℝ) (d : I → ℝ) :
    ((B * (1 - A)⁻¹) *ᵥ d - (B * (1 - X)⁻¹) *ᵥ d) -
      ((B * (1 - Y)⁻¹) *ᵥ d - (B * (1 - Z)⁻¹) *ᵥ d) =
    B *ᵥ (((1 - A)⁻¹ - (1 - Y)⁻¹) *ᵥ ((A - X) *ᵥ ((1 - X)⁻¹ *ᵥ d))) +
    B *ᵥ ((1 - Y)⁻¹ *ᵥ ((A - X) *ᵥ (((1 - X)⁻¹ - (1 - Z)⁻¹) *ᵥ d))) := by
  rw [resource_savings ha hx, resource_savings hy hz, ← he]
  simp only [sub_mulVec, mulVec_sub, ← mulVec_mulVec]
  abel

/-- With feasible additive reductions, the same cut saves weakly less
after the other project in every primary resource. -/
theorem savings_substitutes (hp : Productive A) (hz : ∀ i j, 0 ≤ Z i j)
    (hx : ∀ i j, Z i j ≤ X i j) (hy : ∀ i j, Z i j ≤ Y i j)
    (he : A - X = Y - Z) (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) :
    (B * (1 - Y)⁻¹) *ᵥ d - (B * (1 - Z)⁻¹) *ᵥ d ≤
      (B * (1 - A)⁻¹) *ᵥ d - (B * (1 - X)⁻¹) *ᵥ d := by
  have hc (i j) : 0 ≤ (A - X) i j := by rw [he]; exact sub_nonneg.mpr (hy i j)
  have hxa (i j) : X i j ≤ A i j := sub_nonneg.mp (hc i j)
  have hya (i j) : Y i j ≤ A i j := by
    have h := congrArg (fun M ↦ M i j) he
    simp only [Matrix.sub_apply] at h
    linarith [hx i j]
  have hn (i j) := (hz i j).trans (hx i j)
  have hm (i j) := (hz i j).trans (hy i j)
  have px := productive_of_reduction hp hxa
  have uy := (inverse_iff hm).mp (productive_of_reduction hp hya)
  have ux := (inverse_iff hn).mp px
  have uz := (inverse_iff hz).mp (productive_of_reduction px hx)
  have ua := (inverse_iff (A := A) (fun i j ↦ (hn i j).trans (hxa i j))).mp hp
  rw [← sub_nonneg, savings_overlap ua.1 ux.1 uy.1 uz.1 he]
  have h₁ (i j) : 0 ≤ ((1 - A)⁻¹ - (1 - Y)⁻¹) i j :=
    sub_nonneg.mpr (inverse_mono hm hya hp i j)
  have h₂ (i j) : 0 ≤ ((1 - X)⁻¹ - (1 - Z)⁻¹) i j :=
    sub_nonneg.mpr (inverse_mono hz hx px i j)
  exact add_nonneg
    (requirements_nonneg hb (requirements_nonneg h₁
      (requirements_nonneg hc (requirements_nonneg ux.2 hd))))
    (requirements_nonneg hb (requirements_nonneg uy.2
      (requirements_nonneg hc (requirements_nonneg h₂ hd))))

namespace SerialUpgrades

/-- A three-sector chain with two independently removable links. -/
def chain (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 2 then b else 0

/-- Only sector zero consumes the resource, and only sector two has final demand. -/
noncomputable def bill (a b : ℝ) :=
  ((1 - chain a b)⁻¹ *ᵥ (fun i ↦ if i = 2 then 1 else 0)) 0

private theorem chain_bill (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : bill a b = a * b := by
  have hn : ∀ i j, 0 ≤ chain a b i j := by
    intro i j
    simp only [chain, of_apply]
    split_ifs <;> first | exact ha | exact hb | exact le_rfl
  have hp : Productive (chain a b) := by
    refine ⟨fun i ↦ if i = 0 then a * (b + 1) + 1 else if i = 1 then b + 1 else 1, ?_, ?_⟩
    · intro i
      have h := mul_nonneg ha (add_nonneg hb zero_le_one)
      fin_cases i <;> norm_num <;> linarith
    · intro i
      fin_cases i <;> norm_num [chain, mulVec, dotProduct, Fin.sum_univ_succ]
  let x : Fin 3 → ℝ := fun i ↦ if i = 0 then a * b else if i = 1 then b else 1
  have h := (output_iff hn hp x (fun i ↦ if i = 2 then 1 else 0)).mp (by
    funext i
    fin_cases i <;> norm_num [x, chain, mulVec, dotProduct, Fin.sum_univ_succ])
  exact congrFun h.symm 0

/-- Each project in isolation saves the whole bill. Adding the two
estimates therefore double counts every unit of actual savings. -/
theorem full_overlap :
    bill 1 1 - bill 0 1 = 1 ∧ bill 1 1 - bill 1 0 = 1 ∧ bill 1 1 - bill 0 0 = 1 := by
  norm_num [chain_bill]
end SerialUpgrades

end MathEconLibExamples.Leontief
