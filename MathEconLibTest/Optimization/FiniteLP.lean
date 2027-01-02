/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

import MathEconLib

/-! Public-import compatibility pins for finite LP duality and attainment (#1360). -/

namespace MathEconLibTest.Optimization.FiniteLP

open MathEconLib.Optimization.FiniteLP

-- The LP price certificate uses the inequality-only Farkas lemma.
-- The coefficients are nonnegative on the entire type, including outside the active set.
example {V ι : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι) (a : ι → Module.Dual ℝ V)
    (f : Module.Dual ℝ V) (h : ∀ v, (∀ i ∈ s, 0 ≤ a i v) → 0 ≤ f v) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ f = ∑ i ∈ s, c i • a i :=
  Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg s a f h

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable (A : Matrix R I ℝ) (S : Matrix J I ℝ)
variable (b p : R → ℝ) (d q : J → ℝ) (c x : I → ℝ)

/-- Capacity feasibility uses the native matrix/vector operation. -/
example : Feasible A b x ↔ (∀ i, 0 ≤ x i) ∧ ∀ r, (A.mulVec x) r ≤ b r := Iff.rfl

/-- Capacity prices are nonnegative and cover the objective vector. -/
example : Covers A c p ↔ (∀ r, 0 ≤ p r) ∧ ∀ i, c i ≤ (A.transpose.mulVec p) i := Iff.rfl

/-- Mixed feasibility adds exact material balances. -/
example : Balanced A b S d x ↔ Feasible A b x ∧ ∀ j, (S.mulVec x) j = d j := Iff.rfl

/-- No sign assumption on the equality price vector. -/
example : Supports A S c p q ↔ (∀ r, 0 ≤ p r) ∧
    ∀ i, c i ≤ (A.transpose.mulVec p) i + (S.transpose.mulVec q) i := Iff.rfl

example : dotProduct (A.transpose.mulVec p) x = dotProduct (A.mulVec x) p :=
  accounting A p x

example (hx : Feasible A b x) (hp : Covers A c p) :
    dotProduct c x ≤ dotProduct b p := weak hx hp

example {M : ℝ} (hx : Feasible A b x) (h : ∀ y, Feasible A b y → dotProduct c y ≤ M) :
    ∃ p, Covers A c p ∧ dotProduct b p ≤ M := prices hx h

example (hx : Feasible A b x) (h : ∃ M, ∀ y, Feasible A b y → dotProduct c y ≤ M) :
    ∃ y p, Feasible A b y ∧ Covers A c p ∧ dotProduct c y = dotProduct b p := strong hx h

example {y : I → ℝ} (hp : Supports A S c p q)
    (hx : Balanced A b S d x) (ho : ∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x)
    (hy : Balanced A b S d y) (he : dotProduct c y = dotProduct b p + dotProduct d q) :
    dotProduct c x = dotProduct b p + dotProduct d q :=
  hp.eq_of_optimal_of_eq hx ho hy he

example (hx : Balanced A b S d x) :
    (∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x) ↔
      ∃ p q, Supports A S c p q ∧ dotProduct c x = dotProduct b p + dotProduct d q :=
  optimal_iff_exists_support hx

example (hp : Supports A S c p q) (hx : Balanced A b S d x)
    (ho : ∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x)
    (hmin : ∀ p' q', Supports A S c p' q' →
      dotProduct b p + dotProduct d q ≤ dotProduct b p' + dotProduct d q') :
    dotProduct c x = dotProduct b p + dotProduct d q :=
  hp.eq_of_optimal hx ho hmin

example (hx : Balanced A b S d x) (hp : Supports A S c p q) :
    dotProduct c x ≤ dotProduct b p + dotProduct d q := weak_mixed hx hp

example (hx : Balanced A b S d x) (h : ∃ M, ∀ y, Balanced A b S d y → dotProduct c y ≤ M) :
    ∃ y p q, Balanced A b S d y ∧ Supports A S c p q ∧
      dotProduct c y = dotProduct b p + dotProduct d q := strong_mixed hx h

example {b' : R → ℝ} {d' : J → ℝ} {y : I → ℝ}
    (hp : Supports A S c p q) (he : dotProduct c x = dotProduct b p + dotProduct d q)
    (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p + dotProduct (d' - d) q :=
  hp.gain_le he hy

-- Doubling capacity and required delivery adds one unit of capacity value but
-- costs two in delivery obligations. The bound is attained at a loss of one.
example :
    let v : Unit → ℝ := fun _ ↦ 1
    let c : Unit → ℝ := fun _ ↦ -1
    let y : Unit → ℝ := fun _ ↦ 2
    dotProduct c y - dotProduct c v ≤ (-1 : ℝ) := by
  intro v c y
  let a : Matrix Unit Unit ℝ := fun _ _ ↦ 1
  let q : Unit → ℝ := fun _ ↦ -2
  have hp : Supports a a c v q := by
    refine ⟨fun _ ↦ zero_le_one, fun i ↦ ?_⟩
    change (-1 : ℝ) ≤ (∑ _ : Unit, (1 : ℝ) * 1) + ∑ _ : Unit, (1 : ℝ) * (-2)
    norm_num
  have he : dotProduct c v = dotProduct v v + dotProduct v q := by
    norm_num [dotProduct, c, v, q]
  have hy : Balanced a y a y y := by
    have h (i : Unit) : a.mulVec y i = y i := by
      norm_num [Matrix.mulVec, dotProduct, a, y]
    exact ⟨⟨fun _ ↦ by norm_num [y], fun i ↦ (h i).le⟩, h⟩
  have hbill : dotProduct (y - v) v + dotProduct (y - v) q = -1 := by
    norm_num [dotProduct, y, v, q]
  exact (hp.gain_le he hy).trans_eq hbill

example (hbal : S.mulVec x = d) :
    dotProduct b p + dotProduct d q - dotProduct c x =
      (∑ r, (b r - (A.mulVec x) r) * p r) +
        ∑ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * x i :=
  gap_mixed hbal c p q

example (hx : Balanced A b S d x) (hp : Supports A S c p q) :
    dotProduct c x = dotProduct b p + dotProduct d q ↔
    (∀ r, (b r - (A.mulVec x) r) * p r = 0) ∧
      ∀ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * x i = 0 :=
  eq_iff_complementary_slackness_mixed hx hp

example (hx : Feasible A b x) (hp : Covers A c p) :
    dotProduct c x = dotProduct b p ↔
    (∀ r, (b r - (A.mulVec x) r) * p r = 0) ∧
      ∀ i, ((A.transpose.mulVec p) i - c i) * x i = 0 :=
  eq_iff_complementary_slackness hx hp

end MathEconLibTest.Optimization.FiniteLP
