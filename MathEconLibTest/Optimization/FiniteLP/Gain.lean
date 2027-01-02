/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-! Public signatures and a sharp error allowance for finite LP price predictions. -/

namespace MathEconLibTest.Optimization.FiniteLPGain

open MathEconLib.Optimization.FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable (A : Matrix R I ℝ) (S : Matrix J I ℝ)
variable (b b' p : R → ℝ) (d d' q : J → ℝ) (c x y : I → ℝ) (ε : ℝ)

example
    (he : dotProduct c x = dotProduct b p + dotProduct d q) (hbal : S.mulVec y = d') :
    dotProduct c y - dotProduct c x =
      (dotProduct (b' - b) p + dotProduct (d' - d) q) -
        (∑ r, (b' r - (A.mulVec y) r) * p r) -
        ∑ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * y i :=
  gain_eq_sub_slacks_mixed A b' he hbal

example (hp : Supports A S c p q)
    (he : dotProduct c x = dotProduct b p + dotProduct d q) (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x = dotProduct (b' - b) p + dotProduct (d' - d) q ↔
      (∀ r, (b' r - (A.mulVec y) r) * p r = 0) ∧
        ∀ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * y i = 0 :=
  hp.gain_eq_iff he hy

example (hp : Supports A S c p q)
    (hgap : dotProduct b p + dotProduct d q - dotProduct c x ≤ ε)
    (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p + dotProduct (d' - d) q + ε :=
  hp.gain_le_add_of_gap_le hgap hy

example
    (he : dotProduct c x = dotProduct b p) :
    dotProduct c y - dotProduct c x =
      dotProduct (b' - b) p - (∑ r, (b' r - (A.mulVec y) r) * p r) -
        ∑ i, ((A.transpose.mulVec p) i - c i) * y i :=
  gain_eq_sub_slacks A b' y he

example (hp : Covers A c p) (he : dotProduct c x = dotProduct b p)
    (hy : Feasible A b' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p :=
  hp.gain_le he hy

example (hp : Covers A c p) (he : dotProduct c x = dotProduct b p)
    (hy : Feasible A b' y) :
    dotProduct c y - dotProduct c x = dotProduct (b' - b) p ↔
      (∀ r, (b' r - (A.mulVec y) r) * p r = 0) ∧
        ∀ i, ((A.transpose.mulVec p) i - c i) * y i = 0 :=
  hp.gain_eq_iff he hy

example (hp : Covers A c p)
    (hgap : dotProduct b p - dotProduct c x ≤ ε) (hy : Feasible A b' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p + ε :=
  hp.gain_le_add_of_gap_le hgap hy

-- Leaving one unit of the old capacity unused makes the extra unit of allowance necessary.
-- At the new capacity the return rises by two, although the price prediction is only one.
example :
    let v : Unit → ℝ := fun _ ↦ 1
    let w : Unit → ℝ := fun _ ↦ 2
    dotProduct v w - dotProduct v 0 ≤ dotProduct (w - v) v + 1 ∧
      dotProduct (w - v) v < dotProduct v w - dotProduct v 0 := by
  intro v w
  let A : Matrix Unit Unit ℝ := fun _ _ ↦ 1
  have hp : Covers A v v := by
    refine ⟨fun _ ↦ zero_le_one, fun i ↦ ?_⟩
    change (1 : ℝ) ≤ ∑ _ : Unit, (1 : ℝ) * 1
    norm_num
  have hy : Feasible A w w := by
    refine ⟨fun _ ↦ by norm_num [w], fun i ↦ ?_⟩
    norm_num [Matrix.mulVec, dotProduct, A, w]
  exact ⟨hp.gain_le_add_of_gap_le (b := v) (x := 0) (ε := 1)
    (by norm_num [dotProduct, v]) hy, by norm_num [dotProduct, v, w]⟩

end MathEconLibTest.Optimization.FiniteLPGain
