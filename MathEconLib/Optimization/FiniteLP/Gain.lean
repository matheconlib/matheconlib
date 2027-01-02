/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith

/-!
# Accounting for changes in LP returns

Keep technology and returns fixed. When old prices pay exactly for the reference plan,
their valuation of a change in capacities and deliveries overstates the realized gain by
the new plan's duality gap. Unused resources and overpriced activities account for this
gap. For an inexact reference plan the old gap enters with the opposite sign.

See Boyd and Vandenberghe, *Convex Optimization* (2004), §§5.5.2 and 5.6.2.
-/

@[expose] public section

namespace MathEconLib.Optimization.FiniteLP

variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
variable {A : Matrix R I ℝ} {S : Matrix J I ℝ}
variable {b b' p : R → ℝ} {d d' q : J → ℝ} {c x y : I → ℝ} {ε : ℝ}

/-- Exact accounting at the old prices. Only the new delivery equations and the old
payment identity are needed. The two corrections can have either sign without feasibility
and price support. -/
theorem gain_eq_sub_slacks_mixed (A : Matrix R I ℝ) (b' : R → ℝ)
    (he : dotProduct c x = dotProduct b p + dotProduct d q) (hbal : S.mulVec y = d') :
    dotProduct c y - dotProduct c x =
      (dotProduct (b' - b) p + dotProduct (d' - d) q) -
        (∑ r, (b' r - (A.mulVec y) r) * p r) -
        ∑ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * y i := by
  rw [he, sub_dotProduct, sub_dotProduct]
  linarith only [gap_mixed (A := A) (b := b') hbal c p q]

/-- A quoted gain is exact precisely when every new slack has zero value at the old prices. -/
theorem Supports.gain_eq_iff (hp : Supports A S c p q)
    (he : dotProduct c x = dotProduct b p + dotProduct d q) (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x = dotProduct (b' - b) p + dotProduct (d' - d) q ↔
      (∀ r, (b' r - (A.mulVec y) r) * p r = 0) ∧
        ∀ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * y i = 0 := by
  rw [he, sub_dotProduct, sub_dotProduct, ← add_sub_add_comm, sub_left_inj]
  exact eq_iff_complementary_slackness_mixed hy hp

/-- A certified upper bound on the reference gap adds at most that much to the price
prediction. The changed plan can be any feasible plan. -/
theorem Supports.gain_le_add_of_gap_le (hp : Supports A S c p q)
    (hgap : dotProduct b p + dotProduct d q - dotProduct c x ≤ ε)
    (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p + dotProduct (d' - d) q + ε := by
  rw [sub_dotProduct, sub_dotProduct]
  linarith only [weak_mixed hy hp, hgap]

omit [Fintype I] in
private theorem covers_supports_empty (hp : Covers A c p) :
    Supports A (0 : Matrix Empty I ℝ) c p 0 := by
  simpa [Supports, Covers] using hp

/-- Without delivery constraints, the corrections are unused capacity and activity slack. -/
theorem gain_eq_sub_slacks (A : Matrix R I ℝ) (b' : R → ℝ) (y : I → ℝ)
    (he : dotProduct c x = dotProduct b p) :
    dotProduct c y - dotProduct c x =
      dotProduct (b' - b) p - (∑ r, (b' r - (A.mulVec y) r) * p r) -
        ∑ i, ((A.transpose.mulVec p) i - c i) * y i := by
  simpa using gain_eq_sub_slacks_mixed (S := (0 : Matrix Empty I ℝ))
    (d := 0) (q := 0) (d' := 0) (x := x) (y := y) (b := b) (p := p) (c := c)
    A b' (by simpa using he) (by simp)

/-- With capacity rows only, exact reference payment bounds the gain from any feasible change. -/
theorem Covers.gain_le (hp : Covers A c p) (he : dotProduct c x = dotProduct b p)
    (hy : Feasible A b' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p := by
  simpa using (covers_supports_empty hp).gain_le (b := b) (d := 0) (d' := 0)
    (x := x) (y := y) (b' := b') (by simpa using he) ⟨hy, fun j ↦ nomatch j⟩

/-- Capacity prices predict the gain exactly iff all resource and activity slacks vanish
after weighting by prices and quantities. -/
theorem Covers.gain_eq_iff (hp : Covers A c p) (he : dotProduct c x = dotProduct b p)
    (hy : Feasible A b' y) :
    dotProduct c y - dotProduct c x = dotProduct (b' - b) p ↔
      (∀ r, (b' r - (A.mulVec y) r) * p r = 0) ∧
        ∀ i, ((A.transpose.mulVec p) i - c i) * y i = 0 := by
  simpa using (covers_supports_empty hp).gain_eq_iff (b := b) (d := 0) (d' := 0)
    (x := x) (y := y) (b' := b') (by simpa using he) ⟨hy, fun j ↦ nomatch j⟩

/-- A bounded reference gap gives the same additive allowance for capacity changes alone. -/
theorem Covers.gain_le_add_of_gap_le (hp : Covers A c p)
    (hgap : dotProduct b p - dotProduct c x ≤ ε) (hy : Feasible A b' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p + ε := by
  simpa using (covers_supports_empty hp).gain_le_add_of_gap_le (b := b) (d := 0) (d' := 0)
    (x := x) (y := y) (b' := b') (ε := ε) (by simpa using hgap) ⟨hy, fun j ↦ nomatch j⟩

end MathEconLib.Optimization.FiniteLP
