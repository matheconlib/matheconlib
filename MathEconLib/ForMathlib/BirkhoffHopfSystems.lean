/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.ForMathlib.BirkhoffHopf
public import MathEconLib.ForMathlib.SpreadContraction
import Mathlib.Tactic.Linarith

/-!
# Systems of equations with positive matrices

The unknowns `x k` are positive functions on one finite set of locations `S`. There is one set of
equations for each unknown,

`x k i = c k * ∑ j, A k i j * ∏ l, x l j ^ α k l`,

with positive matrices `A k`, real exponents `α k l`, and constants `c k > 0` to be found. In logs,
with `z k = log (x k)`, the right side without its constant is `logMulVecSystem A α z k`.

Averaging with the matrix `A k` shrinks the spread of a change by `(q k - 1) / (q k + 1)`, where
`q k ^ 2` bounds the cross ratios of `A k`. The exponents can enlarge it. If positive weights `w`
and a number `θ < 1` satisfy

`(q k - 1) / (q k + 1) * ∑ l, |α k l| * w l ≤ θ * w k`

for every `k`, the system with free constants has exactly one solution up to a scale factor for each
unknown.

## Main definitions

* `MathEconLib.BirkhoffHopf.logMulVecSystem`: One update of the system, in logs.

## Main statements

* `MathEconLib.BirkhoffHopf.spread_logMulVecSystem_sub_le`: The spread of the change after one
  update. It is the estimate that the theorems in `MathEconLib.SpreadContraction` assume, so it also
  gives the geometric rate and the stopping rule for this system.
* `MathEconLib.BirkhoffHopf.existsUnique_logMulVecSystem`: Exactly one solution that is zero at a
  given location.

## Implementation notes

All unknowns live on the same locations. When rows and columns differ, use
`MathEconLib.SpreadContraction.existsUnique_eq_add_const_system` directly. Matrix scaling in
`MathEconLibExamples/Spatial/Gravity/MatrixScaling.lean` is an example.

Every equation has its own free multiplier `c k`, and `log (c k) = -logMulVecSystem A α z k o` at
the solution. Whether the multipliers are one is a separate question, and the original equations
without them need not have a solution. For one location, the equation `x = 2 * x` has none. In
applications the answer follows from an accounting identity, such as equal totals of rows and
columns.

## References

* Treb Allen, Costas Arkolakis, and Xiangliang Li (2024), *On the Equilibrium Properties of Spatial
  Models*, *American Economic Review: Insights* **6**(4), 472–489, Theorem 1.
  [DOI: 10.1257/aeri.20230495](https://doi.org/10.1257/aeri.20230495). The theorem bounds the
  exponents alone. It gives uniqueness in levels when the spectral radius is below one, and at most
  one solution up to scale at one. Here the matrices also enter the condition, and the conclusion is
  about relative values.

## Tags

Birkhoff-Hopf theorem, positive matrix, nonlinear system, Hilbert metric, spatial equilibrium
-/

@[expose] public noncomputable section

open MathEconLib.SpreadContraction Set

namespace MathEconLib.BirkhoffHopf

variable {H S : Type*} [Fintype H]

/-- The spread of a linear combination is at most the combination of the spreads, with absolute
coefficients. -/
private theorem spread_sum_mul_le [Finite S] [Nonempty S] (a : H → ℝ) (v : H → S → ℝ) :
    spread (fun s ↦ ∑ l, a l * v l s) ≤ ∑ l, |a l| * spread (v l) := by
  apply spread_le
  intro s t
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [← mul_sub]
  calc _ ≤ |a l * (v l s - v l t)| := le_abs_self _
    _ = |a l| * |v l s - v l t| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (abs_sub_le_spread (Set.finite_range (v l)).isBounded s t) (abs_nonneg _)

variable [Fintype S]

/-- One update of the system, in logs. Unknown `k` is updated with the matrix `A k` and the
exponents `α k`. For positive matrices the sum inside the logarithm is positive. -/
def logMulVecSystem (A : H → Matrix S S ℝ) (α : H → H → ℝ) (z : H → S → ℝ) (k : H) (i : S) : ℝ :=
  Real.log ((A k).mulVec (Real.exp ∘ fun j ↦ ∑ l, α k l * z l j) i)

/-- One update multiplies the spreads of a change by the absolute exponents and by the contraction
coefficient of the matrix. -/
theorem spread_logMulVecSystem_sub_le [Nonempty S] {A : H → Matrix S S ℝ}
    (hA : ∀ k i j, 0 < A k i j) {q : H → ℝ} (hq : ∀ k, 1 ≤ q k)
    (hr : ∀ k, CrossRatioBound (A k) (q k)) (α : H → H → ℝ) (x y : H → S → ℝ) (k : H) :
    spread (logMulVecSystem A α x k - logMulVecSystem A α y k) ≤
      ∑ l, (q k - 1) / (q k + 1) * |α k l| * spread (x l - y l) := by
  have hη : 0 ≤ (q k - 1) / (q k + 1) := div_nonneg (by linarith [hq k]) (by linarith [hq k])
  refine (spread_logMulVec_sub_le_linear (hA k) (hq k) (hr k) _ _).trans ?_
  have e : (fun j ↦ ∑ l, α k l * x l j) - (fun j ↦ ∑ l, α k l * y l j) =
      fun j ↦ ∑ l, α k l * (x l - y l) j := by
    funext j
    simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [e]
  simpa only [Finset.mul_sum, mul_assoc] using
    mul_le_mul_of_nonneg_left (spread_sum_mul_le (α k) fun l ↦ x l - y l) hη

/-- If averaging outweighs the exponents, the system with a free constant in each equation has
exactly one solution whose logs are zero at the location `o`. The constant of unknown `k`, in logs
and on the left side, is `logMulVecSystem A α z k o`. -/
theorem existsUnique_logMulVecSystem (o : S) {A : H → Matrix S S ℝ} (hA : ∀ k i j, 0 < A k i j)
    {q : H → ℝ} (hq : ∀ k, 1 ≤ q k) (hr : ∀ k, CrossRatioBound (A k) (q k)) {α : H → H → ℝ}
    {w : H → ℝ} (hw : ∀ k, 0 < w k) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hcond : ∀ k, (q k - 1) / (q k + 1) * ∑ l, |α k l| * w l ≤ θ * w k) :
    ∃! z : H → S → ℝ, ∀ k, z k o = 0 ∧
      ∀ i, logMulVecSystem A α z k i = z k i + logMulVecSystem A α z k o := by
  have : Nonempty S := ⟨o⟩
  have hη (k : H) : 0 ≤ (q k - 1) / (q k + 1) :=
    div_nonneg (by linarith [hq k]) (by linarith [hq k])
  simpa using existsUnique_eq_add_const_system (S := fun _ : H ↦ S) (D := fun _ ↦ univ)
    (F := logMulVecSystem A α) (B := fun k l ↦ (q k - 1) / (q k + 1) * |α k l|) (w := w) (θ := θ)
    (fun _ ↦ shiftComplete_univ) (fun _ ↦ univ_nonempty) (fun _ ↦ o) (fun _ _ _ ↦ mem_univ _)
    (fun k l ↦ mul_nonneg (hη k) (abs_nonneg _)) hw
    (fun k ↦ by simpa only [Finset.mul_sum, mul_assoc] using hcond k) hθ hθ1
    (fun x y _ _ k ↦ spread_logMulVecSystem_sub_le hA hq hr α x y k)

end MathEconLib.BirkhoffHopf
