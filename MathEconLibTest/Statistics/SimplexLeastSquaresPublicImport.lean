/-
Copyright (c) 2027 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib

/-!
# Quadratic programs and least squares on the simplex: statements through the library import

Pin the definitions and main statements with `import MathEconLib` alone. The profiling statements
also pin the projection assumptions: residualizing needs a projection onto the orthogonal complement
of the control range, while solving for the control coefficients needs one onto the range itself.
`SimplexLeastSquaresTest.not_exists_of_dense` shows that the first assumption does not suffice for
the second purpose.
-/

set_option linter.privateModule false

open MathEconLib.Probability MathEconLib.Optimization MathEconLib.Statistics
open scoped RealInnerProductSpace

namespace SimplexLeastSquaresPublicImportTest

section Quadratic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticMap ℝ V ℝ} {c : V →ₗ[ℝ] ℝ}
  {K : Set V} {x y : V}

example (d : V) : Q.slope c x d = Q (x + d) - Q x - Q d + c d := rfl

example (hK : Convex ℝ K) (hx : x ∈ K) (hQ : ∀ y ∈ K, 0 ≤ Q (y - x)) :
    IsMinOn (fun z ↦ Q z + c z) K x ↔ ∀ y ∈ K, 0 ≤ Q.slope c x (y - x) :=
  QuadraticMap.isMinOn_add_iff hK hx hQ

/-- All minimizers, given one, with nonnegativity along feasible differences only. -/
example (hK : Convex ℝ K) (hx : x ∈ K) (hQ : ∀ z ∈ K, 0 ≤ Q (z - x))
    (h : IsMinOn (fun z ↦ Q z + c z) K x) (hy : y ∈ K) :
    IsMinOn (fun z ↦ Q z + c z) K y ↔ Q.slope c x (y - x) = 0 ∧ Q (y - x) = 0 :=
  QuadraticMap.isMinOn_iff_slope_eq_zero hK hx hQ h hy

/-- The equal-linear-cost version needs nonnegativity everywhere. -/
example (hQ : ∀ v, 0 ≤ Q v) (hK : Convex ℝ K) (hx : x ∈ K)
    (h : IsMinOn (fun z ↦ Q z + c z) K x) (hy : y ∈ K) :
    IsMinOn (fun z ↦ Q z + c z) K y ↔ Q (y - x) = 0 ∧ c y = c x :=
  QuadraticMap.isMinOn_iff_of_isMinOn hQ hK hx h hy

end Quadratic

section Simplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : QuadraticMap ℝ (ι → ℝ) ℝ}
  {c : (ι → ℝ) →ₗ[ℝ] ℝ} {w v : FinDist ι}

example (i : ι) : SimplexQuadratic.partialDeriv Q c w i = Q.slope c w.pmf (Pi.single i 1) := rfl

example (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    (∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) ↔
      ∃ t, ∀ i, t ≤ SimplexQuadratic.partialDeriv Q c w i ∧
        (0 < w.pmf i → SimplexQuadratic.partialDeriv Q c w i = t) :=
  SimplexQuadratic.forall_le_iff_exists hQ

example (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf))
    (h : ∀ u : FinDist ι, Q w.pmf + c w.pmf ≤ Q u.pmf + c u.pmf) :
    (∀ u : FinDist ι, Q v.pmf + c v.pmf ≤ Q u.pmf + c u.pmf) ↔
      v.expect (SimplexQuadratic.partialDeriv Q c w) =
        w.expect (SimplexQuadratic.partialDeriv Q c w) ∧ Q (v.pmf - w.pmf) = 0 :=
  SimplexQuadratic.forall_le_iff_slope_of_forall_le hQ h

example (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    (∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) ↔
      ∃ lam mu, (SimplexQuadratic.program Q c).IsKKTPoint lam mu w.pmf :=
  SimplexQuadratic.forall_le_iff_exists_isKKTPoint hQ

example : SimplexQuadratic.gap Q c w = w.expect (SimplexQuadratic.partialDeriv Q c w) -
    ⨅ i, SimplexQuadratic.partialDeriv Q c w i := rfl

example (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf + SimplexQuadratic.gap Q c w :=
  SimplexQuadratic.add_le_add_gap hQ v

/-- The distance bound needs no condition on the quadratic form. -/
example (h : ∀ u : FinDist ι, Q v.pmf + c v.pmf ≤ Q u.pmf + c u.pmf) :
    Q (v.pmf - w.pmf) ≤ SimplexQuadratic.gap Q c w :=
  SimplexQuadratic.map_sub_le_gap h

example (hQ : ∀ v : FinDist ι, 0 ≤ Q (v.pmf - w.pmf)) :
    (∀ v : FinDist ι, Q w.pmf + c w.pmf ≤ Q v.pmf + c v.pmf) ↔ SimplexQuadratic.gap Q c w = 0 :=
  SimplexQuadratic.forall_le_iff_gap_eq_zero hQ

end Simplex

section LeastSquares

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {x : ι → E} {y : E} {c r : ι → ℝ} {w v : FinDist ι}

example : SimplexLeastSquares.loss x y c r w =
    ‖y - w.expect x‖ ^ 2 + w.expect c + ∑ i, r i * w.pmf i ^ 2 := rfl

example (i : ι) : SimplexLeastSquares.partialDeriv x y c r w i =
    c i - 2 * ⟪y - w.expect x, x i⟫ + 2 * (r i * w.pmf i) := rfl

example : SimplexLeastSquares.gap x y c r w =
    w.expect (SimplexLeastSquares.partialDeriv x y c r w) -
      ⨅ i, SimplexLeastSquares.partialDeriv x y c r w i := rfl

/-- The criterion and its gap are those of a quadratic program over the weights. -/
example : SimplexLeastSquares.loss x y c r w = SimplexLeastSquares.quadraticPart x r w.pmf +
    SimplexLeastSquares.linearPart x y c w.pmf + ‖y‖ ^ 2 :=
  SimplexLeastSquares.loss_eq w

example [DecidableEq ι] : SimplexLeastSquares.gap x y c r w = SimplexQuadratic.gap
    (SimplexLeastSquares.quadraticPart x r) (SimplexLeastSquares.linearPart x y c) w :=
  SimplexLeastSquares.gap_eq w

example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : ι → F) :
    SimplexLeastSquares.loss (fun i ↦ WithLp.toLp 2 (x i, z i)) (WithLp.toLp 2 (y, 0)) c r w =
      SimplexLeastSquares.loss x y c r w + ‖w.expect z‖ ^ 2 :=
  SimplexLeastSquares.loss_toLp_prod z w

example [Nonempty ι] :
    ∃ w, ∀ v, SimplexLeastSquares.loss x y c r w ≤ SimplexLeastSquares.loss x y c r v :=
  SimplexLeastSquares.exists_forall_loss_le x y c r

example (hr : ∀ i, 0 ≤ r i) :
    (∀ v, SimplexLeastSquares.loss x y c r w ≤ SimplexLeastSquares.loss x y c r v) ↔
      ∃ t, ∀ i, t ≤ SimplexLeastSquares.partialDeriv x y c r w i ∧
        (0 < w.pmf i → SimplexLeastSquares.partialDeriv x y c r w i = t) :=
  SimplexLeastSquares.forall_loss_le_iff_exists hr

example (h : ∀ u, SimplexLeastSquares.loss x y c r v ≤ SimplexLeastSquares.loss x y c r u) :
    ‖v.expect x - w.expect x‖ ^ 2 + ∑ i, r i * (v.pmf i - w.pmf i) ^ 2 ≤
      SimplexLeastSquares.gap x y c r w :=
  SimplexLeastSquares.sq_dist_le_gap h

example (hr : ∀ i, 0 ≤ r i) :
    (∀ v, SimplexLeastSquares.loss x y c r w ≤ SimplexLeastSquares.loss x y c r v) ↔
      SimplexLeastSquares.gap x y c r w = 0 :=
  SimplexLeastSquares.forall_loss_le_iff_gap_eq_zero hr

example (hr : ∀ i, 0 ≤ r i)
    (h : ∀ u, SimplexLeastSquares.loss x y c r w ≤ SimplexLeastSquares.loss x y c r u) :
    (∀ u, SimplexLeastSquares.loss x y c r v ≤ SimplexLeastSquares.loss x y c r u) ↔
      v.expect x = w.expect x ∧ (∀ i, 0 < r i → v.pmf i = w.pmf i) ∧ v.expect c = w.expect c :=
  SimplexLeastSquares.forall_loss_le_iff_of_forall_loss_le hr h

example {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (hr : ∀ i, 0 ≤ r i)
    (h : ∀ u, SimplexLeastSquares.loss x y c r v ≤ SimplexLeastSquares.loss x y c r u) (b : F)
    (L : E →L[ℝ] F) :
    ‖v.expect (fun i ↦ b + L (x i)) - w.expect fun i ↦ b + L (x i)‖ ^ 2 ≤
      ‖L‖ ^ 2 * SimplexLeastSquares.gap x y c r w :=
  SimplexLeastSquares.sq_norm_expect_sub_le_gap hr h b L

end LeastSquares

section Projection

open LinearRegression

variable {A B E : Type*} [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (C : A →ₗ[ℝ] E)

/-- Residualizing needs only a projection onto the orthogonal complement of the control range. -/
noncomputable example [C.rangeᗮ.HasOrthogonalProjection] : E →L[ℝ] E := residualMaker C

/-- Profiling needs a projection onto the control range, which also supplies `residualMaker`. -/
example [C.range.HasOrthogonalProjection] (f : B → E) (g : B → ℝ) {K : Set B} {a : A} {b : B}
    (hb : b ∈ K) :
    IsMinOn (fun p : A × B ↦ ‖f p.2 - C p.1‖ ^ 2 + g p.2) (Set.univ ×ˢ K) (a, b) ↔
      IsLeastSquaresCoeff C (f b) a ∧
        IsMinOn (fun b ↦ ‖residualMaker C (f b)‖ ^ 2 + g b) K b :=
  isMinOn_profile_iff C f g hb

example [C.range.HasOrthogonalProjection] {ι : Type*} [Fintype ι] {x : ι → E} {y : E}
    {c r : ι → ℝ} {w : FinDist ι} {a : A} :
    (∀ (v : FinDist ι) (a' : A), ‖y - w.expect x - C a‖ ^ 2 + w.expect c + ∑ i, r i * w.pmf i ^ 2 ≤
        ‖y - v.expect x - C a'‖ ^ 2 + v.expect c + ∑ i, r i * v.pmf i ^ 2) ↔
      IsLeastSquaresCoeff C (y - w.expect x) a ∧
        ∀ v, SimplexLeastSquares.loss (fun i ↦ residualMaker C (x i)) (residualMaker C y) c r w ≤
          SimplexLeastSquares.loss (fun i ↦ residualMaker C (x i)) (residualMaker C y) c r v :=
  SimplexLeastSquares.forall_profile_le_iff C

end Projection

end SimplexLeastSquaresPublicImportTest
