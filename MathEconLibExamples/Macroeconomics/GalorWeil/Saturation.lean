/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturating innovation functions

The innovation rule in the worked example adds one saturating term in population
and another in education. The same one-variable proof gives strict monotonicity
and concavity of each term on the nonnegative half-line.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Innovation
open Set

def sat (c a b x : ℝ) := c + a * x / (b + x)
def first (a b x : ℝ) := a * b / (b + x) ^ 2
def second (a b x : ℝ) := -2 * a * b / (b + x) ^ 3

lemma first_derivative (c a : ℝ) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    HasDerivAt (sat c a b) (first a b x) x := by
  have hn : b + x ≠ 0 := by positivity
  convert (hasDerivAt_const x c).add
    (((hasDerivAt_id x).const_mul a).div
      ((hasDerivAt_const x b).add (hasDerivAt_id x)) hn) using 1 <;>
    first | rfl | (simp only [first, Pi.add_apply, id_eq, zero_add, mul_one]; field_simp; ring)

lemma second_derivative (a : ℝ) {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    HasDerivAt (first a b) (second a b x) x := by
  have hn : b + x ≠ 0 := by positivity
  convert (hasDerivAt_const x (a * b)).div
    (((hasDerivAt_const x b).add (hasDerivAt_id x)).pow 2)
    (pow_ne_zero 2 hn) using 1 <;>
    first
    | rfl
    | simp only [second, Pi.add_apply, Pi.pow_apply, id_eq, zero_add, mul_one]
      field_simp
      ring

lemma signs {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    0 < first a b x ∧ second a b x < 0 := by
  constructor
  · unfold first; positivity
  · unfold second
    apply div_neg_of_neg_of_pos
    · have : 0 < a * b := mul_pos ha hb
      nlinarith
    · positivity

lemma strict_concavity (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictConcaveOn ℝ (Ici 0) (sat c a b) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ici 0)
  · intro x hx
    exact (first_derivative c a hb hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa using hx
    have hfun : deriv (sat c a b) =ᶠ[nhds x] first a b := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      exact (first_derivative c a hb hy.le).deriv
    change deriv (deriv (sat c a b)) x < 0
    rw [Filter.EventuallyEq.deriv_eq hfun, (second_derivative a hb hx0.le).deriv]
    exact (signs ha hb hx0.le).2

lemma strict_increasing (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (sat c a b) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold sat
  suffices h : a * x / (b + x) < a * y / (b + y) by linarith
  apply (div_lt_div_iff₀ (by positivity : 0 < b + x) (by positivity : 0 < b + y)).mpr
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.mpr hxy)]

end MathEconLibExamples.Macroeconomics.GalorWeil.Innovation
end
