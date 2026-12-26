/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! # A normalized finite log-price system

For `a > 0` and strictly positive coefficients, the system
`exp ((a + 1) * v i) = ∑ j, A i j * exp (-a * v j)` has a unique solution.
Its log update is antitone and contracts the sup norm by `a / (a + 1)`.
The residual bound controls distance to this normalized solution.
`Endowment` supplies a symmetric CES economy whose clearing prices satisfy
this system after a common nominal normalization; the abstract coefficient
system itself imposes no economic interpretation on `A`.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
open scoped NNReal
variable {I : Type*} [Fintype I]

/-- The normalized exponential equations in log prices. -/
def PriceSystem (a : ℝ) (A : I → I → ℝ) (v : I → ℝ) : Prop :=
  ∀ i, Real.exp ((a+1)*v i) = ∑ j, A i j * Real.exp (-a*v j)

/-- The log update whose fixed points solve `PriceSystem` under positivity. -/
def priceMap (a : ℝ) (A : I → I → ℝ) (v : I → ℝ) : I → ℝ :=
  fun i => Real.log (∑ j, A i j * Real.exp (-a*v j)) / (a+1)

theorem discounted_antitone_lipschitz
    (F : (I → ℝ) → (I → ℝ)) (q : ℝ≥0)
    (hanti : Antitone F)
    (hshift : ∀ (v : I → ℝ) (t : ℝ), F (fun i => v i + t) = fun i => F v i - q * t) :
    LipschitzWith q F := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (dist_pi_le_iff (mul_nonneg q.coe_nonneg dist_nonneg)).2
  intro i
  have hvw : v ≤ fun j => w j + dist v w := by
    intro j
    have h := (dist_pi_le_iff dist_nonneg).1 (le_refl (dist v w)) j
    rw [Real.dist_eq] at h
    have := (abs_le.mp h).2
    linarith
  have hwv : w ≤ fun j => v j + dist v w := by
    intro j
    have h := (dist_pi_le_iff dist_nonneg).1 (le_refl (dist v w)) j
    rw [Real.dist_eq] at h
    have := (abs_le.mp h).1
    linarith
  have h1 := hanti hvw i
  have h2 := hanti hwv i
  rw [hshift] at h1 h2
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by dsimp at h1; linarith, by dsimp at h2; linarith⟩

theorem priceSum_pos [Nonempty I] {A : I → I → ℝ} (hA : ∀ i j, 0 < A i j)
    (a : ℝ) (v : I → ℝ) (i : I) :
    0 < ∑ j, A i j * Real.exp (-a*v j) :=
  Finset.sum_pos (fun j _ => mul_pos (hA i j) (Real.exp_pos _)) Finset.univ_nonempty

theorem priceMap_antitone [Nonempty I] {a : ℝ} {A : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) : Antitone (priceMap a A) := by
  intro v w hvw i
  apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ a+1)
  apply Real.log_le_log (priceSum_pos hA a w i)
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hA i j).le
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (hvw j) ha.le
  linarith

theorem priceMap_shift [Nonempty I] {a : ℝ} {A : I → I → ℝ}
    (hA : ∀ i j, 0 < A i j) (v : I → ℝ) (t : ℝ) :
    priceMap a A (fun j => v j + t) = fun i => priceMap a A v i - a/(a+1)*t := by
  funext i
  have hs : (∑ j, A i j * Real.exp (-a*(v j+t))) =
      (∑ j, A i j * Real.exp (-a*v j)) * Real.exp (-a*t) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -a*(v j+t) = -a*v j + -a*t by ring, Real.exp_add]
    ring
  dsimp [priceMap]
  rw [hs, Real.log_mul (ne_of_gt (priceSum_pos hA a v i)) (Real.exp_ne_zero _),
    Real.log_exp]
  ring

theorem priceMap_contracting [Nonempty I] {a : ℝ} {A : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) :
    ContractingWith ⟨a/(a+1), div_nonneg ha.le (by linarith)⟩ (priceMap a A) := by
  constructor
  · change a/(a+1) < 1
    exact (div_lt_one (by linarith)).2 (by linarith)
  · exact discounted_antitone_lipschitz _ _ (priceMap_antitone ha hA) (priceMap_shift hA)

theorem priceSystem_iff_fixed [Nonempty I] {a : ℝ} {A : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) (v : I → ℝ) :
    PriceSystem a A v ↔ priceMap a A v = v := by
  have hn : a+1 ≠ 0 := by linarith
  constructor
  · intro h
    funext i
    dsimp [priceMap]
    rw [← h i, Real.log_exp]
    exact mul_div_cancel_left₀ (v i) hn
  · intro h i
    have hi := congrFun h i
    dsimp [priceMap] at hi
    have he : (a+1)*v i = Real.log (∑ j, A i j * Real.exp (-a*v j)) := by
      rw [div_eq_iff hn] at hi
      linarith
    rw [he, Real.exp_log (priceSum_pos hA a v i)]

theorem existsUnique_priceSystem [Nonempty I] {a : ℝ} {A : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) : ∃! v, PriceSystem a A v := by
  have hc := priceMap_contracting ha hA
  refine ⟨hc.fixedPoint (priceMap a A), ?_, ?_⟩
  · exact (priceSystem_iff_fixed ha hA _).2 hc.fixedPoint_isFixedPt
  · intro v hv
    exact hc.fixedPoint_unique ((priceSystem_iff_fixed ha hA v).1 hv)

/-- The update residual controls the sup-norm error to the unique solution. -/
theorem priceSystem_residual_bound [Nonempty I] {a : ℝ} {A : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) {vStar : I → ℝ}
    (hvStar : PriceSystem a A vStar) (v : I → ℝ) :
    dist v vStar ≤ dist v (priceMap a A v) / (1 - a/(a+1)) := by
  exact (priceMap_contracting ha hA).dist_le_of_fixedPoint v
    ((priceSystem_iff_fixed ha hA vStar).1 hvStar)

end MathEconLib.Examples.Trade
