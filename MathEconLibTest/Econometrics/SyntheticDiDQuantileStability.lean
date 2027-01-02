/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCertificate
import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pre-period fit alone does not control post-period predictions

There are two donors and one rank. The pre-period donor values are zero and
δ, and the target is zero. Their post-period quantiles are zero and one.
At δ = 0 both pure weights optimize. At δ > 0 the optimum is unique, but
the other vertex has loss δ² and first-order gap 2δ² while its post prediction
still differs by one. The transport theorem therefore needs its stated affine
representation bound in addition to an optimization certificate.
-/

set_option linter.privateModule false
open BigOperators MathEconLib.Probability
open MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

namespace MathEconLibTest.Econometrics.SyntheticDiDQuantileStability

noncomputable section

private def μ : FinDist Unit := FinDist.pure ()
private def w₀ : FinDist (Fin 2) := FinDist.pure 0
private def w₁ : FinDist (Fin 2) := FinDist.pure 1
private def pre (δ : ℝ) (c : Fin 2) (_ : Unit) : ℝ := ![0, δ] c
private def post : Fin 2 → Unit → ℝ := pre 1
private def target (_ : Unit) : ℝ := 0

private theorem loss_eq (δ : ℝ) (w : FinDist (Fin 2)) :
    loss μ (pre δ) target w = (w.pmf 1 * δ) ^ 2 := by
  simp [loss, μ, pre, target, FinDist.expect,
    Fin.sum_univ_two, smul_eq_mul]

/-- The zero donor satisfies the coordinate-gradient certificate for every δ. -/
private theorem zero_isFit (δ : ℝ) : IsFit μ (pre δ) target w₀ := by
  apply (isFit_iff_gradient_le μ (pre δ) target w₀).mpr
  intro c
  simp [gradient, barycenter, w₀, pre, target, FinDist.expect_pure]

/-- Identical pre-period curves permit distinct optimal donor weights. -/
example : IsFit μ (pre 0) target w₀ ∧ IsFit μ (pre 0) target w₁ := by
  refine ⟨zero_isFit 0, ?_⟩
  intro v
  simp [loss_eq]

/-- Their post-period quantile predictions are nevertheless zero and one. -/
example : barycenter w₀ post () = 0 ∧ barycenter w₁ post () = 1 := by
  simp [barycenter, w₀, w₁, post, pre, FinDist.expect_pure]

/-- Zero pre-period distance between exact optima leaves post disagreement free. -/
example : distanceSq μ (pre 0) w₀ w₁ = 0 ∧
    |barycenter w₁ post () - barycenter w₀ post ()| = 1 := by
  simp [distanceSq, barycenter, w₀, w₁, post, pre, FinDist.expect_pure]

/-- The transport theorem forces a nonvanishing approximation residual when
identical pre-period donors have these different post-period targets. -/
example (a : ℝ) (b : Unit → ℝ) (ρ : ℝ)
    (h : ∀ c, |post c () - (a + ∑ k, μ.pmf k * b k * pre 0 c k)| ≤ ρ) :
    1 ≤ 2 * ρ := by
  have ht := prediction_transport_bound μ w₁ w₀ (pre 0)
    (fun c ↦ post c ()) a b ρ h
  simpa [barycenter, w₀, w₁, post, pre, FinDist.expect_pure] using ht

/-- Positive δ makes the two pre-period curves distinct. -/
example {δ : ℝ} (hδ : 0 < δ) : pre δ 0 () < pre δ 1 () := by
  simpa [pre] using hδ

/-- At the other vertex, the loss and first-order gap vanish quadratically in δ. -/
example (δ : ℝ) : IsFit μ (pre δ) target w₀ ∧
    loss μ (pre δ) target w₁ = δ ^ 2 ∧
    w₁.expect (gradient μ (pre δ) target w₁) -
      gradient μ (pre δ) target w₁ 0 = 2 * δ ^ 2 ∧
    |barycenter w₁ post () - barycenter w₀ post ()| = 1 := by
  refine ⟨zero_isFit δ, ?_, ?_, ?_⟩
  · simp [loss_eq, w₁]
  · simp [gradient, barycenter, μ, pre, target, w₁,
      FinDist.expect_pure]
    ring
  · simp [barycenter, w₀, w₁, post, pre, FinDist.expect_pure]

/-- With δ positive, every optimum assigns zero mass to the second donor. -/
private theorem optimal_mass_one_eq_zero {δ : ℝ} (hδ : 0 < δ)
    {w : FinDist (Fin 2)} (hw : IsFit μ (pre δ) target w) : w.pmf 1 = 0 := by
  have h := hw w₀
  rw [loss_eq, loss_eq] at h
  simp [w₀] at h
  exact h.resolve_right (ne_of_gt hδ)

/-- In this two-donor example, zero mass on donor one makes the optimum unique. -/
example {δ : ℝ} (hδ : 0 < δ) {w : FinDist (Fin 2)}
    (hw : IsFit μ (pre δ) target w) : w = w₀ := by
  have hz := optimal_mass_one_eq_zero hδ hw
  have hs := w.sum_one
  rw [Fin.sum_univ_two, hz, add_zero] at hs
  exact FinDist.eq_pure_of_pmf_eq_one hs

/-- Donors can disagree arbitrarily at a zero-mass rank. If they agree on the other rank,
their mixtures are all optimal, even when the target is different. -/
example (x : Fin 2 → Fin 2 → ℝ) (z : ℝ) (hx : ∀ c, x c 0 = z)
    (y : Fin 2 → ℝ) (w : FinDist (Fin 2)) :
    gap (FinDist.pure 0) x y w = 0 := by
  rw [← isFit_iff_gap_zero]
  intro v
  simp [loss, hx, FinDist.expect_const]

end

end MathEconLibTest.Econometrics.SyntheticDiDQuantileStability
