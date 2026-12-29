/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileCertificate
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileTransport
public import MathEconLibExamples.Econometrics.SyntheticDiD.SimplexDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A certified line search for distributional synthetic controls

Use a single minimum-gradient donor and an exact line search. An acceleration
may replace that update if its feasible result has no greater loss. No curvature
lower bound, matrix inversion, ridge, or uniqueness assumption enters the rates.
Prediction transfer to a new date has its own explicit premise.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C K : Type*} [Fintype C] [Nonempty C] [Fintype K]
variable (μ : FinDist K) (x : C → K → ℝ) (y : K → ℝ)

open Classical in
/-- The minimizing point on the segment toward a minimum-gradient vertex. -/
noncomputable def update (w : FinDist C) : FinDist C :=
  let v := FinDist.pure (best μ x y w)
  FinDist.mixture (Descent.step (gap μ x y w) (distanceSq μ x v w) (gap_nonneg μ x y w)) v w

/-- Every trial step gives a bound on the loss after exact line search. -/
theorem update_bound (w : FinDist C) (s : unitInterval) :
    loss μ x y (update μ x y w) ≤
      loss μ x y w - (s : ℝ) * gap μ x y w + (s : ℝ)^2 * radius μ x := by
  classical
  let v := FinDist.pure (best μ x y w)
  have hg : v.expect (gradient μ x y w) - w.expect (gradient μ x y w) =
      -gap μ x y w := by
    simp only [v, FinDist.expect_pure, gap, neg_sub]
  let t := Descent.step (gap μ x y w) (distanceSq μ x v w) (gap_nonneg μ x y w)
  have h₁ := step_eq μ x y w v t
  rw [hg] at h₁
  have h₂ := Descent.step_min _ _ (gap_nonneg μ x y w) (distanceSq_nonneg μ x v w) s
  have h₃ := mul_le_mul_of_nonneg_left (distanceSq_le_radius μ x v w) (sq_nonneg (s : ℝ))
  change loss μ x y (FinDist.mixture t v w) ≤ _
  dsimp only [t] at h₁ ⊢
  linarith

/-- A monotone safeguard for acceleration. Each output is on the simplex by type. -/
def Safeguarded (w : ℕ → FinDist C) : Prop :=
  ∀ n, loss μ x y (w (n + 1)) ≤ loss μ x y (update μ x y (w n))

/-- The ordinary sequence exists from every simplex start. -/
noncomputable def iterates (start : FinDist C) : ℕ → FinDist C
  | 0 => start
  | n + 1 => update μ x y (iterates start n)

theorem iterates_safeguarded (start : FinDist C) :
    Safeguarded μ x y (iterates μ x y start) := fun _ ↦ le_rfl

variable (w : ℕ → FinDist C)

/-- From a comparison with one feasible step to a uniform optimization guarantee. -/
theorem descent_trace (hw : Safeguarded μ x y w) (v : FinDist C) (hv : IsFit μ x y v) :
    Descent.Trace (fun n ↦ loss μ x y (w n) - loss μ x y v)
      (fun n ↦ gap μ x y (w n)) (radius μ x) where
  radius := (distanceSq_nonneg μ x v v).trans (distanceSq_le_radius μ x v v)
  nonneg n := sub_nonneg.mpr (hv (w n))
  bound n := loss_gap_le_gap μ x y (w n) v
  decrease n s := by
    linarith [hw n, update_bound μ x y (w n) s]

/-- Last-iterate bound on excess weighted squared quantile loss. -/
theorem loss_rate (hw : Safeguarded μ x y w) (v : FinDist C) (hv : IsFit μ x y v)
    (n : ℕ) (hn : 1 ≤ n) :
    loss μ x y (w n) - loss μ x y v ≤ 4 * radius μ x / ((n : ℝ) + 2) :=
  (descent_trace μ x y w hw v hv).last n hn

/-- The observable gap meets the tolerance at some full scan from N through 2N−1. -/
theorem stopping_rate [Nonempty K] (hw : Safeguarded μ x y w) (N : ℕ) (hN : 1 ≤ N) :
    ∃ j < N, gap μ x y (w (N + j)) ≤ 4 * radius μ x / (N : ℝ) := by
  obtain ⟨v, hv⟩ := exists_fit μ x y
  exact (descent_trace μ x y w hw v hv).gap_in_block N hN

/-- A quantitative separation assumption suffices for weight stability.
It needs to hold only for the candidate and comparator under consideration. -/
theorem weights_bound (u v : FinDist C) (hv : IsFit μ x y v)
    (κ : ℝ) (hκ : 0 < κ)
    (hsep : κ * ∑ c, (u.pmf c - v.pmf c) ^ 2 ≤ distanceSq μ x u v) :
    ∑ c, (u.pmf c - v.pmf c) ^ 2 ≤ gap μ x y u / κ := by
  rw [le_div_iff₀ hκ, mul_comm]
  exact hsep.trans (fit_distance_le_gap μ x y u v hv)

/-- Without curvature, bound a post target directly by how closely its donor
values can be represented by an affine function of their pre quantiles. -/
theorem post_bound (u v : FinDist C) (hv : IsFit μ x y v)
    (z : C → ℝ) (a : ℝ) (b : K → ℝ) (ρ : ℝ)
    (h : ∀ c, |z c - (a + ∑ k, μ.pmf k * b k * x c k)| ≤ ρ) :
    |u.expect z - v.expect z| ≤ 2 * ρ +
      Real.sqrt (∑ k, μ.pmf k * (b k)^2) * Real.sqrt (gap μ x y u) := by
  apply (prediction_transport_bound μ u v x z a b ρ h).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (fit_distance_le_gap μ x y u v hv)) (Real.sqrt_nonneg _))

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
