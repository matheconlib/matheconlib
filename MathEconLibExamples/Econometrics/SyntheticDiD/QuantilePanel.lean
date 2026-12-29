/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Contrasts
import Mathlib.Tactic.Ring

/-!
# From distributional synthetic controls to a fixed-rank DiD contrast

The donor prediction follows Gunsilius (2023),
[Distributional Synthetic Controls](https://doi.org/10.3982/ECTA18260).
We separately study an additive change at each fixed rank. The latter needs a
rank-specific identifying restriction and may fail to be nondecreasing.

The panel has a common rank grid. Weighted averages of quantiles across cells
are barycenters. For empirical step functions, use the common refinement of all
rank breakpoints and the probability mass of each interval.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C I B A K : Type*} [Fintype C] [Fintype I] [Fintype B] [Fintype A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- One donor weight vector for the entire quantile curve. -/
noncomputable def barycenter (x : C → K → ℝ) (k : K) : ℝ :=
  ω.expect (fun c ↦ x c k)

/-- A donor prediction respects rank order, including flat portions of a curve. -/
theorem monotone_barycenter [Preorder K] (x : C → K → ℝ) (hx : ∀ c, Monotone (x c)) :
    Monotone (barycenter ω x) :=
  fun _ _ hij ↦ ω.expect_mono _ _ fun c ↦ hx c hij

/-- Averaging date-specific donor weights gives the same post prediction as averaging
the corresponding curves. Use uniform date weights for the pre-period average. -/
theorem barycenter_average (w : B → FinDist C) (x : C → K → ℝ) (k : K) :
    barycenter (FinDist.finMixture l w) x k =
      l.expect (fun b ↦ barycenter (w b) x k) :=
  FinDist.expect_finMixture l w (fun c ↦ x c k)

/-- The observed treated post curve, with the same weights at all ranks. -/
noncomputable def observed (Q : K → Panel C I B A) (k : K) : ℝ :=
  ν.expect (fun i ↦ π.expect (fun a ↦ Q k (.inr i) (.inr a)))

/-- The candidate untreated curve adds donor changes to the treated baseline.
Order must be checked separately. -/
noncomputable def corrected (Q : K → Panel C I B A) (k : K) : ℝ :=
  ν.expect (fun i ↦ l.expect (fun b ↦ Q k (.inr i) (.inl b))) +
  (ω.expect (fun c ↦ π.expect (fun a ↦ Q k (.inl c) (.inr a))) -
   ω.expect (fun c ↦ l.expect (fun b ↦ Q k (.inl c) (.inl b))))

theorem contrast_eq_gap (Q : K → Panel C I B A) (k : K) :
    contrast ω ν l π (Q k) = observed ν π Q k - corrected ω ν l π Q k := by
  unfold contrast observed corrected
  ring

/-- Exact recovery at every rank is equivalent to zero untreated contrast at
every rank. The input equation says that only treated post cells can change. -/
theorem corrected_eq_iff (Q Q₀ : K → Panel C I B A) (τ : K → I → A → ℝ)
    (h : ∀ k, Q k = Q₀ k + treatment (τ k)) :
    corrected ω ν l π Q = observed ν π Q₀ ↔ ∀ k, contrast ω ν l π (Q₀ k) = 0 := by
  have he (k : K) : corrected ω ν l π Q k = corrected ω ν l π Q₀ k := by
    simp [corrected, h k, treatment]
  rw [funext he, funext_iff]
  exact forall_congr' fun k ↦ by rw [contrast_eq_gap, sub_eq_zero, eq_comm]

variable [Fintype K] (μ : FinDist K)

/-- A panel of rank averages. For exact empirical step grids these are cell means. -/
noncomputable def averagePanel (Q : K → Panel C I B A) : Panel C I B A :=
  fun i t ↦ μ.expect (fun k ↦ Q k i t)

private theorem average_cell {X J : Type*} [Fintype X] [Fintype J]
    (u : FinDist X) (v : FinDist J) (f : K → X → J → ℝ) :
    μ.expect (fun k ↦ u.expect (fun x ↦ v.expect (f k x))) =
      u.expect (fun x ↦ v.expect (fun j ↦ μ.expect (fun k ↦ f k x j))) := by
  rw [exchange_expect μ u (fun k x ↦ v.expect (f k x))]
  exact congrArg u.expect (funext fun x ↦ exchange_expect μ v (fun k ↦ f k x))

/-- Integrating a fixed-weight quantile contrast gives the ordinary synthetic DiD
contrast on cell means. This is a deterministic identity before any shape repair. -/
theorem contrast_average (Q : K → Panel C I B A) :
    μ.expect (fun k ↦ contrast ω ν l π (Q k)) = contrast ω ν l π (averagePanel μ Q) := by
  simp only [contrast, averagePanel, expect_sub']
  rw [average_cell μ ν π (fun k i a ↦ Q k (.inr i) (.inr a)),
    average_cell μ ν l (fun k i b ↦ Q k (.inr i) (.inl b)),
    average_cell μ ω π (fun k c a ↦ Q k (.inl c) (.inr a)),
    average_cell μ ω l (fun k c b ↦ Q k (.inl c) (.inl b))]

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
