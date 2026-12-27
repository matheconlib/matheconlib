/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileMean
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantileFit
public import MathEconLibExamples.Econometrics.SyntheticDiD.QuantilePanel

/-!
# Distributional predictions and one missing untreated distribution

First fit the simplex weights date by date and average them for prediction.
Then, as a separate specification, impose bounds on untreated fixed-rank DiD
contrasts. One treated unit and one post date leave one entire quantile curve
unobserved. All restrictions must hold for that same curve.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {C B K P : Type*} [Fintype C] [Fintype B]

/-- A donor vector obtained by averaging optimal fits across pre dates.
The definition retains every possible choice in case of a tie. -/
def IsAverageFit [Fintype K] (μ : FinDist K) (l : FinDist B)
    (x : B → C → K → ℝ) (y : B → K → ℝ) (ω : FinDist C) : Prop :=
  ∃ w : B → FinDist C, (∀ b, IsFit μ (x b) (y b) (w b)) ∧ ω = FinDist.finMixture l w

/-- Every input with donors admits an averaged fit with a nondecreasing post
prediction whenever the supplied post donor curves are nondecreasing. -/
theorem exists_averageFit [Fintype K] [Nonempty K] [Nonempty C] [Preorder K]
    (μ : FinDist K) (l : FinDist B) (x : B → C → K → ℝ) (y : B → K → ℝ)
    (z : C → K → ℝ) (hz : ∀ c, Monotone (z c)) :
    ∃ ω, IsAverageFit μ l x y ω ∧ Monotone (barycenter ω z) := by
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice (fun b ↦ exists_fit μ (x b) (y b))
  exact ⟨_, ⟨w, hw, rfl⟩, monotone_barycenter _ z hz⟩

/-- Fill only the unobserved treated post cell of the untreated panel. -/
def complete (Q : K → Panel C Unit B Unit) (g : K → ℝ) (k : K) : Panel C Unit B Unit
  | .inr _, .inr _ => g k
  | i, t => Q k i t

/-- Each specification may use its own donor and pre-date weights. All weights
are fixed across ranks. A restricted pool uses zero mass on excluded donors. -/
noncomputable def predictions (ω : P → FinDist C) (l : P → FinDist B)
    (Q : K → Panel C Unit B Unit) (p : P) : K → ℝ :=
  corrected (ω p) (FinDist.pure ()) (l p) (FinDist.pure ()) Q

variable (ω : P → FinDist C) (l : P → FinDist B) (Q : K → Panel C Unit B Unit)

/-- The error in a pool's prediction is its untreated contrast after completion. -/
theorem contrast_complete (g : K → ℝ) (p : P) (k : K) :
    contrast (ω p) (FinDist.pure ()) (l p) (FinDist.pure ()) (complete Q g k) =
      g k - predictions ω l Q p k := by
  rw [contrast_eq_gap]
  simp [observed, corrected, predictions, complete, FinDist.expect_pure]

variable [LinearOrder K]

/-- Admissibility of a candidate for the one missing distribution. The other
cells are supplied by the researcher as quantile curves. -/
def Accepts (ε : ℝ) (g : K → ℝ) : Prop :=
  Monotone g ∧ ∀ p k, |contrast (ω p) (FinDist.pure ()) (l p) (FinDist.pure ())
    (complete Q g k)| ≤ ε

theorem accepts_iff (ε : ℝ) (g : K → ℝ) :
    Accepts ω l Q ε g ↔ UniformSelection (predictions ω l Q) ε g := by
  simp only [Accepts, UniformSelection, contrast_complete]

/-- An observable sharp threshold for existence of a single completion that
bounds every pool's untreated contrast simultaneously. -/
theorem exists_completion_iff [Fintype P] [Nonempty P] [Fintype K] [Nonempty K] (ε : ℝ) :
    (∃ g, Accepts ω l Q ε g) ↔ sharpError (predictions ω l Q) ≤ ε := by
  simp_rw [accepts_iff]
  rw [exists_uniformSelection_iff, sharpError_le_iff]

/-- The same test with a fixed untreated mean, for example the observed treated
post mean minus a proposed scalar effect. -/
theorem exists_completion_mean_iff [Fintype P] [Nonempty P] [Fintype K] [Nonempty K]
    (μ : FinDist K) (m ε : ℝ) :
    (∃ g, Accepts ω l Q ε g ∧ μ.expect g = m) ↔
      sharpMeanError (predictions ω l Q) μ m ≤ ε := by
  simp_rw [accepts_iff]
  exact exists_uniformSelection_mean_iff _ _ _ _

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
