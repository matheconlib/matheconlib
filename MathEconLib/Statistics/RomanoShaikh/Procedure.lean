/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.Calibration
public import MathEconLib.Statistics.RomanoShaikh.StepDown
import Mathlib.Tactic.Linarith

/-!
# From subset maxima to simultaneous confidence regions

Romano and Shaikh (2010), Algorithm 2.1, Theorem 2.1 and equation (14).
The level parameter p is desired coverage. A model supplies a normalized
statistic, e.g. aₙ Q̂ₙ(θ), and a nonempty set I of true nulls. Only the oracle
maximum has a measurability requirement. The reported region never uses I.

The miss probability is an outer probability. Its bound gives an inner
coverage guarantee even when the index set is uncountable.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.RomanoShaikh

variable {Ω E Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- The normalized statistic at all parameters, evaluated on the supplied data. -/
abbrev Score (E Θ : Type*) := (n : ℕ) → (Fin n → E) → Θ → ℝ

/-- Supremum over a candidate set. Only nonempty sets enter the comparisons. -/
def supremum (T : Score E Θ) (K : Set Θ) : Root E :=
  fun n x => sSup (T n x '' K)

/-- Conditions ensuring that the supremum exists as a real number and the
oracle root has a law. No measurable selection of a maximizer is required. -/
structure Regular (T : Score E Θ) (I : Set Θ) : Prop where
  nonempty : I.Nonempty
  bounded : ∀ n x, BddAbove (Set.range (T n x))
  measurable : ∀ n, Measurable (supremum T I n)

variable (P : Sample Ω E) (T : Score E Θ) {I : Set Θ}

/-- Full-sample test statistics. -/
def observed (n : ℕ) (ω : Ω) : Θ → ℝ := T n (P.data n ω)

/-- Equation (14). Each candidate set uses the same subsamples. -/
def critical (n b : ℕ) (p : ℝ) (ω : Ω) (K : Set Θ) : ℝ :=
  blockCutoff P (supremum T K) n b p ω

/-- The region accepted throughout Algorithm 2.1, initialized at the entire space. -/
def region (n b : ℕ) (p : ℝ) : Ω → Set Θ :=
  finalRegion (observed P T n) (critical P T n b p) (fun _ => Set.univ)

/-- A true hypothesis is rejected at some stage. -/
def falseRejection (I : Set Θ) (n b : ℕ) (p : ℝ) : Set Ω :=
  {ω | ∃ j θ, θ ∈ I ∧ θ ∉ stages (observed P T n)
    (critical P T n b p) (fun _ => Set.univ) ω j}

/-- The oracle distribution Jₙ in the paper. -/
def oracleLaw (h : Regular T I) : ℕ → ProbabilityMeasure ℝ :=
  rootLaw P (supremum T I) h.measurable

variable {T}

theorem Regular.bddAbove (h : Regular T I) (K : Set Θ) (n : ℕ) (x : Fin n → E) :
    BddAbove (T n x '' K) :=
  (h.bounded n x).mono (Set.image_subset_range _ _)

theorem Regular.le_supremum (h : Regular T I) (n : ℕ) (x : Fin n → E)
    {θ : Θ} (hθ : θ ∈ I) : T n x θ ≤ supremum T I n x :=
  le_csSup (h.bddAbove I n x) (Set.mem_image_of_mem _ hθ)

/-- Monotonicity (12) follows from the shared blocks and the empirical quantile.
The left set need only be nonempty, and need not be the true set. -/
theorem critical_mono (h : Regular T I) {n b : ℕ} (hfit : b ≤ n) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (ω : Ω) (A B : Set Θ)
    (hne : A.Nonempty) (hAB : A ⊆ B) :
    critical P T n b p ω A ≤ critical P T n b p ω B := by
  let _ := subsets_nonempty hfit
  unfold critical blockCutoff
  apply Quantile.empiricalCutoff_mono hp hp1
  intro s
  exact csSup_le_csSup (h.bddAbove B b (P.block ω s))
    (hne.image _) (Set.image_mono hAB)

/-- The maximum exceeds the threshold precisely when some true point exceeds it. -/
theorem oracle_event_eq (h : Regular T I) (n b : ℕ) (p : ℝ) :
    {ω | ∃ θ ∈ I, critical P T n b p ω I < observed P T n ω θ} =
      exceedance P (supremum T I) n b p := by
  ext ω
  constructor
  · rintro ⟨θ, hθ, hgt⟩
    exact lt_of_lt_of_le hgt (h.le_supremum n (P.data n ω) hθ)
  · intro hgt
    by_contra hn
    change critical P T n b p ω I < supremum T I n (P.data n ω) at hgt
    refine (not_lt_of_ge ?_) hgt
    apply csSup_le (h.nonempty.image _)
    rintro _ ⟨θ, hθ, rfl⟩
    exact le_of_not_gt fun ht => hn ⟨θ, hθ, ht⟩

/-- Theorem 2.1 specialized to the empirical critical values. -/
theorem falseRejection_subset (h : Regular T I) {n b : ℕ} (hfit : b ≤ n)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    falseRejection P T I n b p ⊆ exceedance P (supremum T I) n b p := by
  rw [← oracle_event_eq P h]
  exact error_subset_univ _ _ _ (fun ω K => critical_mono P h hfit hp hp1 ω I K h.nonempty)

/-- A bound on outer miss probability implies a lower coverage bound also
when the event has no separate measurability proof. -/
theorem coverage_of_miss {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω}
    {r : ℝ} (h : μ.real Aᶜ ≤ r) : 1 - r ≤ μ.real A := by
  have hu : (1 : ℝ) ≤ μ.real A + μ.real Aᶜ := by
    simpa using (measureReal_union_le (μ := μ) A Aᶜ)
  linarith

/-- All three conclusions of Theorem 2.2 at a specified error allowance.
The miss bound also records inner coverage through the complement. -/
structure Guarantees (P : Sample Ω E) (T : Score E Θ) (I : Set Θ)
    (n b : ℕ) (p ε : ℝ) : Prop where
  oracle : P.μ.real (exceedance P (supremum T I) n b p) ≤ 1 - p + ε
  fwer : P.μ.real (falseRejection P T I n b p) ≤ 1 - p + ε
  miss : P.μ.real {ω | ¬ I ⊆ region P T n b p ω} ≤ 1 - p + ε
  coverage : p - ε ≤ P.μ.real {ω | I ⊆ region P T n b p ω}

/-- One calibration inequality supplies all the coverage guarantees. -/
theorem guarantees_of_calibration (h : Regular T I) {n b : ℕ} (hfit : b ≤ n)
    {p ε : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hc : P.μ.real (exceedance P (supremum T I) n b p) ≤ 1 - p + ε) :
    Guarantees P T I n b p ε := by
  have hf := (measureReal_mono (μ := P.μ) (falseRejection_subset P h hfit hp hp1)).trans hc
  have hm : P.μ.real {ω | ¬ I ⊆ region P T n b p ω} ≤ 1 - p + ε := by
    unfold region
    rw [finalRegion_error_eq]
    exact hf
  refine ⟨hc, hf, hm, ?_⟩
  have := coverage_of_miss (μ := P.μ) (A := {ω | I ⊆ region P T n b p ω}) hm
  linarith

end MathEconLib.Statistics.RomanoShaikh
