/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Buying forecasts to reduce a guaranteed grant

The authority commits the same grant in every report and may choose a different
allocation after each report. A cell consists of states giving that report positive
probability. Even an empty cell must meet the baseline payment rules. The fee is
paid separately, outside the distribution ceiling. This is a worst-case guarantee.

The comparison uses stochastic postprocessing in the sense of Blackwell (1953),
Equivalent Comparisons of Experiments. Only the forward implication is used.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.ForecastFunding

open Finset Probability

variable {Ω S T : Type*} [Fintype S] [Fintype T]

/-- States consistent with a report. No prior is required. -/
def cell (P : Ω → FinDist S) (s : S) : Set Ω := {ω | 0 < (P ω).pmf s}

/-- A common grant, with payment decisions taken separately in each cell. -/
def Guarantees (D : Set Ω → ℝ → Prop) (P : Ω → FinDist S) (g : ℝ) : Prop :=
  ∀ s, D (cell P s) g

/-- The most expensive report sets the common minimum. -/
def worst [Nonempty S] (a : S → ℝ) : ℝ := univ.sup' univ_nonempty a

/-- Each report has an attained interval of grants up to the same ceiling. -/
def Schedule (D : Set Ω → ℝ → Prop) (P : Ω → FinDist S) (U : ℝ) (a : S → ℝ) : Prop :=
  ∀ s, a s ≤ U ∧ ∀ g, D (cell P s) g ↔ g ∈ Set.Icc (a s) U

variable {D : Set Ω → ℝ → Prop} {P : Ω → FinDist S} {U : ℝ} {a : S → ℝ}

/-- Every original report can be matched to a postprocessed report that
contains all its states, even when postprocessing is randomized. -/
theorem cell_subset (P : Ω → FinDist S) (K : S → FinDist T) (s : S) :
    ∃ t, cell P s ⊆ cell (fun ω => FinDist.finMixture (P ω) K) t := by
  obtain ⟨t, ht⟩ := (K s).exists_pmf_pos
  refine ⟨t, fun ω hω => ?_⟩
  change 0 < (FinDist.finMixture (P ω) K).pmf t
  rw [FinDist.finMixture_pmf]
  exact (mul_pos (show 0 < (P ω).pmf s from hω) ht).trans_le
    (single_le_sum (f := fun j => (P ω).pmf j * (K j).pmf t)
      (fun j _ => mul_nonneg ((P ω).nonneg j) ((K j).nonneg t)) (mem_univ s))

/-- The informed authority can implement any grant that works after garbling. -/
theorem of_garbling (hD : ∀ A B : Set Ω, A ⊆ B → ∀ g, D B g → D A g)
    (K : S → FinDist T) (g : ℝ)
    (h : Guarantees D (fun ω => FinDist.finMixture (P ω) K) g) :
    Guarantees D P g := by
  intro s
  obtain ⟨t, ht⟩ := cell_subset P K s
  exact hD _ _ ht g (h t)

variable [Nonempty S]

/-- Exact common budget interval under report-contingent allocation. -/
theorem Schedule.interval (h : Schedule D P U a) (g : ℝ) :
    Guarantees D P g ↔ g ∈ Set.Icc (worst a) U := by
  constructor
  · intro hg
    obtain ⟨s⟩ := ‹Nonempty S›
    exact ⟨sup'_le _ _ fun j _ => (((h j).2 g).mp (hg j)).1, (((h s).2 g).mp (hg s)).2⟩
  · rintro ⟨hl, hu⟩ s
    exact ((h s).2 g).mpr ⟨(le_sup' a (mem_univ s)).trans hl, hu⟩

/-- The common minimum is disbursable. -/
theorem Schedule.least (h : Schedule D P U a) :
    IsLeast {g | Guarantees D P g} (worst a) :=
  ⟨(h.interval _).mpr ⟨le_rfl, sup'_le _ _ fun s _ => (h s).1⟩,
    fun g hg => ((h.interval g).mp hg).1⟩

variable [Nonempty T] {b : T → ℝ}

/-- Garbling cannot reduce the minimum guaranteed subsidy. -/
theorem worst_le_of_garbling (hD : ∀ A B : Set Ω, A ⊆ B → ∀ g, D B g → D A g)
    (K : S → FinDist T) (ha : Schedule D P U a)
    (hb : Schedule D (fun ω => FinDist.finMixture (P ω) K) U b) :
    worst a ≤ worst b :=
  ha.least.2 (of_garbling hD K _ hb.least.1)

/-- Strict savings require every new report to beat the old worst bill. -/
theorem strict_iff (a : S → ℝ) (b : T → ℝ) :
    worst a < worst b ↔ ∀ s, a s < worst b := by
  simp only [worst, sup'_lt_iff, mem_univ, forall_const]

/-- An equivalent strictness witness is a single old report for which no
allocation works at the new minimum. -/
theorem blocked_iff (ha : Schedule D P U a) {Q : Ω → FinDist T}
    (hb : Schedule D Q U b) :
    worst a < worst b ↔ ∃ t, ¬ D (cell Q t) (worst a) := by
  have hu := ((ha.interval _).mp ha.least.1).2
  have he : Guarantees D Q (worst a) ↔ worst b ≤ worst a := by
    rw [hb.interval, Set.mem_Icc, and_iff_left hu]
  rw [← not_le, ← he]
  exact not_forall

/-- A fee pays for itself exactly when there is an informed grant whose
total outlay, including the fee, fits the old minimum. -/
theorem fee_iff (ha : Schedule D P U a) {Q : Ω → FinDist T}
    (hb : Schedule D Q U b) (fee : ℝ) :
    (∃ g, Guarantees D P g ∧ ∀ z, Guarantees D Q z → g + fee ≤ z) ↔
      fee ≤ worst b - worst a := by
  constructor
  · rintro ⟨g, hg, h⟩
    have h₁ : worst a ≤ g := ha.least.2 hg
    linarith [h _ hb.least.1]
  · intro hf
    refine ⟨_, ha.least.1, fun z hz => ?_⟩
    exact le_trans (by linarith : worst a + fee ≤ worst b) (hb.least.2 hz)

namespace Growers

/-- Exactly one grower needs the full baseline unit. Each can receive at most one. -/
def covers (A : Set Bool) (g : ℝ) : Prop :=
  ∃ x : Bool → ℝ, (∑ i, x i) = 1 + g ∧ 0 ≤ g ∧
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i ∈ A, 1 ≤ x i

/-- Seeing the affected grower lets the authority target the baseline. -/
theorem precise : Schedule covers (fun i : Bool => FinDist.pure i) 1 (fun _ => 0) := by
  intro s
  refine ⟨zero_le_one, fun g => ?_⟩
  constructor
  · rintro ⟨x, hx, hg, hu, _⟩
    rw [Fintype.sum_bool] at hx
    exact ⟨hg, by linarith [(hu true).2, (hu false).2]⟩
  · rintro ⟨hl, hu⟩
    refine ⟨fun i => if i = s then 1 else g, ?_, hl, ?_, ?_⟩
    · cases s <;> simp [add_comm]
    · intro i
      by_cases h : i = s <;> simp [h, hl, hu]
    · intro i hi
      by_cases h : i = s
      · simp [h]
      · simp [cell, h] at hi

omit [Nonempty T] in
/-- Even a very accurate signal has the uninformed cost if every report
can occur in both states. -/
theorem noisy (Q : Bool → FinDist T) (hq : ∀ i t, 0 < (Q i).pmf t) :
    Schedule covers Q 1 (fun _ => 1) := by
  intro t
  refine ⟨le_rfl, fun g => ?_⟩
  constructor
  · rintro ⟨x, hx, _, hu, hd⟩
    rw [Fintype.sum_bool] at hx
    exact ⟨by linarith [hd true (hq true t), hd false (hq false t)],
      by linarith [(hu true).2, (hu false).2]⟩
  · rintro ⟨hl, hu⟩
    refine ⟨fun _ => 1, ?_, by linarith, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => le_rfl⟩
    rw [Fintype.sum_bool, le_antisymm hu hl]

-- Replacing any full-support forecast by perfect targeting pays up to one unit.
example (Q : Bool → FinDist T) (hq : ∀ i t, 0 < (Q i).pmf t) (fee : ℝ) :
    (∃ g, Guarantees covers (fun i : Bool => FinDist.pure i) g ∧
      ∀ z, Guarantees covers Q z → g + fee ≤ z) ↔ fee ≤ 1 := by
  rw [fee_iff precise (noisy Q hq)]
  simp [worst]

end Growers

end MathEconLib.Examples.ForecastFunding
