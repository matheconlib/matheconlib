/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Basic.Real.Basic

/-! Pathwise core of Romano–Shaikh (2010), Algorithm 2.1 and Theorem 2.1.
Index 0 below is the paper's S₁. No finiteness or termination is assumed.
Measure statements apply to arbitrary sets (outer-measure interpretation unless
measurability is established separately). Calibration is a separate premise. -/
@[expose] public section

namespace MathEconLib.Statistics.RomanoShaikh
open MeasureTheory
variable {Ω Θ V : Type*} [LinearOrder V]

/-- Recursive acceptance sets, with the initial set at index zero. -/
def stages (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (ω : Ω) : ℕ → Set Θ
  | 0 => initial ω
  | n + 1 => {θ | T ω θ ≤ c ω (stages T c initial ω n)}

/-- The weakest monotonicity needed is comparison with the true set. -/
theorem true_subset_stages (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (I : Set Θ) (ω : Ω)
    (hmono : ∀ S, I ⊆ S → c ω I ≤ c ω S)
    (hinit : I ⊆ initial ω) (hgood : ∀ θ ∈ I, T ω θ ≤ c ω I) :
    ∀ n, I ⊆ stages T c initial ω n := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    intro θ hθ
    exact (hgood θ hθ).trans (hmono _ ih)

/-- Any false rejection at any finite stage implies an initial miss or a
true-set critical-value exceedance. Includes stage zero. -/
theorem error_subset (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (I : Set Θ)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) :
    {ω | ∃ n θ, θ ∈ I ∧ θ ∉ stages T c initial ω n} ⊆
      {ω | ¬ I ⊆ initial ω} ∪ {ω | ∃ θ ∈ I, c ω I < T ω θ} := by
  intro ω h
  by_cases hi : I ⊆ initial ω
  · right
    by_contra hn
    have hg : ∀ θ ∈ I, T ω θ ≤ c ω I := by
      intro θ hθ
      exact le_of_not_gt (fun ht => hn ⟨θ, hθ, ht⟩)
    obtain ⟨n, θ, hθ, hout⟩ := h
    exact hout (true_subset_stages T c initial I ω (hmono ω) hi hg n hθ)
  · exact Or.inl hi

theorem error_subset_univ (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (I : Set Θ) (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) :
    {ω | ∃ n θ, θ ∈ I ∧ θ ∉ stages T c (fun _ => Set.univ) ω n} ⊆
      {ω | ∃ θ ∈ I, c ω I < T ω θ} := by
  intro ω h
  rcases error_subset T c (fun _ => Set.univ) I hmono h with hi | he
  · exact (hi (Set.subset_univ I)).elim
  · exact he


theorem measure_error_le [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → Θ → V) (c : Ω → Set Θ → V) (I : Set Θ)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) :
    μ {ω | ∃ n θ, θ ∈ I ∧ θ ∉ stages T c (fun _ => Set.univ) ω n} ≤
      μ {ω | ∃ θ ∈ I, c ω I < T ω θ} :=
  measure_mono (error_subset_univ T c I hmono)

theorem measure_error_le_initial [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → Θ → V) (c : Ω → Set Θ → V) (initial : Ω → Set Θ)
    (I : Set Θ) (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) :
    μ {ω | ∃ n θ, θ ∈ I ∧ θ ∉ stages T c initial ω n} ≤
      μ {ω | ¬ I ⊆ initial ω} + μ {ω | ∃ θ ∈ I, c ω I < T ω θ} :=
  (measure_mono (error_subset T c initial I hmono)).trans (measure_union_le _ _)


/-- The region retaining precisely the parameters accepted at every finite stage.
No finite termination is required. -/
def finalRegion (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (ω : Ω) : Set Θ :=
  ⋂ n, stages T c initial ω n

theorem mem_finalRegion_iff (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (ω : Ω) (θ : Θ) :
    θ ∈ finalRegion T c initial ω ↔ ∀ n, θ ∈ stages T c initial ω n :=
  Set.mem_iInter

/-- Exact identification of intersection failure with a finite-stage rejection. -/
theorem finalRegion_error_eq (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (I : Set Θ) :
    {ω | ¬ I ⊆ finalRegion T c initial ω} =
      {ω | ∃ n θ, θ ∈ I ∧ θ ∉ stages T c initial ω n} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.subset_def, finalRegion, Set.mem_iInter]
  constructor
  · intro h
    push Not at h
    obtain ⟨θ, hθ, n, hn⟩ := h
    exact ⟨n, θ, hθ, hn⟩
  · rintro ⟨n, θ, hθ, hn⟩ h
    exact hn (h θ hθ n)

theorem true_subset_finalRegion (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (I : Set Θ) (ω : Ω)
    (hmono : ∀ S, I ⊆ S → c ω I ≤ c ω S)
    (hinit : I ⊆ initial ω) (hgood : ∀ θ ∈ I, T ω θ ≤ c ω I) :
    I ⊆ finalRegion T c initial ω := by
  intro θ hθ
  exact Set.mem_iInter.mpr (fun n => true_subset_stages T c initial I ω hmono hinit hgood n hθ)

theorem measure_finalRegion_error_le_initial [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → Θ → V) (c : Ω → Set Θ → V) (initial : Ω → Set Θ)
    (I : Set Θ) (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) :
    μ {ω | ¬ I ⊆ finalRegion T c initial ω} ≤
      μ {ω | ¬ I ⊆ initial ω} + μ {ω | ∃ θ ∈ I, c ω I < T ω θ} := by
  rw [finalRegion_error_eq]
  exact measure_error_le_initial μ T c initial I hmono

theorem measure_finalRegion_error_le [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → Θ → V) (c : Ω → Set Θ → V) (I : Set Θ)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) :
    μ {ω | ¬ I ⊆ finalRegion T c (fun _ => Set.univ) ω} ≤
      μ {ω | ∃ θ ∈ I, c ω I < T ω θ} := by
  rw [finalRegion_error_eq]
  exact measure_error_le μ T c I hmono

/-- Global monotonicity includes the empty-set convention. -/
theorem stages_nested_univ (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (ω : Ω) (hmono : Monotone (c ω)) :
    ∀ n, stages T c (fun _ => Set.univ) ω (n + 1) ⊆
      stages T c (fun _ => Set.univ) ω n := by
  intro n
  induction n with
  | zero => exact Set.subset_univ _
  | succ n ih =>
    intro θ hθ
    exact hθ.trans (hmono ih)

/-- Once an update is unchanged, every later update is unchanged. -/
theorem stages_eq_of_stop (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (ω : Ω) (n : ℕ)
    (hstop : stages T c initial ω (n + 1) = stages T c initial ω n) :
    ∀ k, stages T c initial ω (n + k) = stages T c initial ω n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change {θ | T ω θ ≤ c ω (stages T c initial ω (n + k))} = _
    rw [ih]
    exact hstop

/-- The intersection agrees with the reported region at finite stopping,
provided the stages are nested. -/
theorem finalRegion_eq_of_stop (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (ω : Ω) (n : ℕ)
    (hnest : ∀ k, stages T c initial ω (k + 1) ⊆ stages T c initial ω k)
    (hstop : stages T c initial ω (n + 1) = stages T c initial ω n) :
    finalRegion T c initial ω = stages T c initial ω n := by
  apply Set.Subset.antisymm
  · exact Set.iInter_subset _ n
  · intro θ hθ
    apply Set.mem_iInter.mpr
    intro k
    by_cases hkn : k ≤ n
    · exact (antitone_nat_of_succ_le hnest hkn) hθ
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hkn)
      rw [stages_eq_of_stop T c initial ω n hstop j]
      exact hθ

/-- Arbitrary image projections preserve simultaneous inclusion. -/
theorem image_true_subset_finalRegion {Ξ : Type*} (f : Θ → Ξ)
    (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (initial : Ω → Set Θ) (I : Set Θ) (ω : Ω)
    (hmono : ∀ S, I ⊆ S → c ω I ≤ c ω S)
    (hinit : I ⊆ initial ω) (hgood : ∀ θ ∈ I, T ω θ ≤ c ω I) :
    f '' I ⊆ f '' finalRegion T c initial ω :=
  Set.image_mono (true_subset_finalRegion T c initial I ω hmono hinit hgood)

/-- Optional extension: nonnegative, stage-dependent enlargement of each
critical value. This is separate from Algorithm 2.1 itself. -/
def expandedStages (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (expansion : Ω → ℕ → ℝ) (initial : Ω → Set Θ) (ω : Ω) : ℕ → Set Θ
  | 0 => initial ω
  | n + 1 => {θ | T ω θ ≤ c ω (expandedStages T c expansion initial ω n) + expansion ω n}

theorem true_subset_expandedStages (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (expansion : Ω → ℕ → ℝ) (initial : Ω → Set Θ) (I : Set Θ) (ω : Ω)
    (hmono : ∀ S, I ⊆ S → c ω I ≤ c ω S)
    (hexpansion : ∀ n, 0 ≤ expansion ω n)
    (hinit : I ⊆ initial ω) (hgood : ∀ θ ∈ I, T ω θ ≤ c ω I) :
    ∀ n, I ⊆ expandedStages T c expansion initial ω n := by
  intro n
  induction n with
  | zero => exact hinit
  | succ n ih =>
    intro θ hθ
    exact (hgood θ hθ).trans ((hmono _ ih).trans (le_add_of_nonneg_right (hexpansion n)))

/-- Parameters retained at every stage when the cutoff includes extra slack. -/
def expandedFinalRegion (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (expansion : Ω → ℕ → ℝ) (initial : Ω → Set Θ) (ω : Ω) : Set Θ :=
  ⋂ n, expandedStages T c expansion initial ω n

theorem expanded_error_subset (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (expansion : Ω → ℕ → ℝ) (initial : Ω → Set Θ) (I : Set Θ)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S)
    (hexpansion : ∀ ω n, 0 ≤ expansion ω n) :
    {ω | ¬ I ⊆ expandedFinalRegion T c expansion initial ω} ⊆
      {ω | ¬ I ⊆ initial ω} ∪ {ω | ∃ θ ∈ I, c ω I < T ω θ} := by
  intro ω h
  by_cases hi : I ⊆ initial ω
  · right
    by_contra hn
    have hg : ∀ θ ∈ I, T ω θ ≤ c ω I := by
      intro θ hθ
      exact le_of_not_gt (fun ht => hn ⟨θ, hθ, ht⟩)
    apply h
    intro θ hθ
    exact Set.mem_iInter.mpr (fun n =>
      true_subset_expandedStages T c expansion initial I ω (hmono ω) (hexpansion ω) hi hg n hθ)
  · exact Or.inl hi

theorem measure_expandedFinalRegion_error_le_initial [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ) (expansion : Ω → ℕ → ℝ)
    (initial : Ω → Set Θ) (I : Set Θ)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S)
    (hexpansion : ∀ ω n, 0 ≤ expansion ω n) :
    μ {ω | ¬ I ⊆ expandedFinalRegion T c expansion initial ω} ≤
      μ {ω | ¬ I ⊆ initial ω} + μ {ω | ∃ θ ∈ I, c ω I < T ω θ} :=
  (measure_mono (expanded_error_subset T c expansion initial I hmono hexpansion)).trans
    (measure_union_le _ _)

/-- Under nested updates, the paper's acceptance condition is a fixed point. -/
theorem finalRegion_eq_of_accept_all_univ (T : Ω → Θ → V)
    (c : Ω → Set Θ → V) (ω : Ω) (n : ℕ) (hmono : Monotone (c ω))
    (haccept : ∀ θ ∈ stages T c (fun _ => Set.univ) ω n,
      T ω θ ≤ c ω (stages T c (fun _ => Set.univ) ω n)) :
    finalRegion T c (fun _ => Set.univ) ω = stages T c (fun _ => Set.univ) ω n := by
  apply finalRegion_eq_of_stop T c (fun _ => Set.univ) ω n
    (stages_nested_univ T c ω hmono)
  exact Set.Subset.antisymm (stages_nested_univ T c ω hmono n) haccept

/-- Zero enlargement recovers the ordinary recurrence, including a pilot's
single update at stage one. -/
theorem expandedStages_zero (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (initial : Ω → Set Θ) (ω : Ω) :
    ∀ n, expandedStages T c (fun _ _ => 0) initial ω n = stages T c initial ω n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [expandedStages, stages, ih, add_zero]

/-- A calibrated true-set test and a pilot miss bound yield their sum as an
outer-probability error bound. Calibration and pilot validity remain premises. -/
theorem measure_expandedFinalRegion_error_le_of_bounds [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (expansion : Ω → ℕ → ℝ) (initial : Ω → Set Θ) (I : Set Θ)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S)
    (hexpansion : ∀ ω n, 0 ≤ expansion ω n)
    (α δ : ENNReal) (hpilot : μ {ω | ¬ I ⊆ initial ω} ≤ δ)
    (hcalibration : μ {ω | ∃ θ ∈ I, c ω I < T ω θ} ≤ α) :
    μ {ω | ¬ I ⊆ expandedFinalRegion T c expansion initial ω} ≤ δ + α :=
  (measure_expandedFinalRegion_error_le_initial μ T c expansion initial I hmono hexpansion).trans
    (add_le_add hpilot hcalibration)

/-- Projection requires no measurability when bounds are interpreted as outer
measure. It cannot increase the event of failure to cover the true set. -/
theorem measure_image_error_le [MeasurableSpace Ω] {Ξ : Type*}
    (μ : Measure Ω) (f : Θ → Ξ) (region : Ω → Set Θ) (I : Set Θ) :
    μ {ω | ¬ f '' I ⊆ f '' region ω} ≤ μ {ω | ¬ I ⊆ region ω} := by
  apply measure_mono
  intro ω h hi
  exact h (Set.image_mono hi)

end MathEconLib.Statistics.RomanoShaikh
