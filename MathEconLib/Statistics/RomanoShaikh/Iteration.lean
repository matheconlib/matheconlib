/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Re-expanded CHT iteration: pathwise coverage

The recursion retains the re-expansion in the algorithm of Chernozhukov, Hong,
and Tamer (2007), p. 1258, [Estimation and Confidence Regions for Parameter Sets
in Econometric Models](https://doi.org/10.1111/j.1468-0262.2007.00794.x).
`T` is the already scaled criterion. These are deterministic coverage
reductions; no consistency or quantile-convergence assertion is made.
-/

@[expose] public section

noncomputable section

open Set

namespace MathEconLib.Statistics.RomanoShaikh.CHT

variable {Ω Θ : Type*}

/-- Initial cutoff followed by calibration on the re-expanded current region. -/
def cutoff (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ) (q κ c0 : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => c0
  | l + 1 => fun ω => c ω {θ | T ω θ ≤ max (cutoff T c q κ c0 l ω) (q ω) + κ ω}

/-- Raw report after update `l + 1`. -/
def rawRegion (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ) (q κ c0 : Ω → ℝ)
    (l : ℕ) (ω : Ω) : Set Θ :=
  {θ | T ω θ ≤ cutoff T c q κ c0 (l + 1) ω}

/-- Expanded region at stage `l`; stage zero is the initial pilot. -/
def expandedRegion (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ) (q κ c0 : Ω → ℝ)
    (l : ℕ) (ω : Ω) : Set Θ :=
  {θ | T ω θ ≤ max (cutoff T c q κ c0 l ω) (q ω) + κ ω}

/-- The first raw update is calibration on the expanded initial pilot. -/
lemma rawRegion_zero (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ) (q κ c0 : Ω → ℝ)
    (ω : Ω) :
    rawRegion T c q κ c0 0 ω =
      {θ | T ω θ ≤ c ω {θ | T ω θ ≤ max (c0 ω) (q ω) + κ ω}} := rfl

/-- Re-expansion contains the corresponding raw report for nonnegative slack. -/
lemma rawRegion_subset_expandedRegion (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (q κ c0 : Ω → ℝ) (l : ℕ) (ω : Ω) (hκ : 0 ≤ κ ω) :
    rawRegion T c q κ c0 l ω ⊆ expandedRegion T c q κ c0 (l + 1) ω := by
  intro θ hθ
  exact hθ.trans ((le_max_left _ _).trans (le_add_of_nonneg_right hκ))

/-- Initial coverage and coverage by the calibration on `I` preserve coverage at every update. -/
lemma iteration_covers (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ) (q κ c0 : Ω → ℝ)
    (I : Set Θ) (ω : Ω) (hκ : 0 ≤ κ ω)
    (hmono : ∀ S, I ⊆ S → c ω I ≤ c ω S)
    (hpilot : I ⊆ expandedRegion T c q κ c0 0 ω)
    (horacle : ∀ θ ∈ I, T ω θ ≤ c ω I) (l : ℕ) :
    I ⊆ rawRegion T c q κ c0 l ω ∧
      I ⊆ expandedRegion T c q κ c0 (l + 1) ω := by
  have hstep : ∀ k, I ⊆ expandedRegion T c q κ c0 k ω →
      I ⊆ rawRegion T c q κ c0 k ω := by
    intro k hk θ hθ
    exact (horacle θ hθ).trans (hmono _ hk)
  have hexp : ∀ k, I ⊆ expandedRegion T c q κ c0 k ω := by
    intro k
    induction k with
    | zero => exact hpilot
    | succ k ih =>
      exact (hstep k ih).trans (rawRegion_subset_expandedRegion T c q κ c0 k ω hκ)
  exact ⟨hstep l (hexp l), hexp (l + 1)⟩

/-- Failure of either report at a positive iteration reduces to pilot or oracle failure. -/
lemma iteration_failure_subset (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (q κ c0 : Ω → ℝ) (I : Set Θ) (hκ : ∀ ω, 0 ≤ κ ω)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) (l : ℕ) :
    {ω | ¬ I ⊆ rawRegion T c q κ c0 l ω ∨
      ¬ I ⊆ expandedRegion T c q κ c0 (l + 1) ω} ⊆
      {ω | ¬ I ⊆ expandedRegion T c q κ c0 0 ω} ∪
      {ω | ∃ θ ∈ I, c ω I < T ω θ} := by
  intro ω hω
  by_cases hp : I ⊆ expandedRegion T c q κ c0 0 ω
  · right
    by_contra ho
    have ho' : ∀ θ ∈ I, T ω θ ≤ c ω I := by
      intro θ hθ
      exact le_of_not_gt (fun ht => ho ⟨θ, hθ, ht⟩)
    have hg := iteration_covers T c q κ c0 I ω (hκ ω) (hmono ω) hp ho' l
    exact hω.elim (fun h => h hg.1) (fun h => h hg.2)
  · exact Or.inl hp

/-- The same two failure events control all positive iterations simultaneously. -/
lemma any_iteration_failure_subset (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (q κ c0 : Ω → ℝ) (I : Set Θ) (hκ : ∀ ω, 0 ≤ κ ω)
    (hmono : ∀ ω S, I ⊆ S → c ω I ≤ c ω S) :
    {ω | ∃ l, ¬ I ⊆ rawRegion T c q κ c0 l ω ∨
      ¬ I ⊆ expandedRegion T c q κ c0 (l + 1) ω} ⊆
      {ω | ¬ I ⊆ expandedRegion T c q κ c0 0 ω} ∪
      {ω | ∃ θ ∈ I, c ω I < T ω θ} := by
  rintro ω ⟨l, hl⟩
  exact iteration_failure_subset T c q κ c0 I hκ hmono l hl

/-- With zero slack and the infimum initialization, the pilot is exactly the
argmin set. This identity does not assert that the infimum is attained. -/
lemma initial_pilot_eq_argmin (T : Ω → Θ → ℝ) (c : Ω → Set Θ → ℝ)
    (q : Ω → ℝ) (ω : Ω) (hbd : BddBelow (Set.range (T ω)))
    (hq : q ω = sInf (Set.range (T ω))) :
    expandedRegion T c q (fun _ => 0) q 0 ω =
      {θ | ∀ θ', T ω θ ≤ T ω θ'} := by
  ext θ
  change (T ω θ ≤ max (q ω) (q ω) + 0) ↔ _
  simp only [max_self, add_zero, hq, mem_ofPred_eq]
  constructor
  · intro h θ'
    exact h.trans (csInf_le hbd (mem_range_self θ'))
  · intro h
    exact le_csInf ⟨T ω θ, mem_range_self θ⟩ (by rintro _ ⟨θ', rfl⟩; exact h θ')

end MathEconLib.Statistics.RomanoShaikh.CHT
