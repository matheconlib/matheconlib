/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Simultaneous monotone selections on a finite quantile grid

A common increasing curve must satisfy every pool member's band. Feasibility is
equivalent to comparing every lower endpoint with every later upper endpoint.
Prefix maxima and suffix minima attain the pointwise smallest and largest feasible
curves simultaneously. Uniform bands give a sharp deterministic approximation
threshold; no sampling or causal assumptions are asserted.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile

variable {P K : Type*} [Fintype P] [Nonempty P] [Fintype K] [LinearOrder K]

/-- One increasing curve satisfies all the supplied bands. -/
def IsBandSelection (L U : P → K → ℝ) (g : K → ℝ) : Prop :=
  Monotone g ∧ ∀ p k, L p k ≤ g k ∧ g k ≤ U p k

/-- Every lower endpoint lies below every later upper endpoint, across pools. -/
def BandsCompatible (L U : P → K → ℝ) : Prop :=
  ∀ i j, i ≤ j → ∀ p q, L p i ≤ U q j

/-- Pool-rank pairs weakly before the given rank. -/
def prefixCells (i : K) : Finset (P × K) :=
  Finset.univ.filter (fun a ↦ a.2 ≤ i)

/-- Pool-rank pairs weakly after the given rank. -/
def suffixCells (i : K) : Finset (P × K) :=
  Finset.univ.filter (fun a ↦ i ≤ a.2)

theorem prefix_nonempty (i : K) : (prefixCells (P := P) i).Nonempty := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨(p, i), by simp [prefixCells]⟩

theorem suffix_nonempty (i : K) : (suffixCells (P := P) i).Nonempty := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨(p, i), by simp [suffixCells]⟩

/-- The maximum lower endpoint over all pools and all ranks up to this rank. -/
noncomputable def lowerEnvelope (L : P → K → ℝ) (i : K) : ℝ :=
  (prefixCells i).sup' (prefix_nonempty i) (fun a ↦ L a.1 a.2)

/-- The minimum upper endpoint over all pools and all ranks from this rank. -/
noncomputable def upperEnvelope (U : P → K → ℝ) (i : K) : ℝ :=
  (suffixCells i).inf' (suffix_nonempty i) (fun a ↦ U a.1 a.2)

theorem le_lowerEnvelope (L : P → K → ℝ) (p : P) {j i : K} (h : j ≤ i) :
    L p j ≤ lowerEnvelope L i := by
  unfold lowerEnvelope
  exact Finset.le_sup' (fun a : P × K ↦ L a.1 a.2)
    (show (p, j) ∈ prefixCells i by simp [prefixCells, h])

theorem upperEnvelope_le (U : P → K → ℝ) (p : P) {i j : K} (h : i ≤ j) :
    upperEnvelope U i ≤ U p j := by
  unfold upperEnvelope
  exact Finset.inf'_le (fun a : P × K ↦ U a.1 a.2)
    (show (p, j) ∈ suffixCells i by simp [suffixCells, h])

theorem lowerEnvelope_mono (L : P → K → ℝ) : Monotone (lowerEnvelope L) := by
  intro i j hij
  apply Finset.sup'_le
  intro a ha
  exact le_lowerEnvelope L a.1 ((by simpa [prefixCells] using ha : a.2 ≤ i).trans hij)

theorem upperEnvelope_mono (U : P → K → ℝ) : Monotone (upperEnvelope U) := by
  intro i j hij
  apply Finset.le_inf'
  intro a ha
  exact upperEnvelope_le U a.1 (hij.trans (by simpa [suffixCells] using ha : j ≤ a.2))

theorem lowerEnvelope_isBandSelection {L U : P → K → ℝ}
    (h : BandsCompatible L U) : IsBandSelection L U (lowerEnvelope L) := by
  refine ⟨lowerEnvelope_mono L, fun p i ↦ ⟨le_lowerEnvelope L p le_rfl, ?_⟩⟩
  apply Finset.sup'_le
  intro a ha
  exact h a.2 i (by simpa [prefixCells] using ha) a.1 p

theorem upperEnvelope_isBandSelection {L U : P → K → ℝ}
    (h : BandsCompatible L U) : IsBandSelection L U (upperEnvelope U) := by
  refine ⟨upperEnvelope_mono U, fun p i ↦ ⟨?_, upperEnvelope_le U p le_rfl⟩⟩
  apply Finset.le_inf'
  intro a ha
  exact h i a.2 (by simpa [suffixCells] using ha) p a.1

/-- The two envelopes attain their bounds at all ranks in the same curve. -/
theorem bandSelection_bounds {L U : P → K → ℝ} {g : K → ℝ}
    (h : IsBandSelection L U g) (i : K) :
    lowerEnvelope L i ≤ g i ∧ g i ≤ upperEnvelope U i := by
  constructor
  · apply Finset.sup'_le
    intro a ha
    exact (h.2 a.1 a.2).1.trans (h.1 (by simpa [prefixCells] using ha))
  · apply Finset.le_inf'
    intro a ha
    exact (h.1 (by simpa [suffixCells] using ha)).trans (h.2 a.1 a.2).2

omit [Fintype P] [Fintype K] in
/-- Exact finite feasibility, including an empty grid. -/
theorem exists_bandSelection_iff [Finite P] [Finite K] (L U : P → K → ℝ) :
    (∃ g, IsBandSelection L U g) ↔ BandsCompatible L U := by
  let := Fintype.ofFinite P
  let := Fintype.ofFinite K
  constructor
  · rintro ⟨g, hg⟩ i j hij p q
    exact (hg.2 p i).1.trans ((hg.1 hij).trans (hg.2 q j).2)
  · intro h
    exact ⟨lowerEnvelope L, lowerEnvelope_isBandSelection h⟩

/-- A common monotone approximation with the same absolute tolerance everywhere. -/
def UniformSelection (F : P → K → ℝ) (ε : ℝ) (g : K → ℝ) : Prop :=
  Monotone g ∧ ∀ p k, |g k - F p k| ≤ ε

omit [Fintype P] [Nonempty P] [Fintype K] in
theorem uniformSelection_iff_bandSelection (F : P → K → ℝ) (ε : ℝ) (g : K → ℝ) :
    UniformSelection F ε g ↔
      IsBandSelection (fun p k ↦ F p k - ε) (fun p k ↦ F p k + ε) g := by
  unfold UniformSelection IsBandSelection
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro k
  rw [abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

omit [Fintype P] [Fintype K] in
/-- Inversions and disagreements across pools exhaust the feasibility restrictions. -/
theorem exists_uniformSelection_iff [Finite P] [Finite K] (F : P → K → ℝ) (ε : ℝ) :
    (∃ g, UniformSelection F ε g) ↔
      ∀ i j, i ≤ j → ∀ p q, F p i - F q j ≤ 2 * ε := by
  simp_rw [uniformSelection_iff_bandSelection]
  rw [exists_bandSelection_iff]
  unfold BandsCompatible
  constructor <;> intro h i j hij p q <;> have hh := h i j hij p q <;> linarith

section NonemptyGrid

variable [Nonempty K]

/-- Half the largest ordered disagreement, including zero self-disagreements. -/
noncomputable def sharpError (F : P → K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun a : P × K ↦ (lowerEnvelope F a.2 - F a.1 a.2) / 2)

theorem sharpError_le_iff (F : P → K → ℝ) (ε : ℝ) :
    sharpError F ≤ ε ↔ ∀ i j, i ≤ j → ∀ p q, F p i - F q j ≤ 2 * ε := by
  constructor
  · intro h i j hij p q
    have hu : (lowerEnvelope F j - F q j) / 2 ≤ sharpError F :=
      Finset.le_sup' (fun a : P × K ↦ (lowerEnvelope F a.2 - F a.1 a.2) / 2)
        (Finset.mem_univ (q, j))
    have hl := le_lowerEnvelope F p hij
    linarith
  · intro h
    apply Finset.sup'_le
    intro a _
    have hu : lowerEnvelope F a.2 ≤ F a.1 a.2 + 2 * ε := by
      apply Finset.sup'_le
      intro b hb
      have hh := h b.2 a.2 (by simpa [prefixCells] using hb) b.1 a.1
      linarith
    linarith

theorem sharpError_nonneg (F : P → K → ℝ) : 0 ≤ sharpError F := by
  obtain ⟨p⟩ := ‹Nonempty P›
  obtain ⟨k⟩ := ‹Nonempty K›
  have h := (sharpError_le_iff F (sharpError F)).mp le_rfl k k le_rfl p p
  linarith

/-- The sharp error is attained by the prefix envelope of the lower uniform bands. -/
theorem sharpError_attained (F : P → K → ℝ) :
    UniformSelection F (sharpError F)
      (lowerEnvelope (fun p k ↦ F p k - sharpError F)) := by
  apply (uniformSelection_iff_bandSelection _ _ _).mpr
  apply lowerEnvelope_isBandSelection
  intro i j hij p q
  have h := (sharpError_le_iff F (sharpError F)).mp le_rfl i j hij p q
  linarith

/-- The common minimax error is an attained minimum, rather than only an infimum. -/
theorem sharpError_isLeast (F : P → K → ℝ) :
    IsLeast {ε : ℝ | ∃ g, UniformSelection F ε g} (sharpError F) := by
  refine ⟨⟨_, sharpError_attained F⟩, ?_⟩
  intro ε hε
  exact (sharpError_le_iff F ε).mpr ((exists_uniformSelection_iff F ε).mp hε)

end NonemptyGrid

end MathEconLib.Examples.Econometrics.SyntheticDiD.Quantile
