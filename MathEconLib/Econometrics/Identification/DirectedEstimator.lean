/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Identification under directed adjustment bounds

An agency reports an estimate at every observation. Moving from p to q permits
an increase of at most c p q. The reverse move can have a different limit.
For example, on ordered data a zero allowance for downward moves imposes
monotonicity. Pairwise comparisons across observations suffice even if the
model class is infinite and some observations are infeasible.

The proof uses a directed version of the McShane extension formula.
-/

@[expose] public section

namespace MathEconLib.Identification

variable {Model Obs : Type*} {M : Set Model} {O : Model → Obs} {T : Model → ℝ}
  {c : Obs → Obs → ℝ}

/-- A cross-model test for a single estimator subject to directed adjustment bounds
and model-specific error tolerances. No symmetry or topology is required. -/
theorem exists_directed_estimator_iff (hM : M.Nonempty) (hc : ∀ p, c p p = 0)
    (ht : ∀ p q r, c p r ≤ c p q + c q r) (e : Model → ℝ) :
    (∃ f : Obs → ℝ, (∀ p q, f q - f p ≤ c p q) ∧
      ∀ x ∈ M, |f (O x) - T x| ≤ e x) ↔
      ∀ x ∈ M, ∀ y ∈ M, T y - T x ≤ e x + c (O x) (O y) + e y := by
  constructor
  · rintro ⟨f, hf, he⟩ x hx y hy
    linarith [hf (O x) (O y), (abs_le.mp (he x hx)).2, (abs_le.mp (he y hy)).1]
  · intro h
    let S (p : Obs) := {v : ℝ | ∃ y ∈ M, T y - e y - c p (O y) = v}
    obtain ⟨a, ha⟩ := hM
    have hn (p : Obs) : (S p).Nonempty := ⟨_, a, ha, rfl⟩
    have hb (p : Obs) : BddAbove (S p) := by
      refine ⟨T a + e a + c (O a) p, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      linarith [h a ha y hy, ht (O a) p (O y)]
    have hl (p : Obs) (y : Model) (hy : y ∈ M) :
        T y - e y - c p (O y) ≤ sSup (S p) :=
      le_csSup (hb p) ⟨y, hy, rfl⟩
    refine ⟨fun p ↦ sSup (S p), ?_, ?_⟩
    · intro p q
      apply sub_le_iff_le_add.mpr
      apply csSup_le (hn q)
      rintro _ ⟨y, hy, rfl⟩
      linarith [hl p y hy, ht p q (O y)]
    · intro x hx
      apply abs_le.mpr
      constructor
      · linarith [hl (O x) x hx, hc (O x)]
      · apply sub_le_iff_le_add.mpr
        apply csSup_le (hn (O x))
        rintro _ ⟨y, hy, rfl⟩
        linarith [h x hx y hy]

/-- With common tolerance B, compare every ordered pair of identified values.
The two values may come from different observations. -/
theorem exists_directed_estimator_iff_identifiedSet (hM : M.Nonempty) (hc : ∀ p, c p p = 0)
    (ht : ∀ p q r, c p r ≤ c p q + c q r) (B : ℝ) :
    (∃ f : Obs → ℝ, (∀ p q, f q - f p ≤ c p q) ∧
      ∀ x ∈ M, |f (O x) - T x| ≤ B) ↔
      ∀ p q, ∀ u ∈ identifiedSet M O T p, ∀ v ∈ identifiedSet M O T q,
        v - u ≤ c p q + 2 * B := by
  rw [exists_directed_estimator_iff (O := O) (T := T) hM hc ht (fun _ ↦ B)]
  constructor
  · intro h p q u hu v hv
    obtain ⟨x, hx, rfl, rfl⟩ := mem_identifiedSet.mp hu
    obtain ⟨y, hy, rfl, rfl⟩ := mem_identifiedSet.mp hv
    linarith [h x hx y hy]
  · intro h x hx y hy
    have hx' : T x ∈ identifiedSet M O T (O x) := mem_identifiedSet.mpr ⟨x, hx, rfl, rfl⟩
    have hy' : T y ∈ identifiedSet M O T (O y) := mem_identifiedSet.mpr ⟨y, hy, rfl, rfl⟩
    linarith [h _ _ _ hx' _ hy']

end MathEconLib.Identification
