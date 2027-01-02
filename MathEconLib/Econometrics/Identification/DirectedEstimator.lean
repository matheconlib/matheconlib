/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
public import Mathlib.Tactic.Linarith

/-!
# Identification under directed bounds on differences

The report at observation q may exceed that at alternative observation p by at
most c p q. On ordered data a zero cap on decreases imposes monotonicity, with
finite caps on increases as well. These comparisons concern alternative data,
without a time dimension.

For a cost proportional to distance between observable moments, the report is
Lipschitz. Evaluating it on estimated moments adds at most the Lipschitz constant
times the moment estimation error to the original error guarantee.
-/

@[expose] public section

namespace MathEconLib.Identification

variable {Model Obs : Type*} {M : Set Model} {O : Model → Obs} {T : Model → ℝ}
  {c : Obs → Obs → ℝ}

/-- A cross-model test for a single estimator subject to directed bounds on differences
and model-specific error tolerances. No symmetry or topology is required. -/
theorem exists_directed_estimator_iff (hc : ∀ p, c p p = 0)
    (ht : ∀ p q r, c p r ≤ c p q + c q r) (e : Model → ℝ) :
    (∃ f : Obs → ℝ, (∀ p q, f q - f p ≤ c p q) ∧
      ∀ x ∈ M, |f (O x) - T x| ≤ e x) ↔
      ∀ x ∈ M, ∀ y ∈ M, T y - T x ≤ e x + c (O x) (O y) + e y := by
  have h := Quiver.Complete.exists_mem_Icc_iff hc ht (fun x : M ↦ O x)
    (fun x ↦ T x - e x) (fun x ↦ T x + e x)
  constructor
  · rintro ⟨f, hf, he⟩ x hx y hy
    linarith [hf (O x) (O y), (abs_le.mp (he x hx)).2, (abs_le.mp (he y hy)).1]
  · intro hp
    obtain ⟨f, hf, he⟩ := h.mpr fun i j ↦ by
      linarith [hp i i.property j j.property]
    refine ⟨f, hf, fun x hx ↦ abs_le.mpr ?_⟩
    have hx' : f (O x) ∈ Set.Icc (T x - e x) (T x + e x) := he ⟨x, hx⟩
    constructor <;> linarith [hx'.1, hx'.2]

/-- With common tolerance B, compare every ordered pair of identified values.
The two values may come from different observations. -/
theorem exists_directed_estimator_iff_identifiedSet (hc : ∀ p, c p p = 0)
    (ht : ∀ p q r, c p r ≤ c p q + c q r) (B : ℝ) :
    (∃ f : Obs → ℝ, (∀ p q, f q - f p ≤ c p q) ∧
      ∀ x ∈ M, |f (O x) - T x| ≤ B) ↔
      ∀ p q, ∀ u ∈ identifiedSet M O T p, ∀ v ∈ identifiedSet M O T q,
        v - u ≤ c p q + 2 * B := by
  rw [exists_directed_estimator_iff (O := O) (T := T) hc ht (fun _ ↦ B)]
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
