/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Identification
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Identification in a linear system

A compatible coefficient anchors the solution set. With unrestricted coefficients,
every direction in the observation kernel connects two feasible solutions. A target
can be identified even when the coefficient is not unique.

Adapted from Tetsuya Kaji's `Econometrics.Identification.LinearMoments`. The argument
uses only addition in the codomains and subtraction in the coefficient space.
-/

public section

namespace MathEconLib.Identification

variable {R B Y V : Type*} [Semiring R] [AddCommGroup B] [Module R B]
  [AddCommMonoid Y] [Module R Y] [AddCommMonoid V] [Module R V]

/-- In a solvable system with unrestricted coefficients a linear target is point
identified exactly when it vanishes on the kernel of the observation map. -/
theorem isPointIdentified_linear_iff (A : B →ₗ[R] Y) (L : B →ₗ[R] V) (p : Y)
    (hs : ∃ x, A x = p) :
    IsPointIdentified Set.univ A L p ↔ A.ker ≤ L.ker := by
  rw [isPointIdentified_iff]
  constructor
  · rintro ⟨x, _, hx, hu⟩ k hk
    have h : A (k + x) = p := by rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hx]
    have hL : L (k + x) = L x := hu _ (Set.mem_univ _) h
    rw [LinearMap.mem_ker]
    calc
      L k = L (k + x + -x) := by rw [add_assoc, add_neg_cancel, add_zero]
      _ = 0 := by rw [map_add, hL, ← map_add, add_neg_cancel, map_zero]
  · intro h
    obtain ⟨x, hx⟩ := hs
    refine ⟨x, Set.mem_univ _, hx, fun y _ hy => ?_⟩
    have hk : y - x ∈ A.ker := by
      rw [LinearMap.mem_ker, sub_eq_add_neg, map_add, hy, ← hx, ← map_add, add_neg_cancel,
        map_zero]
    calc
      L y = L ((y - x) + x) := by rw [sub_add_cancel]
      _ = L x := by rw [map_add, LinearMap.mem_ker.mp (h hk), zero_add]

end MathEconLib.Identification
