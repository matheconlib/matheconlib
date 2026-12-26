/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Identification
public import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-!
# Identification in a linear system

A compatible coefficient anchors the solution set. With unrestricted coefficients,
every direction in the observation kernel connects two feasible solutions. A target
can be identified even when the coefficient is not unique.

The kernel criterion says whether a target is identified. A linear map `q` with
`q ∘ₗ A = L` also says how to compute it: the target is `q p`. Such a `q` need not be
unique, because its values off the range of `A` are free. Over a division ring, when the
system is solvable and the coefficients are unrestricted, it exists exactly when the target is
identified. Both conditions matter. With restricted coefficients, a target can be identified
although no such `q` exists. With an infeasible observation, `q` can exist although the
identified set is empty. The equivalence is algebraic. It does not say that `q` is continuous,
or that the target can be estimated at a given rate.

The last two results give the exact error of the augmented evaluation `L h + q (A h₀ - A h)`,
which starts from a candidate coefficient `h` and corrects it with a candidate `q`.

The kernel criterion is adapted from Tetsuya Kaji's
`Econometrics.Identification.LinearMoments`. Its argument uses only addition in the
codomains and subtraction in the coefficient space.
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

/-- If the target factors through the observation map, every feasible observation determines it
by the same formula. The coefficients may be restricted to any set `M`. -/
theorem identifiedSet_eq_singleton_of_comp_eq {A : B →ₗ[R] Y} {L : B →ₗ[R] V} {q : Y →ₗ[R] V}
    (hq : q ∘ₗ A = L) {M : Set B} {p : Y} (hs : ∃ x ∈ M, A x = p) :
    identifiedSet M A L p = {q p} := by
  obtain ⟨x, hxM, hx⟩ := hs
  ext t
  rw [mem_identifiedSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, _, hy, rfl⟩
    rw [← hq, LinearMap.comp_apply, hy]
  · rintro rfl
    exact ⟨x, hxM, hx, by rw [← hq, LinearMap.comp_apply, hx]⟩

section DivisionRing

variable {K B Y V : Type*} [DivisionRing K] [AddCommGroup B] [Module K B]
  [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]

/-- In a solvable system with unrestricted coefficients over a division ring, a linear target is
point identified exactly when it is a linear function of the observation. For scalar targets over
a field, the algebraic content is Mathlib's `LinearMap.range_dualMap_eq_dualAnnihilator_ker`. -/
theorem isPointIdentified_linear_iff_exists_comp_eq (A : B →ₗ[K] Y) (L : B →ₗ[K] V) (p : Y)
    (hs : ∃ x, A x = p) :
    IsPointIdentified Set.univ A L p ↔ ∃ q : Y →ₗ[K] V, q ∘ₗ A = L := by
  rw [isPointIdentified_linear_iff A L p hs]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
    obtain ⟨q, hq⟩ := (L ∘ₗ s).exists_extend
    refine ⟨q, LinearMap.ext fun x => ?_⟩
    have hx : A (s (A.rangeRestrict x)) = A x :=
      congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict x))
    have hk : s (A.rangeRestrict x) - x ∈ A.ker := by
      rw [LinearMap.mem_ker, map_sub, hx, sub_self]
    calc
      q (A x) = L (s (A.rangeRestrict x)) := LinearMap.congr_fun hq (A.rangeRestrict x)
      _ = L x := by rw [← sub_eq_zero, ← map_sub, LinearMap.mem_ker.mp (h hk)]
  · rintro ⟨q, rfl⟩ x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

end DivisionRing

section Augmented

variable {R B Y V : Type*} [Ring R] [AddCommGroup B] [Module R B]
  [AddCommGroup Y] [Module R Y] [AddCommGroup V] [Module R V]

/-- The exact error of the augmented evaluation at a candidate `h`, for any `q`. No identification
is assumed: the error is the part of the target that `q` misses, applied to the error in `h`. -/
theorem augmented_sub_eq (A : B →ₗ[R] Y) (L : B →ₗ[R] V) (q : Y →ₗ[R] V) (h₀ h : B) :
    L h + q (A h₀ - A h) - L h₀ = (L - q ∘ₗ A) (h - h₀) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  abel

/-- When some `q₀` represents the target, the error of the augmented evaluation is a product of the
error in `q` and the error in `h`. It vanishes if either candidate is correct. -/
theorem augmented_sub_eq_of_comp_eq {A : B →ₗ[R] Y} {L : B →ₗ[R] V} {q₀ : Y →ₗ[R] V}
    (hq₀ : q₀ ∘ₗ A = L) (q : Y →ₗ[R] V) (h₀ h : B) :
    L h + q (A h₀ - A h) - L h₀ = (q₀ - q) (A (h - h₀)) := by
  rw [augmented_sub_eq, ← hq₀]
  rfl

end Augmented

end MathEconLib.Identification
