/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Econometrics.Identification.Linear

/-! # The linear identification criterion through its public import -/

-- This module contains only a signature test.
set_option linter.privateModule false

open MathEconLib.Identification

variable {R B Y V : Type*} [Semiring R] [AddCommGroup B] [Module R B]
  [AddCommMonoid Y] [Module R Y] [AddCommMonoid V] [Module R V]

example (A : B →ₗ[R] Y) (L : B →ₗ[R] V) (p : Y) (hs : ∃ x, A x = p) :
    IsPointIdentified Set.univ A L p ↔ A.ker ≤ L.ker :=
  isPointIdentified_linear_iff A L p hs

example {q : Y →ₗ[R] V} {A : B →ₗ[R] Y} {L : B →ₗ[R] V} (hq : q ∘ₗ A = L) {M : Set B} {p : Y}
    (hs : ∃ x ∈ M, A x = p) : identifiedSet M A L p = {q p} :=
  identifiedSet_eq_singleton_of_comp_eq hq hs

section DivisionRing

variable {K B Y V : Type*} [DivisionRing K] [AddCommGroup B] [Module K B]
  [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]

example (A : B →ₗ[K] Y) (L : B →ₗ[K] V) (p : Y) (hs : ∃ x, A x = p) :
    IsPointIdentified Set.univ A L p ↔ ∃ q : Y →ₗ[K] V, q ∘ₗ A = L :=
  isPointIdentified_linear_iff_exists_comp_eq A L p hs

end DivisionRing

section Ring

variable {R B Y V : Type*} [Ring R] [AddCommGroup B] [Module R B]
  [AddCommGroup Y] [Module R Y] [AddCommGroup V] [Module R V]

example (A : B →ₗ[R] Y) (L : B →ₗ[R] V) (q : Y →ₗ[R] V) (h₀ h : B) :
    L h + q (A h₀ - A h) - L h₀ = (L - q ∘ₗ A) (h - h₀) :=
  augmented_sub_eq A L q h₀ h

example {A : B →ₗ[R] Y} {L : B →ₗ[R] V} {q₀ : Y →ₗ[R] V} (hq₀ : q₀ ∘ₗ A = L)
    (q : Y →ₗ[R] V) (h₀ h : B) :
    L h + q (A h₀ - A h) - L h₀ = (q₀ - q) (A (h - h₀)) :=
  augmented_sub_eq_of_comp_eq hq₀ q h₀ h

end Ring

/-- Over the integers the kernels agree for `A = 2` and `L = 1`, but no integer map represents the
target. The division ring in the criterion cannot be dropped. -/
example : ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ).ker ≤ (LinearMap.id : ℤ →ₗ[ℤ] ℤ).ker ∧
    ¬ ∃ q : ℤ →ₗ[ℤ] ℤ, q ∘ₗ ((2 : ℤ) • LinearMap.id) = LinearMap.id := by
  constructor
  · intro x hx
    simpa using hx
  · rintro ⟨q, hq⟩
    have h : q ((2 : ℤ) • 1) = 1 := LinearMap.congr_fun hq 1
    rw [map_smul, smul_eq_mul] at h
    omega
