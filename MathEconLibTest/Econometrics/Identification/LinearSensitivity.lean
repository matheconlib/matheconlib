/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

import MathEconLib.Econometrics.Identification.LinearSensitivity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Sharp linear sensitivity sets through their public import -/

-- This module contains only signature and regression tests.
set_option linter.privateModule false

open MathEconLib.Identification Set Matrix

variable {B Y : Type*} [AddCommGroup B] [Module ℝ B]

example [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [T2Space Y] (A : B →ₗ[ℝ] Y)
    [FiniteDimensional ℝ A.range] (L : B →ₗ[ℝ] ℝ) {E : Set Y} (hE : IsCompact E)
    (hc : Convex ℝ E) (p : Y) (hs : ∃ b, p - A b ∈ E) (t : ℝ) :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p ↔
      ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = L b) → q p - t ∈ q '' E :=
  mem_identifiedSet_add_error_iff hE hc hs

example [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [T2Space Y] (A : B →ₗ[ℝ] Y)
    [FiniteDimensional ℝ A.range] (L : B →ₗ[ℝ] ℝ) {E : Set Y} (hE : IsCompact E)
    (hc : Convex ℝ E) (p : Y) (t : ℝ) :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p ↔
      (∀ q : StrongDual ℝ Y, (∀ b, q (A b) = 0) → q p ∈ q '' E) ∧
        ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = L b) → q p - t ∈ q '' E :=
  mem_identifiedSet_add_error_iff_and hE hc

-- Only the range of `A` is finite-dimensional here, not the observation space.
example {V : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [T2Space Y] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] (A : B →ₗ[ℝ] Y) [FiniteDimensional ℝ A.range]
    (L : B →ₗ[ℝ] V) {E : Set Y} (hE : IsCompact E) (hc : Convex ℝ E) (p : Y) (t : V) :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × Y => A m.1 + m.2) (fun m => L m.1) p ↔
      ∀ (q : StrongDual ℝ Y) (g : StrongDual ℝ V), (∀ b, q (A b) = g (L b)) →
        q p - g t ∈ q '' E :=
  mem_identifiedSet_add_error_iff_forall_dual hE hc

example [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y] [T2Space Y] (A : B →ₗ[ℝ] Y)
    [FiniteDimensional ℝ A.range] {E : Set Y} (hE : IsCompact E) (hc : Convex ℝ E) (p : Y) :
    (∃ b, p - A b ∈ E) ↔ ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = 0) → q p ∈ q '' E :=
  exists_sub_mem_iff_forall_dual hE hc

example [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (A : B →ₗ[ℝ] Y)
    (L : B →ₗ[ℝ] ℝ) (p : Y) (r t : ℝ) (hs : ∃ b, ‖p - A b‖ ≤ r) :
    t ∈ identifiedSet {m : B × Y | ‖m.2‖ ≤ r} (fun m => A m.1 + m.2) (fun m => L m.1) p ↔
      ∀ q : StrongDual ℝ Y, (∀ b, q (A b) = L b) → |q p - t| ≤ ‖q‖ * r :=
  mem_identifiedSet_norm_iff hs

example {ι : Type*} [Fintype ι] (A : B →ₗ[ℝ] ι → ℝ) (L : B →ₗ[ℝ] ℝ) (p r : ι → ℝ) (t : ℝ)
    (hs : ∃ b, ∀ i, |p i - A b i| ≤ r i) :
    t ∈ identifiedSet {m : B × (ι → ℝ) | ∀ i, |m.2 i| ≤ r i} (fun m => A m.1 + m.2)
        (fun m => L m.1) p ↔
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = L b) → |w ⬝ᵥ p - t| ≤ ∑ i, |w i| * r i :=
  mem_identifiedSet_box_iff hs

/-- Several targets at once, for a finite vector of moments. -/
example {ι κ : Type*} [Finite ι] [Finite κ] (A : B →ₗ[ℝ] ι → ℝ) (L : B →ₗ[ℝ] κ → ℝ)
    {E : Set (ι → ℝ)} (hE : IsCompact E) (hc : Convex ℝ E) (p : ι → ℝ) (t : κ → ℝ) :
    t ∈ identifiedSet (univ ×ˢ E) (fun m : B × (ι → ℝ) => A m.1 + m.2) (fun m => L m.1) p ↔
      ∀ (q : StrongDual ℝ (ι → ℝ)) (g : StrongDual ℝ (κ → ℝ)), (∀ b, q (A b) = g (L b)) →
        q p - g t ∈ q '' E :=
  mem_identifiedSet_add_error_iff_forall_dual hE hc

/-- A Euclidean bound on the moment errors. -/
example {n : ℕ} (A : B →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (L : B →ₗ[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (r t : ℝ) (hs : ∃ b, ‖p - A b‖ ≤ r) :
    t ∈ identifiedSet {m : B × EuclideanSpace ℝ (Fin n) | ‖m.2‖ ≤ r} (fun m => A m.1 + m.2)
        (fun m => L m.1) p ↔
      ∀ q : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), (∀ b, q (A b) = L b) →
        |q p - t| ≤ ‖q‖ * r :=
  mem_identifiedSet_norm_iff hs

/-- Whether some coefficient fits within a separate bound on each moment. -/
example {ι : Type*} [Fintype ι] (A : B →ₗ[ℝ] ι → ℝ) (p r : ι → ℝ) (hr : 0 ≤ r) :
    (∃ b, ∀ i, |p i - A b i| ≤ r i) ↔
      ∀ w : ι → ℝ, (∀ b, w ⬝ᵥ A b = 0) → |w ⬝ᵥ p| ≤ ∑ i, |w i| * r i :=
  exists_abs_sub_le_iff_forall_dotProduct hr

/-- Two measurements of one coefficient. -/
def twice : ℝ →ₗ[ℝ] Fin 2 → ℝ := LinearMap.pi fun _ => .id

/-- If the second measurement is exact, the target is known, although weights on the first
measurement give an interval of length 2. -/
example : identifiedSet {m : ℝ × (Fin 2 → ℝ) | ∀ i, |m.2 i| ≤ ![1, 0] i}
      (fun m => twice m.1 + m.2) (fun m => (LinearMap.id : ℝ →ₗ[ℝ] ℝ) m.1) 0 = {0} ∧
    ∑ i, |![(1 : ℝ), 0] i| * ![(1 : ℝ), 0] i = 1 := by
  constructor
  · ext t
    rw [mem_identifiedSet_box_iff ⟨0, fun i => by fin_cases i <;> simp [twice]⟩, mem_singleton_iff]
    constructor
    · intro h
      simpa using h ![0, 1] fun b => by simp [twice, dotProduct]
    · rintro rfl w -
      simp
  · simp

/-- An error that is known to be nonnegative and at most 1 gives a one-sided interval. -/
example : identifiedSet (univ ×ˢ Icc (0 : ℝ) 1) (fun m : ℝ × ℝ => (LinearMap.id : ℝ →ₗ[ℝ] ℝ) m.1 +
      m.2) (fun m => (LinearMap.id : ℝ →ₗ[ℝ] ℝ) m.1) 3 = Icc 2 3 := by
  ext t
  rw [mem_identifiedSet_add_error_iff isCompact_Icc (convex_Icc 0 1) ⟨3, by simp⟩]
  constructor
  · intro h
    obtain ⟨e, ⟨he₀, he₁⟩, he⟩ := h (.id ℝ ℝ) fun _ => rfl
    change e = 3 - t at he
    constructor <;> linarith
  · rintro ⟨h₀, h₁⟩ q hq
    have hq (x : ℝ) : q x = x := hq x
    exact ⟨3 - t, ⟨by linarith, by linarith⟩, by rw [hq, hq]⟩

/-- The scalar formula needs a compatible observation. Here no coefficient fits, and no weights
represent the target, so the condition over weights holds for every value. -/
example : identifiedSet (univ ×ˢ {(0 : ℝ)}) (fun m : ℝ × ℝ => (0 : ℝ →ₗ[ℝ] ℝ) m.1 + m.2)
      (fun m => (LinearMap.id : ℝ →ₗ[ℝ] ℝ) m.1) 1 = ∅ ∧
    ∀ t : ℝ, ∀ q : StrongDual ℝ ℝ, (∀ b, q ((0 : ℝ →ₗ[ℝ] ℝ) b) = (LinearMap.id : ℝ →ₗ[ℝ] ℝ) b) →
      q 1 - t ∈ q '' {(0 : ℝ)} := by
  constructor
  · refine eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨b, hb, -⟩ := mem_identifiedSet_add_error.mp ht
    simp at hb
  · intro t q hq
    have := hq 1
    simp at this

/-- A joint target can have a strictly smaller identified set than the product of its marginal sets.
A common error `u` with `|u| ≤ 1` affects both moments. Each coordinate ranges over `[-1, 1]`, but
`(1, -1)` is not attained. -/
example :
    let E : Set (Fin 2 → ℝ) := (fun u _ => u) '' Icc (-1) 1
    let S : Set (Fin 2 → ℝ) := identifiedSet (univ ×ˢ E)
      (fun m : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (LinearMap.id : _ →ₗ[ℝ] _) m.1 + m.2)
      (fun m => (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] _) m.1) 0
    (∀ i, (fun t => t i) '' S = Icc (-1) 1) ∧ ![1, -1] ∉ S := by
  intro E S
  have hS (t : Fin 2 → ℝ) : t ∈ S ↔ -t ∈ E := by
    rw [mem_identifiedSet_add_error]
    simp
  constructor
  · intro i
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, ⟨h₀, h₁⟩, hu⟩ := (hS t).mp ht
      have hi : u = -t i := congrFun hu i
      constructor <;> dsimp only <;> linarith
    · rintro ⟨h₀, h₁⟩
      exact ⟨fun _ => x, (hS _).mpr ⟨-x, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  · -- The difference of the moments and the difference of the target detect this.
    intro h
    have hE : IsCompact E := isCompact_Icc.image (by fun_prop)
    have hc : Convex ℝ E :=
      (convex_Icc (-1) 1).linear_image (LinearMap.pi fun _ => LinearMap.id)
    let g : StrongDual ℝ (Fin 2 → ℝ) := .proj 0 - .proj 1
    obtain ⟨_, ⟨u, -, rfl⟩, hu⟩ :=
      (mem_identifiedSet_add_error_iff_forall_dual hE hc).mp h g g fun _ => rfl
    norm_num [g] at hu

/-- Two exact measurements that disagree fit no coefficient. The difference of the moments shows
this. -/
example : ¬ ∃ b, ![0, 1] - twice b ∈ ({0} : Set (Fin 2 → ℝ)) := by
  rw [exists_sub_mem_iff_forall_dual isCompact_singleton (convex_singleton 0)]
  intro h
  have := h (.proj 0 - .proj 1) fun b => by simp [twice]
  norm_num at this

/-- No coefficient fits the same two measurements exactly, but `1 / 2` fits them with errors of at
most `1 / 2`. The set is then a nonempty compact interval, as the general result says. -/
example : ∃ l u, l ≤ u ∧ identifiedSet
    (univ ×ˢ Icc (fun _ => -(1 / 2) : Fin 2 → ℝ) (fun _ => 1 / 2))
    (fun m : ℝ × (Fin 2 → ℝ) => twice m.1 + m.2) (fun m => (LinearMap.id : ℝ →ₗ[ℝ] ℝ) m.1)
      ![0, 1] = Icc l u :=
  exists_identifiedSet_add_error_eq_Icc isCompact_Icc (convex_Icc _ _)
    ⟨1 / 2, by constructor <;> intro i <;> fin_cases i <;> norm_num [twice]⟩
    fun b hb => by simpa [twice] using congrFun hb 0

/-- Observing only the sum of two coefficients says nothing about the first one, whatever the bound
on the error. -/
example {r : ℝ} (hr : 0 ≤ r) :
    let A : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := dotProductEquiv ℝ (Fin 2) ![1, 1]
    let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := dotProductEquiv ℝ (Fin 2) ![1, 0]
    identifiedSet (univ ×ˢ Icc (-r) r) (fun m : (Fin 2 → ℝ) × ℝ => A m.1 + m.2)
      (fun m => L m.1) 0 = univ := by
  intro A L
  refine identifiedSet_add_error_eq_univ ⟨0, by simpa using hr⟩ fun h => ?_
  have h₁ : ![1, -1] ∈ L.ker := h (by simp [A, dotProduct, Fin.sum_univ_two])
  simp [L, dotProduct, Fin.sum_univ_two] at h₁

/-- When the errors lie in a Euclidean ball and its translate to the observation only touches the
range of `A`, the target is identified. No single `q` that represents it attains either endpoint:
each gives an interval with `0` in its interior. -/
example :
    let A : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.toSpanSingleton ℝ _ !₂[1, 0]
    identifiedSet {m : ℝ × EuclideanSpace ℝ (Fin 2) | ‖m.2‖ ≤ 1} (fun m => A m.1 + m.2)
        (fun m => (LinearMap.id : ℝ →ₗ[ℝ] ℝ) m.1) !₂[0, 1] = {0} ∧
      ∀ q : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ b, q (A b) = (LinearMap.id : ℝ →ₗ[ℝ] ℝ) b) → |q !₂[0, 1]| < ‖q‖ * 1 := by
  intro A
  constructor
  · ext t
    rw [mem_identifiedSet, mem_singleton_iff]
    constructor
    · rintro ⟨⟨b, v⟩, hv, h, rfl⟩
      have h₀ : b + v 0 = 0 := by simpa [A] using congrArg (· 0) h
      have h₁ : v 1 = 1 := by simpa [A] using congrArg (· 1) h
      have hn : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg v) hv
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h₁] at hn
      have hv₀ : v 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg (v 0)])
      simpa [hv₀] using h₀
    · rintro rfl
      exact ⟨(0, !₂[0, 1]), by simp [EuclideanSpace.norm_eq], by simp, rfl⟩
  · intro q hq
    have h₀ : q !₂[1, 0] = 1 := by simpa [A] using hq 1
    set c := q !₂[0, 1]
    have hv : q !₂[1, c] = 1 + c ^ 2 := by
      have : (!₂[1, c] : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] + c • !₂[0, 1] := by
        ext i; fin_cases i <;> simp
      rw [this, map_add, map_smul, h₀, smul_eq_mul, sq]
    have hn : ‖(!₂[1, c] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 + c ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    have hle := q.le_opNorm !₂[1, c]
    rw [hv, Real.norm_of_nonneg (by positivity), ← hn, sq] at hle
    have hpos : 0 < ‖(!₂[1, c] : EuclideanSpace ℝ (Fin 2))‖ := by
      refine (norm_nonneg _).lt_of_ne fun h => ?_
      rw [← h] at hn
      nlinarith [sq_nonneg c]
    refine (abs_lt_of_sq_lt_sq (by rw [← sub_pos] at *; nlinarith) (norm_nonneg _)).trans_le
      ((le_of_mul_le_mul_right hle hpos).trans_eq (mul_one _).symm)
