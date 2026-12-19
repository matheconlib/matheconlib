/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators

/-!
# Farkas' lemma for finitely many linear functionals

If a linear functional `f` on a real vector space is nonnegative wherever finitely many linear
functionals `a i` are nonnegative, then `f` is a nonnegative combination of the `a i`. Mixed
equality constraints `e j v = 0` add unrestricted multipliers.

The statement is algebraic: no topology or finite dimension is needed, since only finitely
many functionals appear. The proof is by induction on the number of functionals, eliminating
one of them at each step (Fourier–Motzkin elimination).

Mathlib has the topological Farkas lemma for proper cones (`ProperCone.hyperplane_separation`),
but not this finite form, which is the one optimization uses.

## Main statements

* `Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg`: Farkas' lemma for inequalities.
* `Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg`: Farkas' lemma with equalities.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 4.

## Tags

Farkas lemma, theorem of the alternative, Fourier–Motzkin elimination
-/

@[expose] public section

namespace Module.Dual

variable {V ι κ : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Farkas' lemma.** If `f v ≥ 0` whenever `a i v ≥ 0` for every `i ∈ s`, then `f` is a
nonnegative combination of the `a i` with `i ∈ s`. -/
theorem exists_nonneg_sum_eq_of_forall_nonneg (s : Finset ι) (a : ι → Dual ℝ V)
    (f : Dual ℝ V) (h : ∀ v, (∀ i ∈ s, 0 ≤ a i v) → 0 ≤ f v) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ f = ∑ i ∈ s, c i • a i := by
  classical
  induction s using Finset.induction_on generalizing a f with
  | empty =>
    refine ⟨0, fun _ ↦ le_rfl, ?_⟩
    ext v
    have h1 := h v (by simp)
    have h2 := h (-v) (by simp)
    simp only [map_neg, neg_nonneg] at h2
    simp [le_antisymm h2 h1]
  | insert k s hk ih =>
    by_cases hs : ∀ v, (∀ i ∈ s, 0 ≤ a i v) → 0 ≤ f v
    · obtain ⟨c, hc, rfl⟩ := ih a f hs
      refine ⟨Function.update c k 0, fun i ↦ ?_, ?_⟩
      · rcases eq_or_ne i k with rfl | hi
        · simp
        · simp [Function.update_of_ne hi, hc i]
      · rw [Finset.sum_insert hk]
        simp only [Function.update_self, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
    push Not at hs
    obtain ⟨v₀, hv₀, hfv₀⟩ := hs
    -- `v₀` violates `f` while satisfying the other constraints, so it violates `a k`.
    have hr : a k v₀ < 0 := by
      by_contra! hk₀
      refine (h v₀ fun i hi ↦ ?_).not_gt hfv₀
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hk₀
      · exact hv₀ i hi
    set r := a k v₀ with hr_def
    have hr0 : r ≠ 0 := hr.ne
    -- Eliminate `a k` by projecting along `v₀` onto its kernel.
    let a' : ι → Dual ℝ V := fun i ↦ a i - (a i v₀ / r) • a k
    let f' : Dual ℝ V := f - (f v₀ / r) • a k
    have hproj : ∀ v, a k (v - (a k v / r) • v₀) = 0 := fun v ↦ by
      simp only [map_sub, map_smul, smul_eq_mul, ← hr_def]
      field_simp
      ring
    have h' : ∀ v, (∀ i ∈ s, 0 ≤ a' i v) → 0 ≤ f' v := fun v hv ↦ by
      have hw := h (v - (a k v / r) • v₀) fun i hi ↦ by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact (hproj v).ge
        · have := hv i hi
          simp only [a', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
          simp only [map_sub, map_smul, smul_eq_mul]
          convert this using 1
          ring
      simp only [map_sub, map_smul, smul_eq_mul] at hw
      simp only [f', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      convert hw using 1
      ring
    obtain ⟨c, hc, hf'⟩ := ih a' f' h'
    have hsum : 0 ≤ ∑ i ∈ s, c i * a i v₀ :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i) (hv₀ i hi)
    refine ⟨Function.update c k ((f v₀ - ∑ i ∈ s, c i * a i v₀) / r), fun i ↦ ?_, ?_⟩
    · rcases eq_or_ne i k with rfl | hi
      · simp only [Function.update_self]
        exact div_nonneg_of_nonpos (by linarith) hr.le
      · simp [Function.update_of_ne hi, hc i]
    · ext v
      have hv := LinearMap.congr_fun hf' v
      simp only [f', a', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.sum_apply] at hv
      rw [Finset.sum_insert hk, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Function.update_self, LinearMap.sum_apply]
      have hcongr : ∑ i ∈ s, (Function.update c k ((f v₀ - ∑ i ∈ s, c i * a i v₀) / r) i • a i) v
          = ∑ i ∈ s, c i * a i v := Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hk)]
        simp
      rw [hcongr]
      simp only [mul_sub, Finset.sum_sub_distrib] at hv
      have hmul : ∑ i ∈ s, c i * (a i v₀ / r * a k v) =
          (∑ i ∈ s, c i * a i v₀) / r * a k v := by
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul] at hv
      field_simp
      field_simp at hv
      linarith

/-- **Farkas' lemma with equality constraints.** If `f v ≥ 0` whenever `a i v ≥ 0` for every
`i ∈ s` and `e j v = 0` for every `j`, then `f` is a nonnegative combination of the `a i` with
`i ∈ s` plus an arbitrary combination of the `e j`. -/
theorem exists_nonneg_sum_add_sum_eq_of_forall_nonneg [Fintype κ] (s : Finset ι)
    (a : ι → Dual ℝ V) (e : κ → Dual ℝ V) (f : Dual ℝ V)
    (h : ∀ v, (∀ i ∈ s, 0 ≤ a i v) → (∀ j, e j v = 0) → 0 ≤ f v) :
    ∃ c : ι → ℝ, ∃ d : κ → ℝ, (∀ i, 0 ≤ c i) ∧ f = ∑ i ∈ s, c i • a i + ∑ j, d j • e j := by
  classical
  -- Each equality is a pair of opposite inequalities.
  let b : ι ⊕ κ ⊕ κ → Dual ℝ V := Sum.elim a (Sum.elim e fun j ↦ -e j)
  let t : Finset (ι ⊕ κ ⊕ κ) := s.disjSum Finset.univ
  obtain ⟨c, hc, hf⟩ := exists_nonneg_sum_eq_of_forall_nonneg t b f fun v hv ↦ by
    refine h v (fun i hi ↦ hv (.inl i) (by simp [t, hi])) fun j ↦ le_antisymm ?_ ?_
    · simpa [b] using hv (.inr (.inr j)) (by simp [t])
    · simpa [b] using hv (.inr (.inl j)) (by simp [t])
  refine ⟨fun i ↦ c (.inl i), fun j ↦ c (.inr (.inl j)) - c (.inr (.inr j)), fun i ↦ hc _, ?_⟩
  rw [hf, Finset.sum_disjSum, Fintype.sum_sum_type]
  simp only [b, Sum.elim_inl, Sum.elim_inr, smul_neg, sub_eq_add_neg, add_smul, neg_smul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

end Module.Dual
