/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

/-!
# Twice-summed orbits of a contraction

Let `T` be a contraction for a positive semidefinite symmetric form, and sum the orbit
`e, T e, T² e, …` twice. The twice-summed vectors pairwise have nonnegative inner product
(`twiceSum_inner_nonneg`), whatever the contraction and the starting vector are.

Consequently a single one-sided bound `⟨x, T x⟩ ≤ l ⟨x, x⟩`, with `0 ≤ l`, controls the
Fejér sums `∑ k < n, (n - k) ⟨f, Tᵏ f⟩` by their values when `T` is multiplication by `l`
(`fejer_le_of_gap`). Neither self-adjointness of `T` nor a bound on its norm by `l` is used.
-/

namespace MathEconLib.Probability

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

public section

/-- The sum of the first `n` points of the orbit of `e` under `T`. -/
@[expose] def onceSum (T : V →ₗ[ℝ] V) (e : V) : ℕ → V
  | 0 => 0
  | n + 1 => e + T (onceSum T e n)

/-- The sum of the first `n` nonzero partial sums of the orbit of `e` under `T`. -/
@[expose] def twiceSum (T : V →ₗ[ℝ] V) (e : V) : ℕ → V
  | 0 => 0
  | n + 1 => twiceSum T e n + onceSum T e (n + 1)

/-- The sum `n + (n - 1) l + ⋯ + l ^ (n - 1)`, in recursive form. -/
@[expose] def fejerSum (l : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (n + 1) + l * fejerSum l n

theorem fejerSum_eq_sum (l : ℝ) (n : ℕ) :
    fejerSum l n = ∑ k ∈ Finset.range n, ((n : ℝ) - k) * l ^ k := by
  induction n with
  | zero => simp [fejerSum]
  | succ n ih =>
    rw [fejerSum, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    · simp

theorem fejerSum_nonneg {l : ℝ} (hl : 0 ≤ l) (n : ℕ) : 0 ≤ fejerSum l n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (by positivity) (mul_nonneg hl ih)

theorem fejerSum_succ_pos {l : ℝ} (hl : 0 ≤ l) (n : ℕ) : 0 < fejerSum l (n + 1) :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hl (fejerSum_nonneg hl n))

/-- The twice-summed orbit obeys the same recursion as `fejerSum`. -/
theorem twiceSum_succ (T : V →ₗ[ℝ] V) (e : V) (n : ℕ) :
    twiceSum T e (n + 1) = ((n : ℝ) + 1) • e + T (twiceSum T e n) := by
  induction n with
  | zero => simp [twiceSum, onceSum]
  | succ n ih =>
    have h : T (twiceSum T e (n + 1)) = T (twiceSum T e n) + T (onceSum T e (n + 1)) :=
      map_add T _ _
    rw [h, twiceSum, ih, onceSum]
    push_cast
    module

theorem onceSum_add (T : V →ₗ[ℝ] V) (e : V) (m n : ℕ) :
    onceSum T e (m + n) = onceSum T e m + (T ^ m) (onceSum T e n) := by
  induction m with
  | zero => simp [onceSum]
  | succ m ih =>
    rw [Nat.succ_add, onceSum, ih, onceSum, map_add, pow_succ', mul_apply_eq_comp]
    module

variable {B : LinearMap.BilinForm ℝ V} {T : V →ₗ[ℝ] V}

private theorem pow_contr (hT : ∀ x, B (T x) (T x) ≤ B x x) (m : ℕ) (x : V) :
    B ((T ^ m) x) ((T ^ m) x) ≤ B x x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact (hT _).trans ih

private theorem onceSum_inner (hs : ∀ x y, B x y = B y x)
    (hT : ∀ x, B (T x) (T x) ≤ B x x) (e : V) (m n : ℕ) :
    B (onceSum T e m) (onceSum T e m) + B (onceSum T e (m + n)) (onceSum T e (m + n)) -
      B (onceSum T e n) (onceSum T e n) ≤ 2 * B (onceSum T e m) (onceSum T e (m + n)) := by
  have h := pow_contr hT m (onceSum T e n)
  rw [onceSum_add]
  simp only [map_add, LinearMap.add_apply]
  linarith only [h, hs (onceSum T e m) ((T ^ m) (onceSum T e n))]

/-- The energies of the twice-summed orbit increase by at least `n` times the
energy of the new partial sum. -/
theorem twiceSum_energy_step (hs : ∀ x y, B x y = B y x)
    (hT : ∀ x, B (T x) (T x) ≤ B x x) (e : V) (n : ℕ) :
    B (twiceSum T e n) (twiceSum T e n) +
        (n + 1) * B (onceSum T e (n + 1)) (onceSum T e (n + 1)) ≤
      B (twiceSum T e (n + 1)) (twiceSum T e (n + 1)) := by
  have key : (n : ℝ) * B (onceSum T e (n + 1)) (onceSum T e (n + 1)) ≤
      2 * B (twiceSum T e n) (onceSum T e (n + 1)) := by
    let D (k : ℕ) := B (onceSum T e k) (onceSum T e k)
    have expand (m : ℕ) (x : V) : B (twiceSum T e m) x =
        ∑ k ∈ Finset.range m, B (onceSum T e (k + 1)) x := by
      induction m with
      | zero => simp [twiceSum]
      | succ m ih => rw [twiceSum, map_add, LinearMap.add_apply, ih, Finset.sum_range_succ]
    have flip : ∑ k ∈ Finset.range n, D (n - k) = ∑ k ∈ Finset.range n, D (k + 1) := by
      rw [← Finset.sum_range_reflect (fun k ↦ D (k + 1)) n]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_range.mp hk
      congr 1; omega
    have hsum : ∑ k ∈ Finset.range n, (D (k + 1) + D (n + 1) - D (n - k)) ≤
        ∑ k ∈ Finset.range n, 2 * B (onceSum T e (k + 1)) (onceSum T e (n + 1)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk := Finset.mem_range.mp hk
      have h := onceSum_inner hs hT e (k + 1) (n - k)
      rwa [show k + 1 + (n - k) = n + 1 by omega] at h
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, flip, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← expand] at hsum
    linarith only [hsum]
  rw [twiceSum]
  simp only [map_add, LinearMap.add_apply]
  linarith only [key, hs (twiceSum T e n) (onceSum T e (n + 1))]

/-- **Twice-summed orbits of a contraction point the same way.** -/
theorem twiceSum_inner_nonneg (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (hT : ∀ x, B (T x) (T x) ≤ B x x) (e : V) (m n : ℕ) :
    0 ≤ B (twiceSum T e m) (twiceSum T e n) := by
  have mono (k : ℕ) : B (twiceSum T e k) (twiceSum T e k) ≤
      B (twiceSum T e (k + 1)) (twiceSum T e (k + 1)) :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (hp _))).trans
      (twiceSum_energy_step hs hT e k)
  induction m generalizing n with
  | zero => simp [twiceSum]
  | succ m ih =>
    cases n with
    | zero => simp [twiceSum]
    | succ n =>
      let a : ℝ := m + 1
      let b : ℝ := n + 1
      have ha : 0 < a := by unfold a; positivity
      have hb : 0 < b := by unfold b; positivity
      have e1 : b • twiceSum T e (m + 1) - a • twiceSum T e (n + 1) =
          T (b • twiceSum T e m - a • twiceSum T e n) := by
        rw [twiceSum_succ, twiceSum_succ, map_sub, map_smul, map_smul]
        module
      have h := hT (b • twiceSum T e m - a • twiceSum T e n)
      rw [← e1] at h
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul] at h
      rw [hs (twiceSum T e (n + 1)) (twiceSum T e (m + 1)),
        hs (twiceSum T e n) (twiceSum T e m)] at h
      have h1 := mul_le_mul_of_nonneg_left (mono m) (mul_nonneg hb.le hb.le)
      have h2 := mul_le_mul_of_nonneg_left (mono n) (mul_nonneg ha.le ha.le)
      have h3 := mul_nonneg (mul_nonneg ha.le hb.le) (ih n)
      have h4 : 0 ≤ (a * b) * B (twiceSum T e (m + 1)) (twiceSum T e (n + 1)) := by
        linarith only [h, h1, h2, h3]
      exact nonneg_of_mul_nonneg_right h4 (mul_pos ha hb)

/-- Comparison with multiplication by `l`, before any gap is assumed. -/
theorem fejer_compare (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (hT : ∀ x, B (T x) (T x) ≤ B x x) {l : ℝ} (hl : 0 ≤ l) (f : V) (n : ℕ) :
    fejerSum l n * B f (T (twiceSum T f n) - l • twiceSum T f n) ≤
      B (twiceSum T f n) (T (twiceSum T f n) - l • twiceSum T f n) := by
  let e := T f - l • f
  have hU (k : ℕ) : twiceSum T e k = T (twiceSum T f k) - l • twiceSum T f k := by
    induction k with
    | zero => simp [twiceSum]
    | succ k ih =>
      rw [twiceSum_succ, ih, twiceSum_succ]
      simp only [e, map_add, map_sub, map_smul]
      module
  have hQ (k : ℕ) (x : V) (hx : ∀ j, 0 ≤ B (twiceSum T e j) x) :
      0 ≤ B (twiceSum T f k - fejerSum l k • f) x := by
    induction k with
    | zero => simp [twiceSum, fejerSum]
    | succ k ih =>
      have : twiceSum T f (k + 1) - fejerSum l (k + 1) • f =
          l • (twiceSum T f k - fejerSum l k • f) + twiceSum T e k := by
        rw [hU, twiceSum_succ, fejerSum]
        module
      rw [this, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hl ih) (hx k)
  have h := hQ n (twiceSum T e n) fun j ↦ twiceSum_inner_nonneg hs hp hT e j n
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hU] at h
  linarith only [h]

/-- **The one-sided gap controls every Fejér sum.** If `⟨x, T x⟩ ≤ l ⟨x, x⟩` on the
twice-summed orbit of `f`, then the twice-summed orbit pairs with `f` no more
than it does when `T` is multiplication by `l`. -/
theorem fejer_le_of_gap (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (hT : ∀ x, B (T x) (T x) ≤ B x x) {l : ℝ} (hl : 0 ≤ l) (f : V)
    (gap : ∀ n, B (twiceSum T f n) (T (twiceSum T f n)) ≤
      l * B (twiceSum T f n) (twiceSum T f n)) (n : ℕ) :
    B f (twiceSum T f n) ≤ fejerSum l n * B f f := by
  induction n with
  | zero => simp [twiceSum, fejerSum]
  | succ n ih =>
    have step : B f (T (twiceSum T f n)) ≤ l * B f (twiceSum T f n) := by
      cases n with
      | zero => simp [twiceSum]
      | succ n =>
        have h := fejer_compare hs hp hT hl f (n + 1)
        have g := gap (n + 1)
        simp only [map_sub, map_smul, smul_eq_mul] at h
        have := nonpos_of_mul_nonpos_right (h.trans (sub_nonpos.mpr g))
          (fejerSum_succ_pos hl n)
        linarith only [this]
    rw [twiceSum_succ, map_add, map_smul, smul_eq_mul, fejerSum]
    have := mul_le_mul_of_nonneg_left ih hl
    linarith only [step, this]

end

end MathEconLib.Probability
