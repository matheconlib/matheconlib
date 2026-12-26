/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Solvability of the finite Markov Poisson equation

A reward admits a potential with gain `g` exactly when every stationary law gives
it mean `g`. No mixing hypothesis is needed. For example, two absorbing classes
may have identical average earnings even if transient earnings differ.

## Main statements

* `FinDist.exists_poisson_iff`: The criterion for a specified reward and gain.
* `FinDist.exists_poisson_of_unique_stationary`: A unique stationary law suffices
  for every reward, even with periodic transitions.
* `FinDist.exists_poisson_iff_bounded_error`: A uniform finite-horizon criterion.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {P : α → FinDist α}

-- Normalize nonnegative invariant weights, handling zero total mass separately.
private theorem weighted_zero {u : α → ℝ}
    (h : ∀ μ : FinDist α, finMixture μ P = μ → μ.expect u = 0)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ j, ∑ i, w i * (P i).pmf j = w j) :
    ∑ i, w i * u i = 0 := by
  let z := ∑ i, w i
  have hz : 0 ≤ z := Finset.sum_nonneg fun i _ ↦ hw i
  rcases hz.eq_or_lt with he | hp
  · have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hw i)).mp he.symm
    exact Finset.sum_eq_zero fun i hi' ↦ by rw [ht i hi', zero_mul]
  let μ : FinDist α := ⟨fun i ↦ z⁻¹ * w i, fun i ↦ mul_nonneg (inv_nonneg.mpr hz) (hw i),
    by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hp.ne'⟩
  have hm : finMixture μ P = μ := by
    apply FinDist.ext
    intro j
    rw [finMixture_pmf]
    change ∑ i, z⁻¹ * w i * (P i).pmf j = z⁻¹ * w j
    simp only [mul_assoc, ← Finset.mul_sum, hi]
  have hu := h μ hm
  change ∑ i, z⁻¹ * w i * u i = 0 at hu
  simp only [mul_assoc, ← Finset.mul_sum] at hu
  exact (mul_eq_zero.mp hu).resolve_left (inv_ne_zero hp.ne')

-- Invariance of |w| follows because the coordinatewise triangle inequalities
-- sum to equality. Both |w| and |w| + w can therefore be normalized.
private theorem signed_zero {u : α → ℝ}
    (h : ∀ μ : FinDist α, finMixture μ P = μ → μ.expect u = 0)
    (w : α → ℝ) (hi : ∀ j, ∑ i, w i * (P i).pmf j = w j) :
    ∑ i, w i * u i = 0 := by
  have hle (j : α) : |w j| ≤ ∑ i, |w i| * (P i).pmf j := by
    conv_lhs => rw [← hi j]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg ((P i).nonneg j)])
  have he : ∑ j, |w j| = ∑ j, ∑ i, |w i| * (P i).pmf j := by
    rw [Finset.sum_comm (f := fun j i ↦ |w i| * (P i).pmf j)]
    simp only [← Finset.mul_sum, sum_one, mul_one]
  have ha (j : α) : ∑ i, |w i| * (P i).pmf j = |w j| :=
    ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp he j (Finset.mem_univ j)).symm
  have h₁ := weighted_zero h (fun i ↦ |w i|) (fun i ↦ abs_nonneg _) ha
  have h₂ := weighted_zero h (fun i ↦ |w i| + w i)
    (fun i ↦ neg_le_iff_add_nonneg.mp (neg_le_abs (w i))) (fun j ↦ by
      simp only [add_mul, Finset.sum_add_distrib, ha, hi])
  simpa only [add_mul, Finset.sum_add_distrib, h₁, zero_add] using h₂

-- A separating functional for the range of I - P would give signed
-- invariant weights that do not annihilate the centered reward.
private theorem exists_difference {u : α → ℝ}
    (h : ∀ μ : FinDist α, finMixture μ P = μ → μ.expect u = 0) :
    ∃ v : α → ℝ, (fun i ↦ v i - (P i).expect v) = u := by
  classical
  let T : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun v i ↦ (P i).expect v
      map_add' := fun v w ↦ funext fun i ↦ (P i).expect_add v w
      map_smul' := fun c v ↦ funext fun i ↦ (P i).expect_smul c v }
  let D := LinearMap.id - T
  change u ∈ LinearMap.range D
  by_contra hu
  obtain ⟨φ, hφ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  let e (j : α) : α → ℝ := fun i ↦ if i = j then 1 else 0
  let w (i : α) := φ (e i)
  have repr (x : α → ℝ) : φ x = ∑ i, w i * x i := by
    have hx : ∑ i, x i • e i = x := by
      funext j
      simp [Finset.sum_apply, e, mul_ite]
    calc
      φ x = φ (∑ i, x i • e i) := congrArg φ hx.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  apply hφ
  rw [repr]
  apply signed_zero h
  intro j
  have hzero : φ (D (e j)) = 0 := by
    apply (Submodule.mem_bot ℝ).mp
    rw [← hz]
    exact ⟨D (e j), ⟨e j, rfl⟩, rfl⟩
  change φ (e j - T (e j)) = 0 at hzero
  rw [map_sub, sub_eq_zero, repr (T (e j))] at hzero
  have hj (i : α) : T (e j) i = (P i).pmf j := by
    change (P i).expect (e j) = _
    simp [expect_eq_sum, e, mul_ite]
  simpa only [hj] using hzero.symm

public section

/-- A common gain solves the finite Poisson equation exactly when all stationary
laws agree on that mean reward. No irreducibility or aperiodicity is required. -/
theorem exists_poisson_iff (P : α → FinDist α) (r : α → ℝ) (g : ℝ) :
    (∃ v : α → ℝ, ∀ i, r i + ((P i).expect v - v i) = g) ↔
      ∀ μ : FinDist α, finMixture μ P = μ → μ.expect r = g := by
  constructor
  · rintro ⟨v, hv⟩ μ hμ
    have he := congrArg μ.expect (funext hv)
    change μ.expect (r + fun i ↦ (P i).expect v - v i) = μ.expect (fun _ ↦ g) at he
    rwa [expect_add, expect_sub, ← expect_finMixture, hμ, sub_self, add_zero, expect_const] at he
  · intro h
    obtain ⟨v, hv⟩ := exists_difference (P := P) (u := fun i ↦ r i - g)
      (fun μ hμ ↦ by rw [expect_sub, expect_const, h μ hμ, sub_self])
    refine ⟨v, fun i ↦ ?_⟩
    have hi : v i - (P i).expect v = r i - g := congrFun hv i
    rw [← neg_sub, hi]
    abel

/-- With a unique stationary law, every real reward admits a potential. -/
theorem exists_poisson_of_unique_stationary {μ : FinDist α} (hμ : finMixture μ P = μ)
    (hu : ∀ ν ξ : FinDist α, finMixture ν P = ν → finMixture ξ P = ξ → ν = ξ)
    (r : α → ℝ) :
    ∃ v : α → ℝ, ∀ i, r i + ((P i).expect v - v i) = μ.expect r := by
  exact (exists_poisson_iff P r _).mpr fun ν hν ↦ congrArg (fun d : FinDist α ↦ d.expect r)
    (hu ν μ hν hμ)

/-- A scalar gain admits a potential exactly when the cumulative expected reward
minus the gain times the horizon stays bounded uniformly over initial laws and
horizons. This concerns expected rewards, not fluctuations of realized returns. -/
theorem exists_poisson_iff_bounded_error (P : α → FinDist α) (r : α → ℝ) (g : ℝ) :
    (∃ v : α → ℝ, ∀ i, r i + ((P i).expect v - v i) = g) ↔
      ∃ C : ℝ, ∀ d : ℕ → FinDist α, (∀ n, finMixture (d n) P = d (n + 1)) →
        ∀ N : ℕ, |∑ n ∈ Finset.range N, ((d n).expect r - g)| ≤ C := by
  constructor
  · rintro ⟨v, hv⟩
    let B := ∑ i, |v i|
    refine ⟨B + B, fun d hd N ↦ ?_⟩
    have step (n : ℕ) : (d n).expect r - g = (d n).expect v - (d (n + 1)).expect v := by
      have he := congrArg (d n).expect (funext hv)
      change (d n).expect (r + fun i ↦ (P i).expect v - v i) = (d n).expect (fun _ ↦ g) at he
      rw [expect_add, expect_sub, ← expect_finMixture, hd, expect_const] at he
      rw [← he]
      abel
    have bound (n : ℕ) : |(d n).expect v| ≤ B := by
      have h := (d n).abs_expect_sub_le_of_forall v (fun _ ↦ 0) (C := B) fun i ↦ by
        rw [sub_zero]
        exact Finset.single_le_sum (f := fun j ↦ |v j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
      rwa [expect_const, sub_zero] at h
    simp_rw [step]
    rw [Finset.sum_range_sub' (fun n ↦ (d n).expect v)]
    exact (abs_sub _ _).trans (add_le_add (bound 0) (bound N))
  · rintro ⟨C, hC⟩
    apply (exists_poisson_iff P r g).mpr
    intro μ hμ
    by_contra h
    have hp := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨N, hN⟩ := exists_nat_gt (C / |μ.expect r - g|)
    have hb := hC (fun _ ↦ μ) (fun _ ↦ hμ) N
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg N)] at hb
    exact (not_lt_of_ge hb) ((div_lt_iff₀ hp).mp hN)

end

end MathEconLib.Probability.FinDist
