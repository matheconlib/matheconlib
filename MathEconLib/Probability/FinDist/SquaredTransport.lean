/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared transport on finite laws

A comonotone support maximizes the cross moment. Build separable upper bounds by
adding one point at a time. The last supporting line remains tight to the right,
so a single hinge suffices to extend the bound. Marginals are tested against
real functions to allow different sample spaces and repeated payoff values.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

open Finset

variable {I J : Type*}

private theorem envelope (s : Finset I) (x y : I → ℝ) (M : ℝ)
    (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i < x j → y i ≤ y j) :
    ∃ (f g : ℝ → ℝ) (b : ℝ),
      (∀ u v, |v| ≤ M → u * v ≤ f u + g v) ∧
      (∀ i ∈ s, x i * y i = f (x i) + g (y i)) ∧
      (∀ i ∈ s, x i ≤ b) ∧ (∃ i ∈ s, b = x i) ∧
      ∀ v, (∀ i ∈ s, y i ≤ v) → b * v = f b + g v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨a, ha, ham⟩ := s.exists_max_image (fun i ↦ x i + y i) hs
    have top (i) (hi : i ∈ s) : x i ≤ x a ∧ y i ≤ y a := by
      have hh : x i + y i ≤ x a + y a := ham i hi
      constructor
      · by_contra! hp
        linarith [h a ha i hi hp]
      · by_contra! hp
        exact hp.not_ge (h i hi a ha (by linarith))
    by_cases hn : (s.erase a).Nonempty
    · obtain ⟨f, g, b, hub, he, hb, ⟨j, hj, hjb⟩, hr⟩ :=
        ih (s.erase a) (erase_ssubset ha) hn
          (fun i hi k hk ↦ h i (mem_of_mem_erase hi) k (mem_of_mem_erase hk))
      have ba : b ≤ x a := hjb.le.trans (top j (mem_of_mem_erase hj)).1
      let d := fun u : ℝ ↦ min (max (u - b) 0) (x a - b)
      have da : d (x a) = x a - b := by simp [d, max_eq_left (sub_nonneg.mpr ba)]
      have db (u) (hu : u ≤ b) : d u = 0 := by
        simp [d, max_eq_right (sub_nonpos.mpr hu), min_eq_left (sub_nonneg.mpr ba)]
      refine ⟨fun u ↦ f (u - d u) + d u * y a,
        fun v ↦ g v + (x a - b) * max (v - y a) 0, x a, ?_, ?_,
        fun i hi ↦ (top i hi).1, ⟨a, ha, rfl⟩, ?_⟩
      · intro u v hv
        have hd : 0 ≤ d u := le_min (le_max_right _ _) (sub_nonneg.mpr ba)
        have hq := mul_le_mul_of_nonneg_left (le_max_left (v - y a) 0) hd
        have ht := mul_le_mul_of_nonneg_right (show d u ≤ x a - b from min_le_right _ _)
          (le_max_right (v - y a) 0)
        linarith only [hub (u - d u) v hv, hq, ht]
      · intro i hi
        change x i * y i = f (x i - d (x i)) + d (x i) * y a +
          (g (y i) + (x a - b) * max (y i - y a) 0)
        rw [max_eq_right (sub_nonpos.mpr (top i hi).2)]
        by_cases e : i = a
        · subst i
          rw [da, sub_sub_cancel]
          linarith only [hr (y a) (fun k hk ↦ (top k (mem_of_mem_erase hk)).2)]
        · have hi' := mem_erase.mpr ⟨e, hi⟩
          rw [db _ (hb i hi'), sub_zero]
          linarith only [he i hi']
      · intro v hv
        change x a * v = f (x a - d (x a)) + d (x a) * y a +
          (g v + (x a - b) * max (v - y a) 0)
        rw [da, sub_sub_cancel, max_eq_left (sub_nonneg.mpr (hv a ha))]
        linarith only [hr v (fun k hk ↦ hv k (mem_of_mem_erase hk))]
    · refine ⟨fun u ↦ |u - x a| * M, fun v ↦ x a * v, x a, ?_, ?_,
        fun i hi ↦ (top i hi).1, ⟨a, ha, rfl⟩, ?_⟩
      · intro u v hv
        have hp := le_trans (le_abs_self ((u - x a) * v))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
            : |(u - x a) * v| ≤ |u - x a| * M)
        linarith
      · intro i hi
        have e : i = a := by
          by_contra ne
          exact hn ⟨i, mem_erase.mpr ⟨ne, hi⟩⟩
        simp [e]
      · intro v _
        simp

variable [Fintype I] [Fintype J]

/-- Any finite comonotone support minimizes squared cost for its payoff marginals. -/
theorem squaredCost_le (p : FinDist I) (q : FinDist J) (x y : I → ℝ) (u v : J → ℝ)
    (h : ∀ i j, 0 < p i → 0 < p j → x i < x j → y i ≤ y j)
    (hx : ∀ f : ℝ → ℝ, p.expect (fun i ↦ f (x i)) = q.expect (fun j ↦ f (u j)))
    (hy : ∀ f : ℝ → ℝ, p.expect (fun i ↦ f (y i)) = q.expect (fun j ↦ f (v j))) :
    p.expect (fun i ↦ (x i - y i)^2) ≤ q.expect (fun j ↦ (u j - v j)^2) := by
  classical
  let s := univ.filter fun i ↦ 0 < p i
  have hs : s.Nonempty := by
    by_contra hn
    have hz : ∑ i, p i = 0 := sum_eq_zero fun i hi ↦
      le_antisymm (le_of_not_gt fun hp ↦ hn ⟨i, mem_filter.mpr ⟨hi, hp⟩⟩) (p.nonneg i)
    exact zero_ne_one (hz.symm.trans p.sum_one)
  obtain ⟨f, g, _, hub, he, _⟩ := envelope s x y (∑ j, |v j|) hs
    (fun i hi k hk ↦ h i k (mem_filter.mp hi).2 (mem_filter.mp hk).2)
  let F := fun a ↦ a^2 - 2 * f a
  let G := fun a ↦ a^2 - 2 * g a
  calc
    _ = p.expect (fun i ↦ F (x i)) + p.expect (fun i ↦ G (y i)) := by
      simp only [expect, pmf_eq_coe, smul_eq_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      rcases (show 0 ≤ p i from p.nonneg i).eq_or_lt with hz | hp
      · simp [← hz]
      rw [← mul_add]
      congr 1
      unfold F G
      linarith only [he i (mem_filter.mpr ⟨hi, hp⟩)]
    _ = q.expect (fun j ↦ F (u j)) + q.expect (fun j ↦ G (v j)) := by rw [hx F, hy G]
    _ ≤ _ := by
      simp only [expect, pmf_eq_coe, smul_eq_mul, ← sum_add_distrib]
      refine sum_le_sum fun j hj ↦ ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (q.nonneg j)
      unfold F G
      linarith only [hub (u j) (v j) (single_le_sum (f := fun k ↦ |v k|)
        (fun k _ ↦ abs_nonneg _) hj)]

end MathEconLib.Probability.FinDist
