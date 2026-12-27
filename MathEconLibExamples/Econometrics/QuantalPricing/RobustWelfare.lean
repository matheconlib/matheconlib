/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! # When expected profit alone orders expected welfare -/

@[expose] public section
noncomputable section

namespace MathEconLib.Examples.Econometrics.QuantalPricing.Merger

variable {A : Type*} [Fintype A]

private def point (x : A) : A → ℝ := by
  classical
  exact fun a ↦ if a = x then 1 else 0

private lemma point_simplex (x : A) : Simplex (point x) := by
  classical
  exact ⟨fun a ↦ by unfold point; split_ifs <;> norm_num, by simp [point]⟩

private lemma point_expect (x : A) (f : A → ℝ) : ∑ a, point x a * f a = f x := by
  classical
  simp [point, ite_mul]

variable [Nonempty A]

/-- Every weak expected-profit improvement raises weakly expected welfare exactly
when welfare is a nonnegative affine function of profit, including constant profit. -/
theorem profit_only_iff_affine (π W : A → ℝ) :
    (∀ p q : A → ℝ, Simplex p → Simplex q →
      (∑ a, p a * π a) ≤ (∑ a, q a * π a) →
      (∑ a, p a * W a) ≤ (∑ a, q a * W a)) ↔
    ∃ m b : ℝ, 0 ≤ m ∧ ∀ a, W a = m * π a + b := by
  classical
  constructor
  · intro h
    have hd (x y : A) (hxy : π x ≤ π y) : W x ≤ W y := by
      simpa only [point_expect] using
        h (point x) (point y) (point_simplex x) (point_simplex y)
          (by simpa only [point_expect] using hxy)
    obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ π Finset.univ_nonempty
    obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ π Finset.univ_nonempty
    have hlo (a : A) := hl a (Finset.mem_univ a)
    have hup (a : A) := hu a (Finset.mem_univ a)
    by_cases he : π l = π u
    · refine ⟨0, W l, le_rfl, fun a ↦ ?_⟩
      simp only [zero_mul, zero_add]
      exact le_antisymm (hd a l (by linarith [hup a])) (hd l a (hlo a))
    · have hpos : 0 < π u - π l := sub_pos.mpr (lt_of_le_of_ne (hlo u) he)
      let m := (W u - W l) / (π u - π l)
      refine ⟨m, W l - m * π l, div_nonneg (sub_nonneg.mpr (hd l u (hlo u))) hpos.le,
        fun a ↦ ?_⟩
      let t := (π a - π l) / (π u - π l)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hlo a)) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith [hup a])
      let q : A → ℝ := fun x ↦ (1 - t) * point l x + t * point u x
      have hq : Simplex q := by
        refine ⟨fun x ↦ add_nonneg
          (mul_nonneg (sub_nonneg.mpr ht1) ((point_simplex l).1 x))
          (mul_nonneg ht0 ((point_simplex u).1 x)), ?_⟩
        simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, (point_simplex l).2,
          (point_simplex u).2, mul_one, sub_add_cancel]
      have hqe (f : A → ℝ) : ∑ x, q x * f x = (1-t) * f l + t * f u := by
        simp only [q, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum, point_expect]
      have hπ : ∑ x, q x * π x = π a := by
        rw [hqe]
        dsimp [t]
        field_simp
        nlinarith
      have heq : W a = (1-t) * W l + t * W u := by
        apply le_antisymm
        · simpa only [point_expect, hqe] using h (point a) q (point_simplex a) hq
            (by rw [point_expect, hπ])
        · simpa only [point_expect, hqe] using h q (point a) hq (point_simplex a)
            (by rw [point_expect, hπ])
      rw [heq]
      dsimp [t, m]
      ring
  · rintro ⟨m, b, hm, hW⟩ p q hp hq hpq
    have he (r : A → ℝ) (hr : Simplex r) :
        ∑ a, r a * W a = m * (∑ a, r a * π a) + b := by
      simp_rw [hW, mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hr.2, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [he p hp, he q hq]
    linarith only [mul_le_mul_of_nonneg_left hpq hm]

end MathEconLib.Examples.Econometrics.QuantalPricing.Merger
