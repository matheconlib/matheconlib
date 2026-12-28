/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SharedProcurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal lotteries over truthful scientific funding rules

One random seed selects an entire allocation and payment table, independently
of reports. Every selected table must satisfy truthfulness, participation and
the common cash cap. The cost profile is fixed before the seed is seen.
-/

@[expose] public section

namespace MathEconLibExamples

namespace Lottery

open MathEconLib.Probability MathEconLibExamples.SharedProcurement

variable {X L Ω I : Type*} {M : Model X L Ω}

/-- A feasible deterministic mechanism, including its incentive proofs. -/
structure Ticket (M : Model X L Ω) where
  fund : X → Finset L
  award : X → L → ℝ
  honest : M.Honest fund award
  safe : M.Solvent fund award

/-- Net welfare shortfall relative to a public-cost alternative s. -/
noncomputable def loss (t : Ticket M) (x : X) (s : Finset L) :=
  M.welfare x s - M.welfare x (t.fund x)

variable [Fintype I]

/-- The adversary selects the profile and comparator before the lottery. -/
def Guarantee (μ : FinDist I) (draw : I → Ticket M) (D : ℝ) :=
  ∀ x s, M.Affordable x s → μ.expect (fun i ↦ loss (draw i) x s) ≤ D

/-- Two fixed tests can certify a lower bound simultaneously for every lottery. -/
theorem two_tests {x y : X} {s t : Finset L} {C D : ℝ}
    (hx : M.Affordable x s) (hy : M.Affordable y t)
    (obstruction : ∀ a : Ticket M, C ≤ loss a x s + loss a y t)
    {μ : FinDist I} {draw : I → Ticket M} (ok : Guarantee μ draw D) :
    C / 2 ≤ D := by
  let f := fun i ↦ loss (draw i) x s
  let g := fun i ↦ loss (draw i) y t
  have h := μ.expect_mono (fun _ ↦ C) (f + g) (fun i ↦ obstruction (draw i))
  rw [μ.expect_const, μ.expect_add] at h
  have hf : μ.expect f ≤ D := ok x s hx
  have hg : μ.expect g ≤ D := ok y t hy
  linarith

/-- When the two-test lower bound binds, both losses must be equal. -/
theorem balance {x y : X} {s t : Finset L} {C : ℝ}
    (hx : M.Affordable x s) (hy : M.Affordable y t)
    (obstruction : ∀ a : Ticket M, C ≤ loss a x s + loss a y t)
    {μ : FinDist I} {draw : I → Ticket M} (ok : Guarantee μ draw (C / 2)) :
    μ.expect (fun i ↦ loss (draw i) x s) = C / 2 ∧
    μ.expect (fun i ↦ loss (draw i) y t) = C / 2 := by
  let f := fun i ↦ loss (draw i) x s
  let g := fun i ↦ loss (draw i) y t
  have h := μ.expect_mono (fun _ ↦ C) (f + g) (fun i ↦ obstruction (draw i))
  rw [μ.expect_const, μ.expect_add] at h
  have hf : μ.expect f ≤ C / 2 := ok x s hx
  have hg : μ.expect g ≤ C / 2 := ok y t hy
  change μ.expect f = _ ∧ μ.expect g = _
  constructor <;> linarith

/-- A public, report-independent probability of using the first ticket. -/
noncomputable def coin (q : unitInterval) : FinDist Bool :=
  FinDist.mixture q (FinDist.pure true) (FinDist.pure false)

theorem coin_mean (q : unitInterval) (f : Bool → ℝ) :
    (coin q).expect f = (q : ℝ) * f true + (1 - (q : ℝ)) * f false := by
  simp [coin, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]

private theorem room {u v D : ℝ} (h : u ≤ D) (tight : u = D → v < D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε → t * v + (1 - t) * u < D := by
  rcases lt_or_eq_of_le h with l | e
  · by_cases hv : v ≤ u
    · refine ⟨1, one_pos, fun t ht _ ↦ ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hv ht.le]
    · have p := sub_pos.mpr (lt_of_not_ge hv)
      refine ⟨(D - u) / (v - u) / 2, half_pos (div_pos (sub_pos.mpr l) p), fun t _ ht ↦ ?_⟩
      have z := div_pos (sub_pos.mpr l) p
      have k : t < (D - u) / (v - u) := by linarith
      have b := (lt_div_iff₀ p).mp k
      nlinarith
  · refine ⟨1, one_pos, fun t ht _ ↦ ?_⟩
    subst u
    nlinarith [mul_lt_mul_of_pos_left (tight rfl) ht]

/-- Finite active-test criterion. A direction helps exactly when it improves
every current worst case. A small common mixing probability suffices. -/
theorem improves_iff {J : Type*} (tests : Finset J) (f g : J → ℝ) (D : ℝ)
    (base : ∀ j ∈ tests, f j ≤ D) :
    (∃ q : unitInterval, 0 < (q : ℝ) ∧ ∀ j ∈ tests,
      (q : ℝ) * g j + (1 - (q : ℝ)) * f j < D) ↔
    ∀ j ∈ tests, f j = D → g j < D := by
  classical
  constructor
  · rintro ⟨q, hq, win⟩ j hj eq
    have h := win j hj
    rw [eq] at h
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_left bad hq.le]
  · intro tight
    have small : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ ε →
        ∀ j ∈ tests, t * g j + (1 - t) * f j < D := by
      induction tests using Finset.induction_on with
      | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
      | @insert j s hj ih =>
        obtain ⟨δ, hd, upper, prev⟩ := ih
          (fun k hk ↦ base k (Finset.mem_insert_of_mem hk))
          (fun k hk ↦ tight k (Finset.mem_insert_of_mem hk))
        obtain ⟨η, he, fresh⟩ := room (base j (Finset.mem_insert_self _ _))
          (tight j (Finset.mem_insert_self _ _))
        refine ⟨min δ η, lt_min hd he, (min_le_left _ _).trans upper, ?_⟩
        intro t ht bound k hk
        rcases Finset.mem_insert.mp hk with rfl | old
        · exact fresh t ht (le_min_iff.mp bound).2
        · exact prev t ht (le_min_iff.mp bound).1 k old
    obtain ⟨ε, h, u, use⟩ := small
    exact ⟨⟨ε, h.le, u⟩, h, use ε h le_rfl⟩

end Lottery

end MathEconLibExamples
