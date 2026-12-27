/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Reserve breaches under Markov costs

Stop before the next draw using the observed history (most recent past state
first), current state and accumulated excess cost. Stopping at the first
breach gives a running maximum bound. Never stopping tests the final balance.
-/

namespace MathEconLib.Probability.FinDist

open Real

variable {α : Type*} [Fintype α] {P : α → FinDist α} {c v : α → ℝ}

private theorem exp_step (d : FinDist α) (v : α → ℝ) {t B : ℝ}
    (ht : 0 ≤ t) (small : t * B ≤ 1)
    (bound : ∀ j, 0 < d.pmf j → |v j - d.expect v| ≤ B) :
    d.expect (fun j ↦ exp (t * (v j - d.expect v))) ≤ exp ((t * B) ^ 2) := by
  let u := fun j ↦ v j - d.expect v
  have hu : d.expect u = 0 := by unfold u; rw [expect_sub, expect_const, sub_self]
  refine (d.expect_mono_of_support _ ((fun _ ↦ exp ((t * B) ^ 2)) + t • u) ?_).trans ?_
  · intro j hj
    have h : |t * u j| ≤ t * B := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (bound j (Finset.mem_filter.mp hj).2) ht
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    change exp (t * u j) ≤ exp _ + t * u j
    linarith only [hs, (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (h.trans small)),
      add_one_le_exp ((t * B) ^ 2)]
  · rw [expect_add, expect_const, expect_smul, hu, smul_zero, add_zero]

@[expose] public noncomputable section

/-- Probability of reaching reserve level R at the chosen stopping time,
with compulsory settlement at the horizon. -/
def stoppedBreach (P : α → FinDist α) (c : α → ℝ)
    (stop : List α → α → ℝ → Bool) (R : ℝ) : ℕ → List α → α → ℝ → ℝ
  | 0, _, _, z => if R ≤ z then 1 else 0
  | n + 1, h, i, z => if stop h i z then (if R ≤ z then 1 else 0)
      else (P i).expect fun j ↦ stoppedBreach P c stop R n (i :: h) j (z + c i)

/-- A Chernoff bound for any bounded adaptive settlement rule. The endpoint
charge D is paid once. Choose t with tB ≤ 1, including when B is zero. -/
theorem stoppedBreach_le (μ : FinDist α)
    (hv : ∀ i, c i + ((P i).expect v - v i) = 0)
    {D B t : ℝ} (span : ∀ i j, |v j - v i| ≤ D)
    (bound : ∀ i j, 0 < (P i).pmf j → |v j - (P i).expect v| ≤ B)
    (ht : 0 ≤ t) (small : t * B ≤ 1)
    (stop : List α → α → ℝ → Bool) (R : ℝ) (N : ℕ) :
    μ.expect (fun i ↦ stoppedBreach P c stop R N [] i 0) ≤
      exp (N * (t * B) ^ 2 - t * (R - D)) := by
  let q := (t * B) ^ 2
  have aux (a : α) (n : ℕ) (h : List α) (i : α) (z : ℝ) :
      stoppedBreach P c stop R n h i z ≤
        exp (n * q + t * (z + (v i - v a) - (R - D))) := by
    have cash (k : ℕ) (j : α) (y : ℝ) : (if R ≤ y then (1 : ℝ) else 0) ≤
        exp (k * q + t * (y + (v j - v a) - (R - D))) := by
      split
      · apply one_le_exp
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (mul_nonneg ht (by linarith [(abs_le.mp (span a j)).1]))
      · exact (exp_pos _).le
    induction n generalizing h i z with
    | zero => rw [stoppedBreach]; exact cash 0 i z
    | succ n ih =>
      rw [stoppedBreach]
      split
      · exact cash _ i z
      let x := n * q + t * (z + (v i - v a) - (R - D))
      refine ((P i).expect_mono _ (exp x •
        (fun j ↦ exp (t * (v j - (P i).expect v)))) ?_).trans ?_
      · intro j
        refine (ih (i :: h) j (z + c i)).trans ?_
        simp only [Pi.smul_apply, smul_eq_mul, ← exp_add]
        unfold x
        rw [show c i = v i - (P i).expect v by linarith [hv i]]
        exact le_of_eq (congrArg exp (by ring))
      · rw [expect_smul, smul_eq_mul]
        refine (mul_le_mul_of_nonneg_left (exp_step (P i) v ht small (bound i))
          (exp_pos x).le).trans ?_
        rw [← exp_add, Nat.cast_succ]
        unfold x q
        exact le_of_eq (congrArg exp (by ring))
  refine (μ.expect_mono _ (fun _ ↦ exp (N * (t * B) ^ 2 - t * (R - D))) ?_).trans
    (expect_const _ _).le
  intro i
  refine (aux i N [] i 0).trans ?_
  unfold q
  exact le_of_eq (congrArg exp (by ring))

/-- Deterministic alternation has zero innovation, yet one unit is attained
with certainty from the high state. A zero endpoint charge would fail. -/
theorem alternating_breach :
    let K := fun i : Bool ↦ FinDist.pure (!i)
    let f := fun i : Bool ↦ if i then (1 : ℝ) else -1
    let w := fun i : Bool ↦ if i then (1 : ℝ) else 0
    (∀ i, f i + ((K i).expect w - w i) = 0) ∧
    (∀ i j, |w j - w i| ≤ 1) ∧
    (∀ i j, 0 < (K i).pmf j → |w j - (K i).expect w| ≤ 0) ∧
    stoppedBreach K f (fun _ _ _ ↦ false) 1 1 [] true 0 = 1 := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; cases i <;> norm_num [expect_pure]
  · intro i j; cases i <;> cases j <;> norm_num
  · intro i j; cases i <;> cases j <;> norm_num [pure_pmf, expect_pure]
  · norm_num [stoppedBreach, expect_pure]

end

end MathEconLib.Probability.FinDist
