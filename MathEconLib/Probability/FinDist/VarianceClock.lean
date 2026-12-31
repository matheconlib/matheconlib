/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

/-!
# Reserve crossings on a conditional variance clock

At state i, pay the current excess cost and charge the conditional variance
of the next potential. The linear boundary uses the realized sum of these
predictable charges. The same probability bound holds over all finite
horizons, including when the chain visits deterministic rows.
-/

namespace MathEconLib.Probability.FinDist

open Real

variable {α : Type*} [Fintype α] {P : α → FinDist α} {c v : α → ℝ}

@[expose] public noncomputable section

/-- One period of the variance clock, known before the next draw. -/
def clockCharge (P : α → FinDist α) (v : α → ℝ) (i : α) : ℝ :=
  (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2

/-- Probability of reaching R by date n, starting from balance z.
The running balance deducts t times the accumulated conditional variance. -/
def clockCrossing (P : α → FinDist α) (c v : α → ℝ) (t R : ℝ) : ℕ → α → ℝ → ℝ
  | 0, _, z => if R ≤ z then 1 else 0
  | n + 1, i, z => if R ≤ z then 1 else
      (P i).expect fun j ↦ clockCrossing P c v t R n j (z + c i - t * clockCharge P v i)

/-- Conditional exponential compensation with a local quadratic remainder.
The bound is required only on edges of positive mass. -/
theorem clockCharge_exp (i : α) {t : ℝ}
    (small : ∀ j, 0 < (P i).pmf j → |t * (v j - (P i).expect v)| ≤ 1) :
    (P i).expect (fun j ↦ exp (t * (v j - (P i).expect v))) ≤
      exp (t ^ 2 * clockCharge P v i) := by
  let u := fun j ↦ v j - (P i).expect v
  have hu : (P i).expect u = 0 := by unfold u; rw [expect_sub, expect_const, sub_self]
  refine ((P i).expect_mono_of_support _
    ((fun _ ↦ (1 : ℝ)) + t • u + t ^ 2 • (fun j ↦ u j ^ 2)) ?_).trans ?_
  · intro j hj
    have h := (le_abs_self _).trans
      (abs_exp_sub_one_sub_id_le (small j (Finset.mem_filter.mp hj).2))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
    linarith only [h]
  · rw [expect_add, expect_add, expect_const, expect_smul, expect_smul, hu, smul_zero,
      add_zero, add_comm, smul_eq_mul]
    exact add_one_le_exp _

/-- First-passage bound for the linear boundary D + x + t times elapsed
variance. No stationary initial law or deterministic variance budget is needed. -/
theorem clockCrossing_le (μ : FinDist α)
    (hv : ∀ i, c i = v i - (P i).expect v)
    {D t : ℝ} (span : ∀ i j, |v j - v i| ≤ D)
    (ht : 0 ≤ t) (small : ∀ i j, 0 < (P i).pmf j → |t * (v j - (P i).expect v)| ≤ 1)
    (x : ℝ) (N : ℕ) :
    μ.expect (fun i ↦ clockCrossing P c v t (D + x) N i 0) ≤ exp (-(t * x)) := by
  have aux (a : α) (n : ℕ) (i : α) (z : ℝ) :
      clockCrossing P c v t (D + x) n i z ≤ exp (t * (z + (v i - v a) - x)) := by
    induction n generalizing i z with
    | zero =>
      rw [clockCrossing]
      split
      · exact one_le_exp (mul_nonneg ht (by linarith [(abs_le.mp (span a i)).1]))
      · exact (exp_pos _).le
    | succ n ih =>
      rw [clockCrossing]
      split
      · exact one_le_exp (mul_nonneg ht (by linarith [(abs_le.mp (span a i)).1]))
      let y := t * (z + (v i - v a) - x) - t ^ 2 * clockCharge P v i
      refine ((P i).expect_mono _ (exp y •
        (fun j ↦ exp (t * (v j - (P i).expect v)))) ?_).trans ?_
      · intro j
        refine (ih j _).trans ?_
        simp only [Pi.smul_apply, smul_eq_mul, ← exp_add]
        unfold y
        rw [hv]
        exact le_of_eq (congrArg exp (by ring))
      · rw [expect_smul, smul_eq_mul]
        refine (mul_le_mul_of_nonneg_left (clockCharge_exp i (small i))
          (exp_pos y).le).trans ?_
        rw [← exp_add]
        unfold y
        rw [sub_add_cancel]
  refine (μ.expect_mono _ (fun _ ↦ exp (-(t * x))) ?_).trans (expect_const _ _).le
  intro i
  simpa using aux i N i 0

/-- Even the supremum of first-passage probabilities over all monitoring
horizons has the same bound. -/
theorem clockCrossing_anytime (μ : FinDist α)
    (hv : ∀ i, c i = v i - (P i).expect v)
    {D t : ℝ} (span : ∀ i j, |v j - v i| ≤ D)
    (ht : 0 ≤ t) (small : ∀ i j, 0 < (P i).pmf j → |t * (v j - (P i).expect v)| ≤ 1)
    (x : ℝ) :
    (⨆ n : ℕ, μ.expect fun i ↦ clockCrossing P c v t (D + x) n i 0) ≤ exp (-(t * x)) :=
  ciSup_le (clockCrossing_le μ hv span ht small x)

end

end MathEconLib.Probability.FinDist
