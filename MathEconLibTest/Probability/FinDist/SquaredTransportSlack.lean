/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib

/-!
# Squared transport slack on a two-by-two grid

The diagonal plan has two positive-mass cells. The uniform plan has the same payoff marginals
and puts half its mass on the off-diagonal cells. A quadratic potential is tight on the diagonal
and has slack one half off it.
-/

-- The test models and their helper lemmas are local to this module.
set_option linter.privateModule false

open MathEconLib.Probability

noncomputable section

section Pins

variable {I J : Type*} [Fintype I] [Fintype J]
variable (p : FinDist I) (q : FinDist J) (x y : I → ℝ) (u v : J → ℝ) (f g : ℝ → ℝ)
variable (hx : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (x i)) = q.expect (fun j ↦ φ (u j)))
variable (hy : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (y i)) = q.expect (fun j ↦ φ (v j)))
variable (htight : ∀ i ∈ p.support, x i * y i = f (x i) + g (y i))
variable (hub : ∀ j ∈ q.support, u j * v j ≤ f (u j) + g (v j))

example :
    q.expect (fun j ↦ (u j - v j) ^ 2) - p.expect (fun i ↦ (x i - y i) ^ 2) =
      2 * q.expect (fun j ↦ f (u j) + g (v j) - u j * v j) :=
  FinDist.squaredCost_sub_eq_two_mul_expect_slack p q x y u v f g hx hy htight

example :
    q.expect (fun j ↦ (u j - v j) ^ 2) = p.expect (fun i ↦ (x i - y i) ^ 2) ↔
      ∀ j ∈ q.support, u j * v j = f (u j) + g (v j) :=
  FinDist.squaredCost_eq_iff_of_potential p q x y u v f g hx hy htight hub

open scoped Classical in
example {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j ∈ q.support, u j * v j < f (u j) + g (v j) →
      δ ≤ f (u j) + g (v j) - u j * v j) :
    q.probEvent {j | u j * v j < f (u j) + g (v j)} ≤
      (q.expect (fun j ↦ (u j - v j) ^ 2) - p.expect (fun i ↦ (x i - y i) ^ 2)) /
        (2 * δ) :=
  FinDist.probEvent_nontight_le_of_squaredCost_gap p q x y u v f g hx hy htight hub hδ hsep

end Pins

private abbrev Cell := Fin 2 × Fin 2

private def diagonal : FinDist Cell :=
  ⟨fun c ↦ if c.1 = c.2 then 1 / 2 else 0, by
    constructor
    · intro c
      change 0 ≤ (if c.1 = c.2 then (1 / 2 : ℝ) else 0)
      split <;> norm_num
    · norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]⟩

private theorem diagonal_apply (c : Cell) :
    diagonal c = if c.1 = c.2 then 1 / 2 else 0 := rfl

private def uniformPlan : FinDist Cell := FinDist.uniform

private def x (c : Cell) : ℝ := if c.1 = 0 then 0 else 1
private def y (c : Cell) : ℝ := if c.2 = 0 then 0 else 1
private def potential (a : ℝ) : ℝ := a ^ 2 / 2

private theorem marginal_x (φ : ℝ → ℝ) :
    diagonal.expect (fun c ↦ φ (x c)) = uniformPlan.expect (fun c ↦ φ (x c)) := by
  norm_num [diagonal_apply, uniformPlan, FinDist.expect, FinDist.uniform_pmf, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, x]
  ring

private theorem marginal_y (φ : ℝ → ℝ) :
    diagonal.expect (fun c ↦ φ (y c)) = uniformPlan.expect (fun c ↦ φ (y c)) := by
  norm_num [diagonal_apply, uniformPlan, FinDist.expect, FinDist.uniform_pmf, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, y]
  ring

private theorem tight_diagonal (c : Cell) (hc : c ∈ diagonal.support) :
    x c * y c = potential (x c) + potential (y c) := by
  have hm : 0 < diagonal c := (Finset.mem_filter.mp hc).2
  have hd : c.1 = c.2 := by
    by_contra hn
    rw [diagonal_apply, ite_eq_right hn] at hm
    exact (lt_irrefl _ hm)
  rw [show x c = y c by simp [x, y, hd]]
  unfold potential
  ring

private theorem feasible (c : Cell) : x c * y c ≤ potential (x c) + potential (y c) := by
  unfold potential
  nlinarith [sq_nonneg (x c - y c)]

private theorem separated (c : Cell) (h : x c * y c < potential (x c) + potential (y c)) :
    (1 / 2 : ℝ) ≤ potential (x c) + potential (y c) - x c * y c := by
  fin_cases c <;> norm_num [x, y, potential] at h <;> norm_num [x, y, potential]

private theorem diagonal_cost : diagonal.expect (fun c ↦ (x c - y c) ^ 2) = 0 := by
  norm_num [diagonal_apply, FinDist.expect, smul_eq_mul, Fintype.sum_prod_type,
    Fin.sum_univ_two, x, y]

private theorem uniform_cost : uniformPlan.expect (fun c ↦ (x c - y c) ^ 2) = 1 / 2 := by
  norm_num [uniformPlan, FinDist.expect, FinDist.uniform_pmf, smul_eq_mul,
    Fintype.sum_prod_type, Fin.sum_univ_two, x, y]

/-- A plan can tie the optimum with strictly positive slack on a null cell. -/
example :
    (∀ c ∈ diagonal.support, x c * y c = potential (x c) + potential (y c)) ∧
      (0, 1) ∉ diagonal.support ∧
      x (0, 1) * y (0, 1) < potential (x (0, 1)) + potential (y (0, 1)) := by
  have h := FinDist.squaredCost_eq_iff_of_potential diagonal diagonal x y x y potential
    potential (fun _ ↦ rfl) (fun _ ↦ rfl) tight_diagonal (fun c _ ↦ feasible c)
  refine ⟨h.mp rfl, ?_, ?_⟩
  · simp [FinDist.support, diagonal_apply]
  · norm_num [x, y, potential]

/-- The exact cost gap is twice the expected slack of the uniform competitor. -/
example :
    (1 / 2 : ℝ) =
      2 * uniformPlan.expect (fun c ↦ potential (x c) + potential (y c) - x c * y c) := by
  simpa only [diagonal_cost, uniform_cost, sub_zero] using
    FinDist.squaredCost_sub_eq_two_mul_expect_slack diagonal uniformPlan x y x y potential
      potential marginal_x marginal_y tight_diagonal

/-- The slack-mass bound is attained by the uniform competitor. -/
example :
    uniformPlan.probEvent {c | x c * y c < potential (x c) + potential (y c)} ≤ 1 / 2 := by
  have h := FinDist.probEvent_nontight_le_of_squaredCost_gap diagonal uniformPlan x y x y potential
    potential marginal_x marginal_y tight_diagonal (fun c _ ↦ feasible c)
    (δ := 1 / 2) (by norm_num) (fun c _ ↦ separated c)
  norm_num [uniform_cost, diagonal_cost] at h
  exact h

example :
    uniformPlan.probEvent {c | x c * y c < potential (x c) + potential (y c)} = 1 / 2 := by
  norm_num [FinDist.probEvent_eq_sum_ite, uniformPlan, FinDist.uniform_pmf, Fintype.sum_prod_type,
    Fin.sum_univ_two, x, y, potential]
