/-
Copyright (c) 2026 Sven Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson, Bo Cowgill
-/
module

import MathEconLib

/-!
# Tests for stationary energy

A one-way transition from a transient state need not preserve a function harmonic
on the stationary support. Two absorbing classes need not share a common value.
-/

-- This regression-only module intentionally exports no declarations.
set_option linter.privateModule false

open MathEconLib.Probability FinDist Filter Topology

-- All mass stays at false. The transition true → false changes the value.
example :
    let P : Bool → FinDist Bool := fun _ ↦ FinDist.pure false
    let μ := FinDist.pure false
    let v : Bool → ℝ := fun i ↦ if i then 1 else 0
    finMixture μ P = μ ∧ (∀ i, 0 < μ.pmf i → (P i).expect v = v i) ∧
      0 < (P true).pmf false ∧ v false ≠ v true := by
  intro P μ v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [P, μ]
  · intro i
    cases i <;> simp [P, μ, expect_pure]
  · simp [P]
  · simp [v]

-- A potential need not be unique up to a single additive constant.
example (v : Bool → ℝ) (h : v false ≠ v true) :
    (∀ i, (FinDist.pure i).expect v = v i) ∧ ¬ ∃ c, ∀ i, v i = c := by
  refine ⟨fun i ↦ expect_pure i v, ?_⟩
  rintro ⟨_, hc⟩
  exact h ((hc false).trans (hc true).symm)

section PublicAPI

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}

example (hμ : finMixture μ P = μ) (v : α → ℝ) :
    μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - v i) ^ 2) =
      2 * μ.expect (fun i ↦ v i * (v i - (P i).expect v)) :=
  stationary_energy hμ v

example (hμ : finMixture μ P = μ) {v : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → (P i).expect v = v i)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) : v j = v i :=
  eq_on_stationary_edges_of_harmonic hμ hv hi hij

example (hμ : finMixture μ P = μ) {r v w : α → ℝ} {g : ℝ}
    (hv : ∀ i, 0 < μ.pmf i → r i + ((P i).expect v - v i) = g)
    (hw : ∀ i, 0 < μ.pmf i → r i + ((P i).expect w - w i) = g)
    {i j : α} (hi : 0 < μ.pmf i) (hij : 0 < (P i).pmf j) :
    v j - v i = w j - w i :=
  poisson_increment_eq hμ hv hw hi hij

example (hμ : finMixture μ P = μ) {r v w : α → ℝ} {g : ℝ}
    (hv : ∀ i, 0 < μ.pmf i → r i + ((P i).expect v - v i) = g)
    (hw : ∀ i, 0 < μ.pmf i → r i + ((P i).expect w - w i) = g) :
    μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) =
      μ.expect (fun i ↦ (P i).expect fun j ↦ (w j - (P i).expect w) ^ 2) :=
  poisson_variance_eq hμ hv hw

end PublicAPI

section TwoClosedClasses

private noncomputable def row (i : Fin 4) : FinDist (Fin 4) :=
  ⟨fun j ↦ if i.val / 2 = j.val / 2 then (1 : ℝ) / 2 else 0,
    by
      intro j
      change 0 ≤ if i.val / 2 = j.val / 2 then (1 : ℝ) / 2 else 0
      split <;> norm_num,
    by fin_cases i <;> norm_num [Fin.sum_univ_succ]⟩

private theorem row_apply (i j : Fin 4) :
    row i j = if i.val / 2 = j.val / 2 then (1 : ℝ) / 2 else 0 := rfl

private noncomputable def law : FinDist (Fin 4) := FinDist.uniform

private noncomputable def reward (i : Fin 4) : ℝ := if i.val % 2 = 0 then 1 else -1

private noncomputable def v (i : Fin 4) : ℝ := if i.val % 2 = 0 then 0 else -2

private noncomputable def w (i : Fin 4) : ℝ := v i + if i.val < 2 then 0 else 5

private theorem law_stationary : finMixture law row = law := by
  apply FinDist.ext
  intro j
  rw [finMixture_pmf]
  fin_cases j <;> norm_num [law, uniform_pmf, row_apply, Fin.sum_univ_succ]

private theorem v_poisson (i : Fin 4) (_ : 0 < law.pmf i) :
    reward i + ((row i).expect v - v i) = 0 := by
  fin_cases i <;> norm_num [reward, row_apply, v, expect_eq_sum, smul_eq_mul, Fin.sum_univ_succ]

private theorem w_poisson (i : Fin 4) (_ : 0 < law.pmf i) :
    reward i + ((row i).expect w - w i) = 0 := by
  fin_cases i <;> norm_num [reward, row_apply, v, w, expect_eq_sum, smul_eq_mul, Fin.sum_univ_succ]

-- The two Poisson solutions have different offsets on their two closed classes.
example : ¬ ∃ c : ℝ, ∀ i, w i = v i + c := by
  rintro ⟨c, hc⟩
  have h₀ := hc 0
  have h₂ := hc 2
  norm_num [w, v] at h₀ h₂
  linarith

-- Apply the general variance theorem to the actual stationary chain.
private theorem variance_eq_one :
    law.expect (fun i ↦ (row i).expect fun j ↦ (v j - (row i).expect v) ^ 2) = 1 ∧
    law.expect (fun i ↦ (row i).expect fun j ↦ (w j - (row i).expect w) ^ 2) = 1 := by
  have hvw := poisson_variance_eq law_stationary v_poisson w_poisson
  have hv : law.expect (fun i ↦ (row i).expect fun j ↦ (v j - (row i).expect v) ^ 2) = 1 := by
    norm_num [law, uniform_pmf, row_apply, v, expect_eq_sum, smul_eq_mul, Fin.sum_univ_succ]
  exact ⟨hv, hvw.symm.trans hv⟩

private noncomputable def secondMoment : ℕ → Fin 4 → ℝ → ℝ :=
  Nat.rec (fun _ z ↦ z ^ 2) (fun _ f i z ↦ (row i).expect fun j ↦ f j (z + reward i))

-- The rate is one using w. The smaller span of v gives an RMS error bound of two
-- for the same variance, expressed using w.
example :
    Tendsto (fun n : ℕ ↦ law.expect (fun i ↦ secondMoment n i 0) / n) atTop (𝓝 1) ∧
    ∀ n : ℕ, |√(law.expect fun i ↦ secondMoment n i 0) -
      √(n * law.expect fun i ↦ (row i).expect fun j ↦ (w j - (row i).expect w) ^ 2)| ≤ 2 := by
  refine ⟨?_, ?_⟩
  · simpa only [variance_eq_one.2] using
      reward_variance_rate law_stationary w_poisson secondMoment (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  · intro n
    have span (i j : Fin 4) (_ : 0 < law.pmf i) (_ : 0 < law.pmf j) : |v j - v i| ≤ 2 := by
      fin_cases i <;> fin_cases j <;> norm_num [v]
    rw [← poisson_variance_eq law_stationary v_poisson w_poisson]
    exact reward_rms_error law_stationary v_poisson (D := 2) (by norm_num)
      span secondMoment (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) n

example : |w 2 - w 1| = 7 := by norm_num [w, v]

end TwoClosedClasses
