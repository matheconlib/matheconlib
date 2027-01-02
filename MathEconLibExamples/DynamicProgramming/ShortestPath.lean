/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.ShortestPath
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## Consumer: job search with eventual exit

Two states: `0` is exited (absorbing, no further cost) and `1` is searching.
Each period of search costs `κ > 0` and exits with probability `p ∈ (0, 1]`.
The certificate is `V 1 = 1 / p` (the expected number of search periods)
with unit cost; the value is `-κ / p`. Loan workout and inventory depletion
have the same shape — a positive per-period exit/depletion chance bounded
below off an absorbing state — and are named consumers of the same
certificate, not separate builds. -/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman



section JobSearch

/-- Job search: state `0` exited, state `1` searching; the single action
keeps searching, pays cost `κ`, and exits with probability `p`. -/
def jobSearch (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : Model (Fin 2) (Fin 1) where
  menu := fun _ => {0}
  available := fun _ => Finset.singleton_nonempty 0
  reward := fun s _ => if s = 1 then -κ else 0
  row := fun s _ => if s = 1 then
    FinDist.mixture ⟨p, hp0.le, hp1⟩ (FinDist.pure 0) (FinDist.pure 1)
    else FinDist.pure 0

/-- The drift certificate for job search: expected exit time `1 / p` at the
searching state, unit cost per period. The drift holds with equality. -/
def jobSearchCertificate (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    DriftCertificate (jobSearch κ p hp0 hp1) where
  exit := {0}
  potential := fun s => if s = 1 then p⁻¹ else 0
  cost := fun s => if s = 1 then 1 else 0
  exit_absorbing := by
    intro s hs a _
    have hs0 : s = 0 := Finset.mem_singleton.mp hs
    rw [hs0]
    rfl
  exit_reward := by
    intro s hs a _
    have hs0 : s = 0 := Finset.mem_singleton.mp hs
    rw [hs0]
    rfl
  potential_exit := by
    intro s hs
    have hs0 : s = 0 := Finset.mem_singleton.mp hs
    rw [hs0]
    rfl
  potential_pos := by
    intro s hs
    have hs1 : s = 1 := by
      fin_cases s
      · exact absurd (Finset.mem_singleton_self 0) hs
      · rfl
    rw [hs1]
    change 0 < p⁻¹
    exact inv_pos.mpr hp0
  cost_pos := by
    intro s hs
    have hs1 : s = 1 := by
      fin_cases s
      · exact absurd (Finset.mem_singleton_self 0) hs
      · rfl
    rw [hs1]
    change (0 : ℝ) < 1
    exact one_pos
  drift := by
    intro s hs a _
    have hs1 : s = 1 := by
      fin_cases s
      · exact absurd (Finset.mem_singleton_self 0) hs
      · rfl
    rw [hs1]
    change (FinDist.mixture ⟨p, hp0.le, hp1⟩ (FinDist.pure 0) (FinDist.pure 1)).expect
        (fun s => if s = 1 then p⁻¹ else 0) ≤ p⁻¹ - 1
    have h0 : (if (0 : Fin 2) = 1 then p⁻¹ else 0) = 0 := by simp
    have h1 : (if (1 : Fin 2) = 1 then p⁻¹ else 0) = p⁻¹ := by simp
    rw [FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure, h0, h1]
    simp only [smul_eq_mul, mul_zero, zero_add]
    have hfin : (1 - p) * p⁻¹ = p⁻¹ - 1 := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hp0.ne']
    exact le_of_eq hfin

/-- The job-search value: no cost once exited, `-κ / p` while searching. -/
def jobSearchValue (κ p : ℝ) : Fin 2 → ℝ := fun s => if s = 1 then -κ / p else 0

/-- The exhibited job-search value solves its Bellman equation. -/
theorem jobSearch_bellman (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    bellman (jobSearch κ p hp0 hp1) 1 (jobSearchValue κ p) = jobSearchValue κ p := by
  funext s
  have h01 : s = 0 ∨ s = 1 := by
    fin_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h01 with rfl | rfl
  · exact (jobSearchCertificate κ p hp0 hp1).bellman_apply_of_mem_exit
      (M := jobSearch κ p hp0 hp1) (Finset.mem_singleton_self 0)
  · obtain ⟨a, ha, he⟩ :=
      attained (jobSearch κ p hp0 hp1) 1 (jobSearchValue κ p) 1
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    rw [he, ha0]
    change (jobSearch κ p hp0 hp1).reward 1 0 + (1 : ℝ) *
        ((jobSearch κ p hp0 hp1).row 1 0).expect (jobSearchValue κ p)
      = jobSearchValue κ p 1
    rw [one_mul]
    change -κ + (FinDist.mixture ⟨p, hp0.le, hp1⟩ (FinDist.pure 0)
      (FinDist.pure 1)).expect (jobSearchValue κ p) = -κ / p
    have hv0 : jobSearchValue κ p 0 = 0 := by simp [jobSearchValue]
    have hv1 : jobSearchValue κ p 1 = -κ / p := by simp [jobSearchValue]
    rw [FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure, hv0, hv1]
    simp only [smul_eq_mul, mul_zero, zero_add]
    have hp : p ≠ 0 := hp0.ne'
    field_simp
    ring

/-- Job search, uniqueness as a corollary of the certificate: any pinned
solution is the exhibited value. -/
theorem jobSearch_unique (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) {u : Fin 2 → ℝ}
    (hu : bellman (jobSearch κ p hp0 hp1) 1 u = u)
    (hu0 : ∀ s ∈ (jobSearchCertificate κ p hp0 hp1).exit, u s = 0) :
    u = jobSearchValue κ p :=
  (jobSearchCertificate κ p hp0 hp1).eq_of_solves (M := jobSearch κ p hp0 hp1) hu hu0
    (jobSearch_bellman κ p hp0 hp1)
    (by intro s hs; have hs0 : s = 0 := Finset.mem_singleton.mp hs; rw [hs0]; rfl)

/-- Job search, residual bound as a corollary: a trial table whose residual
at the searching state is at most `ε` has value error at most `ε / p` there. -/
theorem jobSearch_residual (κ p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) {v : Fin 2 → ℝ}
    (hv0 : ∀ s ∈ (jobSearchCertificate κ p hp0 hp1).exit, v s = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hres : |bellman (jobSearch κ p hp0 hp1) 1 v 1 - v 1| ≤ ε) :
    |jobSearchValue κ p 1 - v 1| ≤ ε * p⁻¹ := by
  have key := (jobSearchCertificate κ p hp0 hp1).abs_sub_le (M := jobSearch κ p hp0 hp1)
    (u := jobSearchValue κ p) (v := v) (ε := ε) (jobSearch_bellman κ p hp0 hp1)
    (by intro s hs; have hs0 : s = 0 := Finset.mem_singleton.mp hs; rw [hs0]; rfl)
    hv0 hε
    (by
      intro s hs
      have hs1 : s = 1 := by
        fin_cases s
        · exact absurd (Finset.mem_singleton_self 0) hs
        · rfl
      rw [hs1]
      have hcost : (jobSearchCertificate κ p hp0 hp1).cost 1 = 1 := by
        simp [jobSearchCertificate]
      rw [hcost, mul_one]
      exact hres) 1
  exact key

/-- Sharpness: the zero trial table has residual exactly `κ` at the
searching state, and its value error is exactly `κ * p⁻¹` — the residual
bound of `DriftCertificate.abs_sub_le` is attained. -/
theorem jobSearch_sharp (κ p : ℝ) (hκ : 0 < κ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    |bellman (jobSearch κ p hp0 hp1) 1 (0 : Fin 2 → ℝ) 1 - (0 : Fin 2 → ℝ) 1| = κ ∧
    |jobSearchValue κ p 1 - (0 : Fin 2 → ℝ) 1| = κ * p⁻¹ := by
  constructor
  · obtain ⟨a, ha, he⟩ := attained (jobSearch κ p hp0 hp1) 1 (0 : Fin 2 → ℝ) 1
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    rw [he, ha0]
    change |(jobSearch κ p hp0 hp1).reward 1 0 + (1 : ℝ) *
        ((jobSearch κ p hp0 hp1).row 1 0).expect (0 : Fin 2 → ℝ) - 0| = κ
    rw [sub_zero, one_mul]
    change |-κ + (FinDist.mixture ⟨p, hp0.le, hp1⟩ (FinDist.pure 0)
      (FinDist.pure 1)).expect (0 : Fin 2 → ℝ)| = κ
    rw [FinDist.expect_mixture, FinDist.expect_pure, FinDist.expect_pure]
    simp only [Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
    rw [abs_neg, abs_of_pos hκ]
  · change |-κ / p - 0| = κ * p⁻¹
    rw [sub_zero, abs_div, abs_neg, abs_of_pos hκ, abs_of_pos hp0, div_eq_mul_inv]

end JobSearch

/-! ## Counterexample: the drift premise is load-bearing

One state, one action, no reward, and a self-loop with continuation
probability one. Every table solves the Bellman equation, so uniqueness
fails outright; and no drift certificate with empty exit set exists — the
expected potential cannot drop along a self-loop. A certificate does exist
with the state declared an exit, but only by pinning its value to zero by
fiat, which is exactly the work the drift condition refuses to let us skip. -/

section Counterexample

/-- The one-state self-loop with zero reward. -/
def loopModel : Model (Fin 1) (Fin 1) where
  menu := fun _ => {0}
  available := fun _ => Finset.singleton_nonempty 0
  reward := fun _ _ => 0
  row := fun s _ => FinDist.pure s

/-- Every table solves the self-loop Bellman equation. -/
theorem loopModel_bellman (v : Fin 1 → ℝ) : bellman loopModel 1 v = v := by
  funext s
  obtain ⟨a, ha, he⟩ := attained loopModel 1 v s
  rw [he]
  change loopModel.reward s a + (1 : ℝ) * (loopModel.row s a).expect v = v s
  change (0 : ℝ) + (1 : ℝ) * (FinDist.pure s).expect v = v s
  rw [FinDist.expect_pure]
  simp

/-- Uniqueness fails: the zero table and the constant-one table are two
distinct finite solutions. -/
theorem loopModel_two_solutions :
    ∃ u w : Fin 1 → ℝ, bellman loopModel 1 u = u ∧ bellman loopModel 1 w = w ∧ u ≠ w :=
  ⟨0, 1, loopModel_bellman 0, loopModel_bellman 1, by
    intro h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply, Pi.one_apply] at h0
    exact zero_ne_one h0⟩

/-- No drift certificate with empty exit set exists for the self-loop:
along the self-loop the expected potential equals the potential, so the
drift inequality would force `cost ≤ 0`. -/
theorem loopModel_no_certificate :
    ¬ ∃ C : DriftCertificate loopModel, C.exit = ∅ := by
  rintro ⟨C, hC⟩
  have hs : (0 : Fin 1) ∉ C.exit := by
    rw [hC]
    exact Finset.notMem_empty 0
  have ha : (0 : Fin 1) ∈ loopModel.menu 0 := Finset.mem_singleton_self 0
  have hdrift := C.drift 0 hs 0 ha
  have hrow : loopModel.row 0 0 = FinDist.pure 0 := rfl
  rw [hrow, FinDist.expect_pure] at hdrift
  have hcost := C.cost_pos 0 hs
  linarith only [hdrift, hcost]

/-- A certificate for the self-loop exists only by declaring the state an
exit — pinning the value by fiat, with the drift conditions vacuous. -/
theorem loopModel_certificate_pins :
    ∃ C : DriftCertificate loopModel, C.exit = {0} := by
  exact ⟨{ exit := {0}
           potential := 0
           cost := 0
           exit_absorbing := fun s _ a _ => rfl
           exit_reward := fun s _ a _ => rfl
           potential_exit := fun s _ => rfl
           potential_pos := by
             intro s hs
             rw [Fin.fin_one_eq_zero s] at hs
             exact (hs (Finset.mem_singleton_self 0)).elim
           cost_pos := by
             intro s hs
             rw [Fin.fin_one_eq_zero s] at hs
             exact (hs (Finset.mem_singleton_self 0)).elim
           drift := by
             intro s hs
             rw [Fin.fin_one_eq_zero s] at hs
             exact (hs (Finset.mem_singleton_self 0)).elim }, rfl⟩

end Counterexample

end MathEconLib.DynamicProgramming.StochasticBellman

end
