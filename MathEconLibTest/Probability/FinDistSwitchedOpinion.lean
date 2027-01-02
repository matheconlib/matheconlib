/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib

/-! An intermittent peer-averaging client using the public library import. -/

open MathEconLib.Probability FinDist
open scoped BigOperators

namespace MathEconLibTest.SwitchedOpinion

public noncomputable def fair3 : FinDist (Fin 3) :=
  ⟨fun _ => 1/3, fun _ => by norm_num, by norm_num [Fin.sum_univ_succ]⟩

public noncomputable def ab : FinDist (Fin 3) :=
  ⟨fun i => if i = 2 then 0 else 1/2, fun i => by fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

public noncomputable def bc : FinDist (Fin 3) :=
  ⟨fun i => if i = 0 then 0 else 1/2, fun i => by fin_cases i <;> norm_num,
    by norm_num [Fin.sum_univ_succ]⟩

public noncomputable def rows (t : ℕ) (i : Fin 3) : FinDist (Fin 3) :=
  if t = 0 then (if i = 2 then pure 2 else ab) else (if i = 0 then pure 0 else bc)

private theorem fair_pmf (i : Fin 3) : fair3 i = 1/3 := rfl
private theorem ab_pmf (i : Fin 3) : ab i = if i = 2 then 0 else 1/2 := rfl
private theorem bc_pmf (i : Fin 3) : bc i = if i = 0 then 0 else 1/2 := rfl

private theorem fair_expect (x : Fin 3 → ℝ) : fair3.expect x = (x 0+x 1+x 2)/3 := by
  rw [expect_eq_sum]
  norm_num [Fin.sum_univ_succ, fair_pmf, smul_eq_mul]
  ring

private theorem ab_expect (x : Fin 3 → ℝ) : ab.expect x = (x 0+x 1)/2 := by
  rw [expect_eq_sum]
  norm_num [Fin.sum_univ_succ,ab_pmf,smul_eq_mul]
  ring

private theorem bc_expect (x : Fin 3 → ℝ) : bc.expect x = (x 1+x 2)/2 := by
  rw [expect_eq_sum]
  norm_num [Fin.sum_univ_succ,bc_pmf,smul_eq_mul]
  ring

public theorem stationary_rows (t : ℕ) : finMixture fair3 (rows t) = fair3 := by
  apply FinDist.ext
  intro i
  rw [finMixture_pmf]
  by_cases ht : t = 0
  · fin_cases i <;> norm_num [Fin.sum_univ_succ,rows,ht,
      fair_pmf,ab_pmf,bc_pmf,pure_pmf]
  · fin_cases i <;> norm_num [Fin.sum_univ_succ,rows,ht,
      fair_pmf,ab_pmf,bc_pmf,pure_pmf]

public theorem diagonal_rows (t : ℕ) (i : Fin 3) : (1:ℝ)/2 ≤ (rows t i).pmf i := by
  by_cases ht : t = 0 <;> fin_cases i <;>
    norm_num [rows,ht,ab_pmf,bc_pmf,pure_pmf]

/-- Vector-valued opinions also preserve their common mean. -/
public theorem vector_mean (x : Fin 3 → Fin 2 → ℝ) (m : ℕ) :
    fair3.expect (opinionTrace rows x m) = fair3.expect x :=
  expect_opinionTrace _ _ _ _ fun t _ => stationary_rows t

private theorem spread0 (x : Fin 3 → ℝ) :
    opinionSpread fair3 (rows 0) x = (x 0-x 1)^2/6 := by
  norm_num [opinionSpread,fair_expect,rows,ab_expect,expect_pure]
  ring

private theorem spread1 (x : Fin 3 → ℝ) :
    opinionSpread fair3 (rows 1) x = (x 1-x 2)^2/6 := by
  norm_num [opinionSpread,fair_expect,rows,bc_expect,expect_pure]
  ring

public theorem aggregate_gap (x : Fin 3 → ℝ) (hx : fair3.expect x = 0) :
    (1/2)*opinionMoment fair3 x ≤
      ∑ t ∈ Finset.range 2, opinionSpread fair3 (rows t) x := by
  rw [fair_expect] at hx
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    spread0,spread1,opinionMoment,fair_expect]
  have h : x 2 = -x 0-x 1 := by linarith
  rw [h]
  nlinarith [sq_nonneg (x 1)]

public theorem zero_instantaneous_gap :
    ∀ t < 2, ∃ x : Fin 3 → ℝ, fair3.expect x = 0 ∧
      0 < opinionMoment fair3 x ∧ opinionSpread fair3 (rows t) x = 0 := by
  intro t ht
  interval_cases t
  · refine ⟨![1,1,-2],?_,?_,?_⟩ <;> norm_num [fair_expect,opinionMoment,spread0]
  · refine ⟨![-2,1,1],?_,?_,?_⟩ <;> norm_num [fair_expect,opinionMoment,spread1]

/-- The generic block theorem genuinely applies when each single step fails
to mix: it guarantees a contraction by 11/12 for the two switching rows. -/
public theorem portable_bound (x : Fin 3 → ℝ) (hx : fair3.expect x = 0) :
    opinionMoment fair3 (opinionTrace rows x 2) ≤ (11/12)*opinionMoment fair3 x := by
  have h := opinionTrace_block_contraction fair3 rows x 2 (1/2) (1/2)
    (by norm_num) (fun t _ => stationary_rows t) (fun t _ i => diagonal_rows t i)
    hx aggregate_gap
  norm_num at h
  linarith

private theorem trace2 (x : Fin 3 → ℝ) :
    opinionTrace rows x 2 = ![(x 0+x 1)/2, ((x 0+x 1)/2+x 2)/2,
      ((x 0+x 1)/2+x 2)/2] := by
  funext i
  fin_cases i <;> norm_num [opinionTrace,rows,ab_expect,bc_expect,expect_pure]

/-- Actual optimal factor 1/4 over this alternating pair of row systems. -/
public theorem sharp_bound (x : Fin 3 → ℝ) (hx : fair3.expect x = 0) :
    opinionMoment fair3 (opinionTrace rows x 2) ≤ (1/4)*opinionMoment fair3 x := by
  rw [fair_expect] at hx
  rw [trace2,opinionMoment,opinionMoment,fair_expect,fair_expect]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, one_div]
  have h : x 2 = -x 0-x 1 := by linarith
  rw [h]
  nlinarith [sq_nonneg (x 0-x 1)]

public theorem sharp_attained :
    let x : Fin 3 → ℝ := ![-1,-1,2]
    fair3.expect x = 0 ∧ 0 < opinionMoment fair3 x ∧
      opinionMoment fair3 (opinionTrace rows x 2) = (1/4)*opinionMoment fair3 x := by
  norm_num [opinionMoment,fair_expect,trace2]

/-- Deterministic swap transports a locally constant opinion into the
next locally constant direction; there is no diagonal mass on two rows. -/
public noncomputable def swap02 (i : Fin 3) : FinDist (Fin 3) :=
  pure (if i = 0 then 2 else if i = 2 then 0 else 1)

public noncomputable def noDiagonal (t : ℕ) (i : Fin 3) : FinDist (Fin 3) :=
  if t = 1 then swap02 i else rows t i

public theorem noDiagonal_stationary (t : ℕ) :
    finMixture fair3 (noDiagonal t) = fair3 := by
  by_cases ht : t = 1
  · apply FinDist.ext
    intro i
    rw [finMixture_pmf]
    fin_cases i <;> norm_num [noDiagonal,ht,swap02,Fin.sum_univ_succ,fair_pmf,pure_pmf]
  · have h : noDiagonal t = rows t := by
      funext i
      simp [noDiagonal,ht]
    rw [h]
    exact stationary_rows t

private theorem swapSpread (x : Fin 3 → ℝ) : opinionSpread fair3 swap02 x = 0 := by
  simp [opinionSpread,swap02,expect_pure,expect_const]

/-- Even with aggregate excitation and a common stationary law, the block
may do no work if the positive diagonal hypothesis is dropped. -/
public theorem noDiagonal_gap (x : Fin 3 → ℝ) (hx : fair3.expect x = 0) :
    (1/2)*opinionMoment fair3 x ≤
      ∑ t ∈ Finset.range 3, opinionSpread fair3 (noDiagonal t) x := by
  have h0 : noDiagonal 0 = rows 0 := by funext i; simp [noDiagonal]
  have h1 : noDiagonal 1 = swap02 := by funext i; simp [noDiagonal]
  have h2 : noDiagonal 2 = rows 1 := by funext i; simp [noDiagonal,rows]
  simpa [Finset.sum_range_succ,h0,h1,h2,swapSpread] using aggregate_gap x hx


public theorem noDiagonal_zero_self : (noDiagonal 1 0).pmf 0 = 0 := by
  norm_num [noDiagonal,swap02,pure_pmf]

public theorem noDiagonal_failure :
    let x : Fin 3 → ℝ := ![1,1,-2]
    fair3.expect x = 0 ∧ 0 < opinionMoment fair3 x ∧
      opinionMoment fair3 (opinionTrace noDiagonal x 3) = opinionMoment fair3 x := by
  norm_num [opinionMoment,fair_expect,opinionTrace,noDiagonal,rows,swap02,
    ab_expect,bc_expect,expect_pure]

end MathEconLibTest.SwitchedOpinion
