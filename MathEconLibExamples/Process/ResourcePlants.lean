/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Production with shared resource limits

Each plant chooses a rate in its own capacity interval. A row of A gives
resource use per unit of output, for example capital, water or energy.
Local operating values are measured before internal resource charges.
-/

@[expose] public section

namespace MathEconLibExamples.ResourcePlants

open MathEconLib.Optimization

variable {I R : Type*} [Fintype I]

/-- Keep the individual equipment capacities in the domain when pricing resources. -/
def box (c : I → ℝ) : Set (I → ℝ) := Set.Icc 0 c

/-- A single firm with linear shared resource use and additive plant values. -/
noncomputable def program (v : I → ℝ → ℝ) (A : R → I → ℝ) (b : R → ℝ) :
    ConstrainedProgram (I → ℝ) R Empty where
  objective x := ∑ i, v i (x i)
  ineq j x := b j - ∑ i, A j i * x i
  eq := Empty.elim

variable {c : I → ℝ} {v : I → ℝ → ℝ} {A : R → I → ℝ} {b : R → ℝ}

/-- Local concavity suffices on the retained capacity box. -/
theorem objective_concave (hv : ∀ i, ConcaveOn ℝ (Set.Icc 0 (c i)) (v i)) (A : R → I → ℝ)
    (b : R → ℝ) : ConcaveOn ℝ (box c) (program v A b).objective := by
  refine ⟨convex_Icc 0 c, ?_⟩
  intro x hx y hy a d ha hd h
  simp only [program, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ (hv i).2
    (show x i ∈ Set.Icc 0 (c i) from ⟨hx.1 i, hx.2 i⟩)
    (show y i ∈ Set.Icc 0 (c i) from ⟨hy.1 i, hy.2 i⟩) ha hd h

theorem slack_concave (v : I → ℝ → ℝ) (A : R → I → ℝ) (b : R → ℝ) (c : I → ℝ)
    (j : R) : ConcaveOn ℝ (box c) ((program v A b).ineq j) := by
  refine ⟨convex_Icc 0 c, ?_⟩
  intro x _ y _ a d _ _ h
  have he : ∑ i, A j i * (a * x i + d * y i) =
      a * (∑ i, A j i * x i) + d * (∑ i, A j i * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [program, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
  linarith [congrArg (fun t ↦ t * b j) h]

/-- Positive shared budgets give a strict point even when a plant has zero capacity. -/
theorem strict_zero (hc : 0 ≤ c) (hb : ∀ j, 0 < b j) (v : I → ℝ → ℝ) (A : R → I → ℝ) :
    ∃ z ∈ box c, ∀ j, 0 < (program v A b).ineq j z :=
  ⟨0, ⟨le_rfl, hc⟩, fun j ↦ by simp [program, hb j]⟩

theorem compact (c : I → ℝ) (v : I → ℝ → ℝ) (A : R → I → ℝ) (b : R → ℝ) :
    IsCompact (box c ∩ (program v A b).feasible) := by
  apply isCompact_Icc.inter_right
  have he : (program v A b).feasible =
      ⋂ j, {x | 0 ≤ b j - ∑ i, A j i * x i} := by
    ext x
    simp [ConstrainedProgram.feasible, program]
  rw [he]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const
    (continuous_const.sub (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_apply i)))

theorem continuous_value (hv : ∀ i, ContinuousOn (v i) (Set.Icc 0 (c i)))
    (A : R → I → ℝ) (b : R → ℝ) :
    ContinuousOn (program v A b).objective (box c ∩ (program v A b).feasible) :=
  continuousOn_finsetSum _ fun i _ ↦ (hv i).comp (continuous_apply i).continuousOn
    fun _ hx ↦ ⟨hx.1.1 i, hx.1.2 i⟩

variable [Fintype R]

/-- Total resource charge per unit produced by plant i. -/
noncomputable def charge (A : R → I → ℝ) (p : R → ℝ) (i : I) : ℝ :=
  ∑ j, p j * A j i

theorem split (v : I → ℝ → ℝ) (A : R → I → ℝ) (b p : R → ℝ) (x : I → ℝ) :
    (program v A b).lagrangian p 0 x =
      (∑ j, p j * b j) + ∑ i, (v i (x i) - charge A p i * x i) := by
  simp only [ConstrainedProgram.lagrangian, program, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero,
    mul_sub, Finset.sum_sub_distrib, charge, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun j i ↦ p j * (A j i * x i))]
  ring

variable {p : R → ℝ} {x : I → ℝ}

/-- Pricing the shared limits makes the production decisions independent.
Any tied maximizers are retained. -/
theorem local_iff (hx : x ∈ box c) :
    IsMaxOn ((program v A b).lagrangian p 0) (box c) x ↔
    ∀ i, ∀ t ∈ Set.Icc 0 (c i),
      v i t - charge A p i * t ≤ v i (x i) - charge A p i * x i := by
  classical
  let f := fun i t ↦ v i t - charge A p i * t
  constructor
  · intro h i t ht
    let y := Function.update x i t
    have hy : y ∈ box c := by
      have hu (j : I) : y j ∈ Set.Icc 0 (c j) := by
        by_cases he : j = i
        · subst j; simpa [y] using ht
        · simpa [y, he] using (show x j ∈ Set.Icc 0 (c j) from ⟨hx.1 j, hx.2 j⟩)
      exact ⟨fun j ↦ (hu j).1, fun j ↦ (hu j).2⟩
    have hh : (program v A b).lagrangian p 0 y ≤ (program v A b).lagrangian p 0 x := h hy
    rw [split, split, add_le_add_iff_left] at hh
    have he : (∑ j, f j (y j)) - ∑ j, f j (x j) = f i t - f i (x i) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hj; simp [y, hj]
      · simp
    exact sub_nonpos.mp (he ▸ (show (∑ j, f j (y j)) - ∑ j, f j (x j) ≤ 0 from
      sub_nonpos.mpr hh))
  · intro h y hy
    change (program v A b).lagrangian p 0 y ≤ (program v A b).lagrangian p 0 x
    rw [split, split]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ h i _ ⟨hy.1 i, hy.2 i⟩)

/-- The same plant decisions bound the value of simultaneous resource changes. -/
theorem resource_bound (hx : x ∈ box c ∩ (program v A b).feasible) (hp : ∀ j, 0 ≤ p j)
    (hs : ∀ j, p j * (program v A b).ineq j x = 0)
    (hl : IsMaxOn ((program v A b).lagrangian p 0) (box c) x)
    {d : R → ℝ} {y : I → ℝ} (hy : y ∈ box c ∩ (program v A d).feasible) :
    (program v A d).objective y - (program v A b).objective x ≤
      ∑ j, p j * (d j - b j) := by
  have hu := (program v A d).objective_le_lagrangian 0 hp hy.2
  have hw : (program v A b).lagrangian p 0 y ≤ (program v A b).lagrangian p 0 x := hl hy.1
  rw [(program v A b).lagrangian_eq_objective 0 hs hx.2, split] at hw
  rw [split] at hu
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Capital, water and energy at prices 3, 2 and 1. A plant using two, four
and five units per batch faces a resource charge of nineteen. -/
example : charge (fun j : Fin 3 ↦ fun _ : Unit ↦ if j = 0 then 2 else if j = 1 then 4 else 5)
    (fun j ↦ if j = 0 then 3 else if j = 1 then 2 else 1) () = 19 := by
  norm_num [charge, Fin.sum_univ_succ]

end MathEconLibExamples.ResourcePlants
