/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Trade.SymmetricMR
public import MathEconLibExamples.Trade.Identification
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Structural gravity with given nominal incomes

Anderson and van Wincoop (2003), *Gravity with Gravitas*, equations (9)–(13),
derive the resistance system. Here costs are positive and symmetric for the
one-index reduction. Rectangular flow existence and uniqueness need no symmetry.
The log cost specification in (18)–(20) motivates the final exact recovery result.
Estimation and empirical border effects are outside this example.

## References

James E. Anderson and Eric van Wincoop (2003), *Gravity with Gravitas:
A Solution to the Border Puzzle*, *American Economic Review* **93**(1), 170–192.
[DOI: 10.1257/000282803321455214](https://doi.org/10.1257/000282803321455214).
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade

/-- Positive, balanced margins and a positive kernel determine one bilateral flow table. -/
theorem existsUnique_gravity_table {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] {Y : I → ℝ} {E : J → ℝ} {K : I → J → ℝ}
    (hy : ∀ i, 0 < Y i) (he : ∀ j, 0 < E j) (hk : ∀ i j, 0 < K i j)
    (hbal : (∑ i, Y i) = ∑ j, E j) : ∃! X, Gravity X K ∧ Margins X Y E := by
  obtain ⟨X, hX, hm⟩ := exists_gravity_margins hy he hk hbal
  refine ⟨X, ⟨hX, hm⟩, ?_⟩
  rintro Z ⟨hZ, hz⟩
  exact hZ.unique hX (fun i j => (hk i j).le) (fun i => (hz.1 i).trans (hm.1 i).symm)
    (fun j => (hz.2 j).trans (hm.2 j).symm)

namespace AVW
variable {I : Type*} [Fintype I] [Nonempty I]
variable {Y P : I → ℝ} {τ : I → I → ℝ} {σ : ℝ}

/-- One differentiated good per region, trade elasticity σ−1. -/
def kernel (σ : ℝ) (τ : I → I → ℝ) (i j : I) := τ i j ^ (1 - σ)

/-- Multilateral resistance in the units of the kernel. -/
def powerIndex (σ : ℝ) (P : I → ℝ) (i : I) := P i ^ (1 - σ)

/-- Inward and outward multilateral resistance coincide and expenditures equal incomes. -/
def Equilibrium (Y : I → ℝ) (τ : I → I → ℝ) (σ : ℝ) (P : I → ℝ) : Prop :=
  (∀ i, 0 < P i) ∧ Resistance Y Y (∑ i, Y i) (kernel σ τ)
    (powerIndex σ P) (powerIndex σ P)

/-- Sales from origin i to destination j, including domestic sales when i = j. -/
def trade (Y : I → ℝ) (τ : I → I → ℝ) (σ : ℝ) (P : I → ℝ) (i j : I) :=
  Y i * Y j / (∑ k, Y k) * (τ i j / (P i * P j)) ^ (1 - σ)

/-- Symmetric costs pin down a unique positive vector of resistance indices in levels. -/
theorem existsUnique_equilibrium (hy : ∀ i, 0 < Y i) (ht : ∀ i j, 0 < τ i j)
    (hs : ∀ i j, τ i j = τ j i) (hσ : 1 < σ) :
    ∃! P, Equilibrium Y τ σ P := by
  have hw := Finset.sum_pos (s := Finset.univ) (fun i _ => hy i) Finset.univ_nonempty
  have hk (i j : I) : 0 < kernel σ τ i j := Real.rpow_pos_of_pos (ht i j) _
  obtain ⟨D, ⟨hd, hd'⟩, hu⟩ := existsUnique_symmetric_resistance hy hw hk
    (fun i j => by unfold kernel; rw [hs i j])
  have hn : 1 - σ ≠ 0 := (sub_neg.mpr hσ).ne
  let Q := fun i => D i ^ (1 / (1 - σ) : ℝ)
  have hq : powerIndex σ Q = D := by
    funext i
    unfold powerIndex Q
    rw [← Real.rpow_mul (hd i).le, one_div_mul_cancel hn, Real.rpow_one]
  refine ⟨Q, ⟨fun i => Real.rpow_pos_of_pos (hd i) _, by rw [hq]; exact hd'⟩, ?_⟩
  rintro P ⟨hp, hm⟩
  have he := hu (powerIndex σ P) ⟨fun i => Real.rpow_pos_of_pos (hp i) _, hm⟩
  funext i
  unfold Q
  rw [← he, powerIndex, ← Real.rpow_mul (hp i).le, mul_one_div_cancel hn, Real.rpow_one]

omit [Nonempty I] in
theorem trade_identity (hp : ∀ i, 0 < P i) (ht : ∀ i j, 0 < τ i j) (Y : I → ℝ) (σ : ℝ) :
    trade Y τ σ P = structuralFlows Y Y (∑ k, Y k) (kernel σ τ)
      (powerIndex σ P) (powerIndex σ P) := by
  funext i j
  rw [trade, Real.div_rpow (ht i j).le (mul_pos (hp i) (hp j)).le,
    Real.mul_rpow (hp i).le (hp j).le, structuralFlows, kernel, powerIndex, powerIndex]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The model matches each region's revenue and expenditure simultaneously. -/
theorem Equilibrium.clears (hp : Equilibrium Y τ σ P) (hy : ∀ i, 0 < Y i)
    (ht : ∀ i j, 0 < τ i j) :
    Gravity (trade Y τ σ P) (kernel σ τ) ∧ Margins (trade Y τ σ P) Y Y := by
  have hw := Finset.sum_pos (s := Finset.univ) (fun i _ => hy i) Finset.univ_nonempty
  have hd (i : I) : 0 < powerIndex σ P i := Real.rpow_pos_of_pos (hp.1 i) _
  rw [trade_identity hp.1 ht]
  exact ⟨structural_gravity hy hy hw hd hd _, (margins_iff_resistance hy hy hd hd).mpr hp.2⟩

omit [Fintype I] [Nonempty I] in
/-- With log costs ρ log distance + κ border, gravity recovers products.
Equivalently, κ is the log multiplicative border cost. -/
theorem kernel_eq_index (d b : I → I → ℝ) (σ ρ κ : ℝ) :
    kernel σ (expKernel (index d b ρ κ)) =
      expKernel (index d b ((1 - σ)*ρ) ((1 - σ)*κ)) := by
  funext i j
  simp only [kernel, expKernel, index, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- Two independent contrasts recover the elasticity-scaled distance and border coefficients.
Separate recovery of the cost coefficients requires information about the elasticity. -/
theorem Equilibrium.recover_costs {d b : I → I → ℝ} {ρ κ : ℝ}
    (hp : Equilibrium Y (expKernel (index d b ρ κ)) σ P) (hy : ∀ i, 0 < Y i)
    {s t : CellPair I I} (hr : det d b s t ≠ 0) :
    let X := trade Y (expKernel (index d b ρ κ)) σ P
    (1 - σ)*ρ = det (logs X) b s t / det d b s t ∧
    (1 - σ)*κ = det d (logs X) s t / det d b s t := by
  have h := (hp.clears hy (fun i j => Real.exp_pos _)).1
  rw [kernel_eq_index] at h
  apply recover _ h hr
  obtain ⟨u,v,hu,hv,hh⟩ := h
  intro i j
  rw [hh]
  exact mul_pos (mul_pos (hu i) (hv j)) (Real.exp_pos _)

end AVW
end MathEconLib.Examples.Trade
