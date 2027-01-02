/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Trade.Gravity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Structural gravity in multilateral-resistance form

O and D are outward and inward resistance indices already raised to the trade
power. When K = τ^(1−σ), use O = Π^(1−σ), D = P^(1−σ). The equations permit
different origin revenues and destination expenditures. W is world income.

This rectangular formulation adapts equations (9)–(11) of James E. Anderson
and Eric van Wincoop (2003), *Gravity with Gravitas: A Solution to the Border
Puzzle*, *American Economic Review* **93**(1), 170–192.
[DOI: 10.1257/000282803321455214](https://doi.org/10.1257/000282803321455214).
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
variable {I J : Type*}

/-- The world total is in the denominator of the bilateral flow. -/
def structuralFlows (Y : I → ℝ) (E : J → ℝ) (W : ℝ) (K : I → J → ℝ)
    (O : I → ℝ) (D : J → ℝ) (i : I) (j : J) : ℝ :=
  Y i / O i * (E j / (W * D j)) * K i j

/-- Row totals equal origin incomes and column totals equal destination expenditures. -/
def Margins [Fintype I] [Fintype J] (X : I → J → ℝ) (Y : I → ℝ) (E : J → ℝ) : Prop :=
  (∀ i, (∑ j, X i j) = Y i) ∧ ∀ j, (∑ i, X i j) = E j

/-- Outward and inward resistance equations for a given kernel and world total. -/
def Resistance [Fintype I] [Fintype J] (Y : I → ℝ) (E : J → ℝ) (W : ℝ)
    (K : I → J → ℝ) (O : I → ℝ) (D : J → ℝ) : Prop :=
  (∀ i, O i = ∑ j, E j / (W * D j) * K i j) ∧
    ∀ j, D j = ∑ i, Y i / (W * O i) * K i j

variable {Y : I → ℝ} {E : J → ℝ} {W : ℝ} {K X : I → J → ℝ} {O : I → ℝ} {D : J → ℝ}

theorem structural_gravity (hY : ∀ i, 0 < Y i) (hE : ∀ j, 0 < E j) (hW : 0 < W)
    (hO : ∀ i, 0 < O i) (hD : ∀ j, 0 < D j) (K : I → J → ℝ) :
    Gravity (structuralFlows Y E W K O D) K :=
  ⟨fun i => Y i / O i, fun j => E j / (W * D j), fun i => div_pos (hY i) (hO i),
    fun j => div_pos (hE j) (mul_pos hW (hD j)), fun _ _ => rfl⟩

variable [Fintype I] [Fintype J]

private theorem factor_clears {t c s : ℝ} (ht : 0 < t) (hc : 0 < c) :
    t / c * s = t ↔ c = s := by
  rw [div_mul_eq_mul_div, div_eq_iff hc.ne', mul_right_inj' ht.ne', eq_comm]

/-- Market clearing and the two resistance equations are equivalent. -/
theorem margins_iff_resistance (hY : ∀ i, 0 < Y i) (hE : ∀ j, 0 < E j)
    (hO : ∀ i, 0 < O i) (hD : ∀ j, 0 < D j) :
    Margins (structuralFlows Y E W K O D) Y E ↔ Resistance Y E W K O D := by
  unfold Margins Resistance
  apply and_congr
  · apply forall_congr'
    intro i
    simp_rw [structuralFlows, mul_assoc, ← Finset.mul_sum]
    exact factor_clears (hY i) (hO i)
  · apply forall_congr'
    intro j
    have he (i : I) : structuralFlows Y E W K O D i j =
        E j / D j * (Y i / (W * O i) * K i j) := by
      simp only [structuralFlows, div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [he, ← Finset.mul_sum]
    exact factor_clears (hE j) (hD j)

/-- Convert any positive-factor gravity fit with the prescribed totals to
multilateral resistances. This does not assume symmetric trade costs. -/
theorem gravity_margins_iff_resistance (hY : ∀ i, 0 < Y i) (hE : ∀ j, 0 < E j) (hW : 0 < W) :
    Gravity X K ∧ Margins X Y E ↔
      ∃ (O : I → ℝ) (D : J → ℝ), (∀ i, 0 < O i) ∧ (∀ j, 0 < D j) ∧
        X = structuralFlows Y E W K O D ∧ Resistance Y E W K O D := by
  constructor
  · rintro ⟨⟨u, v, hu, hv, h⟩, hm⟩
    let o i := Y i / u i
    let d j := E j / (W * v j)
    have ho i : 0 < o i := div_pos (hY i) (hu i)
    have hd j : 0 < d j := div_pos (hE j) (mul_pos hW (hv j))
    have he : X = structuralFlows Y E W K o d := by
      funext i j
      rw [h, structuralFlows]
      unfold o d
      have := hY i
      have := hE j
      have := hu i
      have := hv j
      field_simp
    rw [he] at hm
    exact ⟨o, d, ho, hd, he, (margins_iff_resistance hY hE ho hd).mp hm⟩
  · rintro ⟨o, d, ho, hd, rfl, hr⟩
    exact ⟨structural_gravity hY hE hW ho hd K, (margins_iff_resistance hY hE ho hd).mpr hr⟩

end MathEconLib.Examples.Trade
