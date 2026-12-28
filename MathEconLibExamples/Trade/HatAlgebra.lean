/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Trade.Endowment
import Mathlib.Tactic

/-! # Exact price comparative statics in changes

A baseline `PriceSystem` solution induces positive row-stochastic coefficients.
Positive multiplicative changes `L` in the coefficients determine unique exact
log-price changes in the same canonical normalization, with a residual bound.
The transformation identity also holds for an arbitrary reference vector;
its coefficients sum to one only when that reference solves the baseline system.
For the normalized endowment model they equal sales shares in origin income.

This is an algebraic changes formulation for the present fixed endowment model.
For the trade literature's changes approach, see Robert Dekle, Jonathan Eaton,
and Samuel Kortum (2008), *Global Rebalancing with Gravity: Measuring the Burden
of Adjustment*, *IMF Staff Papers* **55**(3), 511–540,
[working paper](https://www.nber.org/papers/w13846).
Their production and deficit-adjustment model is distinct from this example.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
variable {I : Type*} [Fintype I]

/-- Coefficients rescaled at a reference price vector; row sums are one at a solution. -/
def priceShares (a : ℝ) (A : I → I → ℝ) (v : I → ℝ) (i j : I) : ℝ :=
  A i j * Real.exp (-a*v j) / Real.exp ((a+1)*v i)

omit [Fintype I] in
theorem priceShares_pos {a : ℝ} {A : I → I → ℝ} (hA : ∀ i j, 0 < A i j)
    (v : I → ℝ) (i j : I) : 0 < priceShares a A v i j :=
  div_pos (mul_pos (hA i j) (Real.exp_pos _)) (Real.exp_pos _)

theorem priceShares_sum {a : ℝ} {A : I → I → ℝ} {v : I → ℝ}
    (hv : PriceSystem a A v) (i : I) : (∑ j, priceShares a A v i j) = 1 := by
  simp only [priceShares, ← Finset.sum_div, ← hv i]
  exact div_self (Real.exp_ne_zero _)

/-- Exact hat algebra; the identity itself holds even before baseline market clearing. -/
theorem priceSystem_changes_iff (a : ℝ) (A L : I → I → ℝ) (v h : I → ℝ) :
    PriceSystem a (fun i j => A i j * L i j) (fun i => v i + h i) ↔
      PriceSystem a (fun i j => priceShares a A v i j * L i j) h := by
  have hs (i : I) : (∑ j, (A i j * L i j) * Real.exp (-a*(v j+h j))) =
      Real.exp ((a+1)*v i) *
        (∑ j, (priceShares a A v i j * L i j) * Real.exp (-a*h j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -a*(v j+h j) = -a*v j + -a*h j by ring, Real.exp_add]
    dsimp [priceShares]
    field_simp
  have hi (i : I) : Real.exp ((a+1)*(v i+h i)) =
      Real.exp ((a+1)*v i) * Real.exp ((a+1)*h i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold PriceSystem
  simp only [hi, hs]
  constructor
  · intro he i
    exact mul_left_cancel₀ (Real.exp_ne_zero _) (he i)
  · intro he i
    rw [he i]

/-- Positive gross bilateral changes have unique exact log-price changes. -/
theorem existsUnique_priceChanges [Nonempty I] {a : ℝ} {A L : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) (hL : ∀ i j, 0 < L i j) (v : I → ℝ) :
    ∃! h : I → ℝ, PriceSystem a (fun i j => A i j * L i j) (fun i => v i+h i) := by
  obtain ⟨h, hh, hu⟩ := existsUnique_priceSystem ha
    (fun i j => mul_pos (priceShares_pos hA v i j) (hL i j))
  refine ⟨h, (priceSystem_changes_iff a A L v h).2 hh, ?_⟩
  intro z hz
  exact hu z ((priceSystem_changes_iff a A L v z).1 hz)

/-- Residual error bound for solving the exact system in log changes. -/
theorem priceChanges_residual_bound [Nonempty I] {a : ℝ} {A L : I → I → ℝ}
    (ha : 0 < a) (hA : ∀ i j, 0 < A i j) (hL : ∀ i j, 0 < L i j)
    (v : I → ℝ) {hStar : I → ℝ}
    (hh : PriceSystem a (fun i j => A i j * L i j) (fun i => v i + hStar i))
    (h : I → ℝ) :
    dist h hStar ≤ dist h (priceMap a (fun i j => priceShares a A v i j * L i j) h) /
      (1-a/(a+1)) := by
  exact priceSystem_residual_bound ha
    (fun i j => mul_pos (priceShares_pos hA v i j) (hL i j))
    ((priceSystem_changes_iff a A L v hStar).1 hh) h

/-- For normalized endowment prices these are bilateral sales shares in origin income. -/
theorem priceShares_eq_salesShare [Nonempty I] {a : ℝ} {q w : I → ℝ}
    {K : I → I → ℝ} (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hK : ∀ i j, 0 < K i j) {v : I → ℝ}
    (hv : PriceSystem a (endowmentCoefficients q w K) v) (i j : I) :
    priceShares a (endowmentCoefficients q w K) v i j =
      CESDemand a q w K v i j / endowmentIncome q v i := by
  rw [CESDemand_eq_symmetric hq hw hK hv]
  dsimp [priceShares, endowmentCoefficients, cesWeight, endowmentIncome]
  have hx : Real.exp (v i) = Real.exp ((a+1)*v i) * Real.exp (-a*v i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hx]
  field_simp

end MathEconLib.Examples.Trade
