/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.NetworkPortfolio
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Project valuation through input-output links

Column k of A lists the inputs required per unit of output k. Each investment
creates final orders D in addition to its direct account payoffs. Use incremental
net margins in common welfare units, excluding receipts already in those payoffs.
Technology is fixed. Prices respond to the portfolio through account risk.

The two inverse identities can be obtained from the productivity criterion
in MathEconLib #1410. They also work for signed changes without a positivity
hypothesis. Feasibility of gross levels is a separate economic restriction.
-/

@[expose] public section

namespace MathEconLibExamples.NetworkPortfolio.Economy

open Matrix MathEconLibExamples.PortfolioAllocation

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
variable (e : Economy Ω I J) (L : Matrix J J ℝ) (m : J → ℝ) (D : J → I → Ω → ℝ)

/-- Gross production response to a unit investment. -/
noncomputable def gross (i : I) (j : J) : Ω → ℝ := ∑ k, L j k • D k i

/-- Add the supplier margins to the direct cash flows. -/
noncomputable def induced : Economy Ω I J :=
  { e with impact := fun j i ↦ e.impact j i + m j • gross L D i j }

/-- Value of a state payoff at an account after all orders have propagated. -/
noncomputable def valueAt (x : I → ℝ) (j : J) : (Ω → ℝ) →ₗ[ℝ] ℝ :=
  marginal e.law (e.risk j) (e.base j + (e.induced L m D).flow x j)

/-- Price a final order with state profile v at each possible destination. -/
noncomputable def orderPrice (x : I → ℝ) (v : Ω → ℝ) : J → ℝ :=
  (fun j ↦ m j * e.valueAt L m D x j v) ᵥ* L

section Balance

variable [DecidableEq J] (A : Matrix J J ℝ)
  (hR : (1 - A) * L = 1) (hL : L * (1 - A) = 1)

include hR hL

omit [Fintype Ω] [Fintype I] in
/-- State by state, production clears the final and intermediate orders uniquely. -/
theorem gross_iff (i : I) (ω : Ω) (q : J → ℝ) :
    q = (fun j ↦ D j i ω) + A *ᵥ q ↔ q = fun j ↦ gross L D i j ω := by
  have hg : (fun j ↦ gross L D i j ω) = L *ᵥ (fun j ↦ D j i ω) := by
    ext j
    simp [gross, Finset.sum_apply, mulVec, dotProduct]
  rw [hg, ← sub_eq_iff_eq_add, ← show (1 - A) *ᵥ q = q - A *ᵥ q by
    rw [sub_mulVec, one_mulVec]]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, hL, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, hR, one_mulVec]

/-- The adjoint uses the same inverse for every project and state profile. -/
theorem orderPrice_iff (x : I → ℝ) (v : Ω → ℝ) (p : J → ℝ) :
    p = (fun j ↦ m j * e.valueAt L m D x j v) + p ᵥ* A ↔
      p = e.orderPrice L m D x v := by
  rw [← sub_eq_iff_eq_add, ← show p ᵥ* (1 - A) = p - p ᵥ* A by
    rw [vecMul_sub, vecMul_one]]
  unfold orderPrice
  constructor
  · intro h
    rw [← h, vecMul_vecMul, hR, vecMul_one]
  · intro h
    rw [h, vecMul_vecMul, hL, vecMul_one]

end Balance

/-- Direct cash flows are valued at the induced portfolio, even for the direct term. -/
theorem price_induced (x : I → ℝ) (i : I) :
    (e.induced L m D).price x i =
      (∑ j, e.valueAt L m D x j (e.impact j i)) +
        ∑ k, e.orderPrice L m D x (D k i) k := by
  change (∑ j, e.valueAt L m D x j (e.impact j i + m j • gross L D i j)) = _
  simp only [map_add, Finset.sum_add_distrib, gross, map_smul, map_sum, smul_eq_mul,
    Finset.mul_sum, orderPrice, vecMul, dotProduct]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Revalue a coordinated trade using only direct flows and final orders in the
linear term. The risk correction includes the complete supply chain. -/
theorem reprice_induced (x d : I → ℝ) (t : ℝ) :
    (e.induced L m D).welfare (x + t • d) - (e.induced L m D).welfare x =
      t * (∑ i, d i * ((∑ j, e.valueAt L m D x j (e.impact j i)) +
        ∑ k, e.orderPrice L m D x (D k i) k)) - t ^ 2 * (e.induced L m D).charge d := by
  simp only [reprice, price_induced]

/-! ## A single supplier link reverses the investment decision -/

namespace Supplier

open MathEconLib.Preferences MathEconLib.Probability

/-- The buyer (true) needs one unit from the supplier (false). -/
def inputs : Matrix Bool Bool ℝ :=
  Matrix.of fun j k ↦ if !j && k then 1 else 0

/-- Before supplier effects, only the buyer is hedged. -/
noncomputable def buyer : Economy Bool Unit Bool :=
  { transfer with impact := fun j _ s ↦ if j then -shock s else 0 }

/-- A centered change in orders at the buyer. -/
def orders (k : Bool) (_ : Unit) (s : Bool) : ℝ := if k then shock s else 0

/-- The buyer earns no additional margin. One unit of supplier margin per order
recreates the risk transfer of #1525 through the production system. -/
theorem supplier_link :
    (1 - inputs) * (1 + inputs) = 1 ∧ (1 + inputs) * (1 - inputs) = 1 ∧
    buyer.price 0 () = 1 ∧
    buyer.induced (1 + inputs) (fun j ↦ if j then 0 else 1) orders = transfer := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j k
    cases j <;> cases k <;> norm_num [Matrix.mul_apply, inputs, Matrix.one_apply]
  · ext j k
    cases j <;> cases k <;> norm_num [Matrix.mul_apply, inputs, Matrix.one_apply]
  · norm_num [price, flow, buyer, transfer, marginal, cov, mean, prior,
      FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul, shock]
  · have h : ∀ j i, buyer.impact j i +
        (if j then (0 : ℝ) else 1) • gross (1 + inputs) orders i j = transfer.impact j i := by
      intro j i
      ext s
      cases j <;> simp [buyer, transfer, gross, orders, inputs, Matrix.one_apply]
    unfold induced
    simp_rw [h]
    rfl

/-- At zero investment, the upstream covariance cost outweighs the hedge. -/
theorem supplier_reversal :
    buyer.price 0 () = 1 ∧
    (buyer.induced (1 + inputs) (fun j ↦ if j then 0 else 1) orders).price 0 () = -1 := by
  rw [supplier_link.2.2.2]
  exact ⟨supplier_link.2.2.1, reversal.2.1⟩

end Supplier

end MathEconLibExamples.NetworkPortfolio.Economy
