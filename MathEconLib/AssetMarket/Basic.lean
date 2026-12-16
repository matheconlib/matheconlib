/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Securities in a one-period market

A position `θ a` in asset `a` costs `price a * θ a` at date zero. It delivers
`payoff ω a * θ a` in state `ω` at date one, including any final dividend. Negative
positions are permitted. Rows of the payoff matrix are states and columns are assets.

`cost` and `delivery` take the price vector and payoff matrix separately, so one can vary
prices while holding payoffs fixed. `Market` packages the two inputs. The marketed subspace
is the range of delivery. Completeness concerns the existence of replicating portfolios,
which need not be unique.

Only the asset type needs to be finite for the portfolio maps. States need no enumeration,
ordering or probability law.

## References

Stephen F. LeRoy and Jan Werner (2014),
[Principles of Financial Economics](https://www.cambridge.org/core/books/principles-of-financial-economics/A69A74BDDD43DC8F4ABD031F7A3848D2),
2nd ed., security markets and spanning. This file covers the linear trading technology.
-/

@[expose] public section

namespace MathEconLib.AssetMarket

/-- The price at date zero and state-contingent delivery at date one for each asset. -/
structure Market (A : Type*) (Ω : Type*) where
  /-- Initial cost of one unit of each asset. -/
  price : A → ℝ
  /-- The entry in row `ω` and column `a` is the payment of one unit of `a` in state `ω`. -/
  payoff : Matrix Ω A ℝ

variable {A Ω : Type*} [Fintype A]

/-- Portfolio cost at a specified price vector. -/
noncomputable def cost (p : A → ℝ) : (A → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ p

/-- Portfolio delivery at a specified payoff matrix. -/
noncomputable def delivery (D : Matrix Ω A ℝ) : (A → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
  D.mulVecLin

theorem cost_apply (p θ : A → ℝ) : cost p θ = p ⬝ᵥ θ := rfl

theorem delivery_apply (D : Matrix Ω A ℝ) (θ : A → ℝ) :
    delivery D θ = D.mulVec θ := rfl

@[simp] theorem cost_single_one [DecidableEq A] (p : A → ℝ) (a : A) :
    cost p (Pi.single a 1) = p a :=
  dotProduct_single_one p a

@[simp] theorem delivery_single_one [DecidableEq A] (D : Matrix Ω A ℝ) (a : A) :
    delivery D (Pi.single a 1) = D.col a :=
  D.mulVec_single_one a

namespace Market

variable (M : Market A Ω)

/-- The portfolio cost map of `M`. -/
noncomputable def cost : (A → ℝ) →ₗ[ℝ] ℝ := AssetMarket.cost M.price

/-- The portfolio delivery map of `M`. -/
noncomputable def delivery : (A → ℝ) →ₗ[ℝ] (Ω → ℝ) := AssetMarket.delivery M.payoff

theorem cost_apply (θ : A → ℝ) : M.cost θ = M.price ⬝ᵥ θ := rfl

theorem delivery_apply (θ : A → ℝ) : M.delivery θ = M.payoff.mulVec θ := rfl

@[simp] theorem cost_single_one [DecidableEq A] (a : A) :
    M.cost (Pi.single a 1) = M.price a :=
  AssetMarket.cost_single_one M.price a

@[simp] theorem delivery_single_one [DecidableEq A] (a : A) :
    M.delivery (Pi.single a 1) = M.payoff.col a :=
  AssetMarket.delivery_single_one M.payoff a

/-- The subspace of marketed claims consists of exactly the attainable payoffs. -/
noncomputable def marketed : Submodule ℝ (Ω → ℝ) := LinearMap.range M.delivery

theorem mem_marketed_iff (y : Ω → ℝ) :
    y ∈ M.marketed ↔ ∃ θ, M.delivery θ = y := Iff.rfl

/-- A market is complete if its marketed subspace is the whole payoff space. -/
def IsComplete : Prop := M.marketed = ⊤

/-- Completeness is equivalent to replication of every state-contingent payment. -/
theorem isComplete_iff_surjective : M.IsComplete ↔ Function.Surjective M.delivery :=
  LinearMap.range_eq_top

end Market

end MathEconLib.AssetMarket
