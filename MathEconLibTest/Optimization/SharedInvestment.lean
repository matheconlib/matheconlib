/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-! Capital finances both projects. Only the first uses scarce labor. -/

set_option linter.privateModule false

open MathEconLib.Optimization.SharedInvestment

namespace SharedInvestmentTest

private def pair (x y : ℝ) (i : Bool) : ℝ := if i then y else x

private def tech : Matrix Bool Bool ℝ := fun r ↦ if r then pair 1 0 else pair 1 1

private theorem beforePrice :
    Priced tech (pair 3 2) (pair 6 4) (pair 1 1) (pair 2 1) (pair 2 0) := by
  norm_num [Priced, MathEconLib.Optimization.FiniteLP.Feasible,
    MathEconLib.Optimization.FiniteLP.Covers, tech, pair, marginal, Matrix.mulVec,
    dotProduct, Fintype.sum_bool, Bool.forall_bool]

private theorem afterPrice :
    Priced tech (pair 5 2) (pair 6 4) (pair 1 1) (pair 2 2) (pair 0 2) := by
  norm_num [Priced, MathEconLib.Optimization.FiniteLP.Feasible,
    MathEconLib.Optimization.FiniteLP.Covers, tech, pair, marginal, Matrix.mulVec,
    dotProduct, Fintype.sum_bool, Bool.forall_bool]

example :
    Optimal tech (pair 3 2) (pair 6 4) (pair 1 1) (pair 2 1) ∧
    Optimal tech (pair 5 2) (pair 6 4) (pair 1 1) (pair 2 2) ∧
    dotProduct (pair 5 2 - pair 3 2) (pair 2 0) = 4 ∧
    adjustment (pair 1 1) (pair 2 1) (pair 2 2) = 1 ∧
    welfare (pair 6 4) (pair 1 1) (pair 2 2) -
      welfare (pair 6 4) (pair 1 1) (pair 2 1) = 1 := by
  have hg : ∀ i, 0 ≤ pair 1 1 i := by simp [pair]
  refine ⟨(optimal_iff hg).mpr ⟨_, beforePrice⟩, (optimal_iff hg).mpr ⟨_, afterPrice⟩, ?_⟩
  norm_num [dotProduct, adjustment, welfare, Fintype.sum_bool, pair]

end SharedInvestmentTest

section

open MathEconLib.Optimization.FiniteLP
open MathEconLib.Optimization.PortfolioFrontier

variable {I R : Type*} [Fintype I] [Fintype R]
variable {A : Matrix R I ℝ} {b d p : R → ℝ} {c g x y : I → ℝ}
variable {L : I → Finset (ℝ × ℝ)} {k : I → ℝ}

example (hg : ∀ i, 0 ≤ g i) :
    Optimal A b c g x ↔ ∃ p, Priced A b c g x p :=
  optimal_iff hg

example (hx : Feasible A b x) {u : I → ℝ}
    (hu : ∀ z, Feasible A b z → z ≤ u) (c g : I → ℝ) :
    ∃ y p, Optimal A b c g y ∧ Priced A b c g y p :=
  exists_priced hx hu c g

example (h : Priced A b c g x p) (hg : ∀ i, 0 ≤ g i)
    (hy : Feasible A d y) :
    welfare c g y - welfare c g x = dotProduct (d - b) p ↔
      (∀ r, (d r - (A.mulVec y) r) * p r = 0) ∧
      (∀ i, ((A.transpose.mulVec p) i - marginal c g x i) * y i = 0) ∧
      ∀ i, g i * (y i - x i) ^ 2 = 0 :=
  Priced.exact_iff h hg hy

example (hx : Priced A b c g x p) {q : R → ℝ} (hy : Priced A d c g y q)
    (hg : ∀ i, 0 ≤ g i) (hbd : b ≤ d) :
    0 ≤ welfare c g y - welfare c g x ∧
    dotProduct (d - b) q + adjustment g y x ≤ welfare c g y - welfare c g x ∧
    welfare c g y - welfare c g x + adjustment g x y ≤ dotProduct (d - b) p :=
  financing hx hy hg hbd

example (h : ∀ i, (L i).Nonempty) (hg : ∀ i, 0 ≤ g i)
    (hx : Feasible A b x) :
    (∀ y, Feasible A b y → totalNet h k g y ≤ totalNet h k g x) ↔
      ∃ p, Priced (rows A L) (limits b L) (returns k) (curvature g) (plan h x) p :=
  optimal_iff_priced h hg hx

example (h : ∀ i, (L i).Nonempty) (k : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hx : Feasible A b x) {u : I → ℝ} (hu : ∀ z, Feasible A b z → z ≤ u) :
    ∃ y p, Feasible A b y ∧
      (∀ z, Feasible A b z → totalNet h k g z ≤ totalNet h k g y) ∧
      Priced (rows A L) (limits b L) (returns k) (curvature g) (plan h y) p :=
  exists_portfolio h k hg hx hu

example (h : ∀ i, (L i).Nonempty) {p}
    (hp : Priced (rows A L) (limits b L) (returns k) (curvature g) (plan h x) p)
    (d : R → ℝ) (y : I → ℝ) :
    totalNet h k g y - totalNet h k g x =
      dotProduct (d - b) (fun r ↦ p (.inl r)) -
      (∑ r, (limits d L r - ((rows A L).mulVec (plan h y)) r) * p r) -
      (∑ j, (((rows A L).transpose.mulVec p) j -
        marginal (returns k) (curvature g) (plan h x) j) * plan h y j) -
      adjustment g x y :=
  financing_gap h hp d y

end

-- A negative gross benefit must survive the split into nonnegative coordinates.
namespace SignedPortfolioTest

open MathEconLib.Optimization.SharedInvestment MathEconLib.Optimization.PortfolioFrontier

private noncomputable def menu (_ : Unit) : Finset (ℝ × ℝ) := {(-3, 1)}

private theorem menus (i : Unit) : (menu i).Nonempty := by simp [menu]

example :
    welfare (returns (fun _ ↦ 0)) (curvature (fun _ ↦ 1))
      (plan menus (fun _ ↦ 1)) = -3 := by
  rw [plan_welfare]
  norm_num [totalNet, MathEconLib.Optimization.Investment.net, menu,
    MathEconLib.Optimization.PriceFrontier.bill]

end SignedPortfolioTest
