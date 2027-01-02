/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples

/-!
# Structural gravity through the public examples import

Two regions earn three each. With elasticity two, doubling the cost of cross-border
trade relative to domestic trade gives one unit of sales abroad and two of domestic sales.
-/

public section

namespace MathEconLibTest.Trade.AndersonVanWincoop

open MathEconLib.Examples.Trade

example {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {Y : I → ℝ} {E : J → ℝ} {K : I → J → ℝ}
    (hy : ∀ i, 0 < Y i) (he : ∀ j, 0 < E j) (hk : ∀ i j, 0 < K i j)
    (hbal : (∑ i, Y i) = ∑ j, E j) : ∃! X, Gravity X K ∧ Margins X Y E :=
  existsUnique_gravity_table hy he hk hbal

example {I : Type*} [Fintype I] [Nonempty I]
    {Y P : I → ℝ} {d b : I → I → ℝ} {σ ρ κ : ℝ}
    (hp : AVW.Equilibrium Y (AVW.expKernel (AVW.index d b ρ κ)) σ P) (hy : ∀ i, 0 < Y i)
    {s t : AVW.CellPair I I} (hr : AVW.det d b s t ≠ 0) :
    let X := AVW.trade Y (AVW.expKernel (AVW.index d b ρ κ)) σ P
    (1 - σ) * ρ = AVW.det (AVW.logs X) b s t / AVW.det d b s t ∧
    (1 - σ) * κ = AVW.det d (AVW.logs X) s t / AVW.det d b s t :=
  hp.recover_costs hy hr

example : AVW.crossTrade 3 3 1 = 3 / 2 := by
  symm
  apply AVW.crossTrade_eq <;> norm_num

/-- Domestic delivery costs one unit and international delivery costs two. -/
def cost (i j : Bool) : ℝ := if i = j then 1 else 2

example : ∃ P : Bool → ℝ, AVW.Equilibrium (fun _ => 3) cost 2 P ∧
    let X := AVW.trade (fun _ => 3) cost 2 P
    X false true = 1 ∧ X true false = 1 ∧ X false false = 2 ∧ X true true = 2 := by
  have hy : ∀ _ : Bool, (0 : ℝ) < 3 := by intro; norm_num
  have ht : ∀ i j, 0 < cost i j := by
    intro i j
    cases i <;> cases j <;> norm_num [cost]
  have hs : ∀ i j, cost i j = cost j i := by
    intro i j
    cases i <;> cases j <;> rfl
  obtain ⟨P, hP, -⟩ := AVW.existsUnique_equilibrium hy ht hs (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hg, hm⟩ := hP.clears hy ht
  have hk : ∀ i j, 0 < AVW.kernel 2 cost i j := fun i j => Real.rpow_pos_of_pos (ht i j) _
  have hr : AVW.kernelRatio (AVW.kernel 2 cost) = 4 := by
    norm_num [AVW.kernelRatio, AVW.kernel, cost, Real.rpow_neg_one]
  have hx : AVW.crossTrade 3 3 4 = 1 := by
    symm
    apply AVW.crossTrade_eq <;> norm_num
  refine ⟨P, hP, ?_⟩
  have h := AVW.two_region_formula hg hk hm
  norm_num [hr, hx] at h
  exact h

-- A unit kernel cannot explain the same domestic bias by changing country factors.
example : ¬ Gravity (fun i j : Bool => if i = j then 2 else 1) (fun _ _ => 1) := by
  intro h
  have ht := h.tetrad false true false true
  norm_num at ht

end MathEconLibTest.Trade.AndersonVanWincoop
