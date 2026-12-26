/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples

/-! # Public-import tests for endogenous prices and exact changes

The two-region baseline has unit endowments and taste weights, elasticity two,
and kernel entries one half. Zero log prices clear both markets. The tests
also consume the changes, numeraire, spending-optimality, and real-income APIs.
-/

public section

namespace MathEconLibTest.Trade.PriceChanges

open MathEconLib.Examples.Trade

theorem baseline :
    PriceSystem 1 (endowmentCoefficients (fun _ : Fin 2 => 1) (fun _ => 1)
      (fun _ _ => 1 / 2)) (fun _ => 0) := by
  intro i
  norm_num [endowmentCoefficients, Fin.sum_univ_two]

example :
    Margins (CESDemand 1 (fun _ : Fin 2 => 1) (fun _ => 1) (fun _ _ => 1 / 2)
      (fun _ => 0)) (fun _ => 1) (fun _ => 1) := by
  have hincome : endowmentIncome (fun _ : Fin 2 => 1) (fun _ => 0) = fun _ => 1 := by
    funext i
    simp [endowmentIncome]
  simpa only [hincome] using priceSystem_margins
    (by intro i; exact zero_lt_one) (by intro i; exact zero_lt_one)
    (by intro i j; norm_num) (by intro i j; rfl) baseline

example (i : Fin 2) :
    (∑ j, priceShares 1 (endowmentCoefficients (fun _ : Fin 2 => 1) (fun _ => 1)
      (fun _ _ => 1 / 2)) (fun _ => 0) i j) = 1 :=
  priceShares_sum baseline i

example (z : Fin 2 → ℝ)
    (hz : Margins (CESDemand 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1 / 2) z)
      (endowmentIncome (fun _ => 1) z) (endowmentIncome (fun _ => 1) z)) :
    ∃ t : ℝ, ∀ i, z i = t := by
  simpa using endowmentEquilibrium_unique_up_to_shift
    (a := 1) (by exact zero_lt_one) (by intro i; exact zero_lt_one)
    (by intro i; exact zero_lt_one) (by intro i j; norm_num) (by intro i j; rfl)
    hz (priceSystem_margins (by intro i; exact zero_lt_one)
      (by intro i; exact zero_lt_one) (by intro i j; norm_num)
      (by intro i j; rfl) baseline)

example (L : Fin 2 → Fin 2 → ℝ) (hL : ∀ i j, 0 < L i j) :
    ∃! h : Fin 2 → ℝ, PriceSystem 1 (fun i j => (1 / 2) * L i j) h := by
  simpa using existsUnique_priceChanges (a := 1) (A := fun _ _ => 1 / 2)
    zero_lt_one (by intro i j; norm_num) hL (fun _ => 0)

example (L : Fin 2 → Fin 2 → ℝ) (hL : ∀ i j, 0 < L i j)
    {hStar : Fin 2 → ℝ}
    (hh : PriceSystem 1 (fun i j => (1 / 2) * L i j) hStar) (h : Fin 2 → ℝ) :
    dist h hStar ≤ dist h
      (priceMap 1 (fun i j => priceShares 1 (fun _ _ => 1 / 2) (fun _ => 0) i j *
        L i j) h) / (1 - 1 / (1 + 1)) := by
  apply priceChanges_residual_bound zero_lt_one (by intro i j; norm_num) hL
  simpa using hh

example {I : Type*} [Fintype I] [Nonempty I]
    {a : ℝ} {q w v : I → ℝ} {K : I → I → ℝ}
    (ha : 0 < a) (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hK : ∀ i j, 0 < K i j) (hs : ∀ i j, K i j = K j i)
    (j : I) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hb : (∑ i, x i) ≤ endowmentIncome q v j) :
    (∑ i, (cesWeight a w v i * K i j) ^ (1 / (a + 1)) * (x i) ^ (a / (a + 1))) ≤
      ∑ i, (cesWeight a w v i * K i j) ^ (1 / (a + 1)) *
        (CESDemand a q w K v i j) ^ (a / (a + 1)) :=
  CESDemand_spending_optimal ha hq hw hK hs j hx hb

example {I : Type*} [Fintype I] [Nonempty I]
    {a : ℝ} {q w : I → ℝ} {K K' : I → I → ℝ}
    (ha : 0 < a) (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (hK : ∀ i j, 0 < K i j) (hK' : ∀ i j, 0 < K' i j)
    (hd : ∀ i, K' i i = K i i) (v v' : I → ℝ) (i : I) :
    logRealIncome a q w K' v' i - logRealIncome a q w K v i =
      -(Real.log (domesticShare a q w K' v' i) -
        Real.log (domesticShare a q w K v i)) / a :=
  logRealIncome_change_domesticShare ha hq hw hK hK' hd v v' i

end MathEconLibTest.Trade.PriceChanges
