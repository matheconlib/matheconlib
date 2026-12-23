/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Trade.Endowment
import Mathlib.Tactic

/-! # Nominal indeterminacy of the symmetric CES endowment equilibrium

With strictly positive endowments, taste weights, and symmetric trade kernel,
every clearing log-price vector can be shifted to the unique `PriceSystem`
normalization. Thus clearing determines relative producer prices uniquely.
The normalization sets `endowmentIncome = cesWeight * cesDenominator` at each
origin; it does not fix a particular country's price or world nominal income.
The conclusion concerns the fixed endowment model defined in `Endowment`.
-/
@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Trade
variable {I : Type*} [Fintype I] [Nonempty I]

theorem CESDemand_gravity {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j)
    (v : I → ℝ) : Gravity (CESDemand a q w K v) K := by
  refine ⟨cesWeight a w v, fun j => endowmentIncome q v j / cesDenominator a w K v j,
    fun i => mul_pos (hw i) (Real.exp_pos _),
    fun j => div_pos (mul_pos (hq j) (Real.exp_pos _)) (cesDenominator_pos hw hK v j), ?_⟩
  intro i j
  dsimp [CESDemand]
  ring

theorem clearing_CESDemand_symmetric {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j)
    (hsym : ∀ i j, K i j = K j i) {v : I → ℝ}
    (hm : Margins (CESDemand a q w K v) (endowmentIncome q v) (endowmentIncome q v)) :
    ∀ i j, CESDemand a q w K v i j = CESDemand a q w K v j i := by
  have hg := CESDemand_gravity (a := a) hq hw hK v
  have ht : Gravity (fun i j => CESDemand a q w K v j i) K := by
    obtain ⟨u, z, hu, hz, hg⟩ := hg
    refine ⟨z, u, hz, hu, ?_⟩
    intro i j
    change CESDemand a q w K v j i = _
    rw [hg, hsym j i]
    ring
  have he := Gravity.unique hg ht (fun i j => (hK i j).le)
    (fun i => (hm.1 i).trans (hm.2 i).symm)
    (fun j => (hm.2 j).trans (hm.1 j).symm)
  intro i j
  exact congrFun (congrFun he i) j

/-- Clearing prices satisfy the normalized income identity with one common positive factor. -/
theorem clearing_income_factor {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j)
    (hsym : ∀ i j, K i j = K j i) {v : I → ℝ}
    (hm : Margins (CESDemand a q w K v) (endowmentIncome q v) (endowmentIncome q v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, endowmentIncome q v i =
      c * (cesWeight a w v i * cesDenominator a w K v i) := by
  let k : I := Classical.arbitrary I
  have hb (i : I) : 0 < cesWeight a w v i := mul_pos (hw i) (Real.exp_pos _)
  have hH := cesDenominator_pos (a := a) hw hK v
  have hY (i : I) : 0 < endowmentIncome q v i := mul_pos (hq i) (Real.exp_pos _)
  refine ⟨endowmentIncome q v k / (cesWeight a w v k * cesDenominator a w K v k),
    div_pos (hY k) (mul_pos (hb k) (hH k)), ?_⟩
  intro i
  have he := clearing_CESDemand_symmetric hq hw hK hsym hm i k
  dsimp [CESDemand] at he
  rw [hsym k i] at he
  have he' := (div_eq_div_iff (hH k).ne' (hH i).ne').mp he
  have he'' : endowmentIncome q v k * cesWeight a w v i * cesDenominator a w K v i =
      endowmentIncome q v i * cesWeight a w v k * cesDenominator a w K v k := by
    apply (mul_right_cancel₀ (hK i k).ne')
    nlinarith only [he']
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (mul_pos (hb k) (hH k)).ne').mpr
  nlinarith only [he'']

/-- Every clearing price vector can be shifted to the canonical normalization. -/
theorem clearing_has_normalized_shift {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (ha : 0 < a) (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j)
    (hsym : ∀ i j, K i j = K j i) {v : I → ℝ}
    (hm : Margins (CESDemand a q w K v) (endowmentIncome q v) (endowmentIncome q v)) :
    ∃ t : ℝ, PriceSystem a (endowmentCoefficients q w K) (fun i => v i + t) := by
  obtain ⟨c, hc, he⟩ := clearing_income_factor hq hw hK hsym hm
  have hA (i j : I) : 0 < endowmentCoefficients q w K i j :=
    mul_pos (mul_pos (div_pos (hw i) (hq i)) (hK i j)) (hw j)
  have hlog (i : I) : priceMap a (endowmentCoefficients q w K) v i =
      v i - Real.log c / (a+1) := by
    have hi := he i
    have hH := cesDenominator_pos (a := a) hw hK v i
    have hli := congrArg Real.log hi
    simp only [endowmentIncome, cesWeight] at hli
    rw [Real.log_mul (hq i).ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul hc.ne' (mul_pos (mul_pos (hw i) (Real.exp_pos _)) hH).ne',
      Real.log_mul (mul_pos (hw i) (Real.exp_pos _)).ne' hH.ne',
      Real.log_mul (hw i).ne' (Real.exp_ne_zero _), Real.log_exp] at hli
    have hs : (∑ j, endowmentCoefficients q w K i j * Real.exp (-a*v j)) =
        w i / q i * cesDenominator a w K v i := by
      rw [cesDenominator, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [endowmentCoefficients, cesWeight]
      ring
    dsimp [priceMap]
    rw [hs, Real.log_mul (div_pos (hw i) (hq i)).ne' hH.ne',
      Real.log_div (hw i).ne' (hq i).ne']
    apply (div_eq_iff (by linarith : a+1 ≠ 0)).mpr
    field_simp
    nlinarith [hli]
  let t := -Real.log c / (2*a+1)
  refine ⟨t, (priceSystem_iff_fixed ha hA _).2 ?_⟩
  rw [priceMap_shift hA]
  funext i
  rw [hlog]
  dsimp [t]
  field_simp
  ring

/-- Any two market-clearing log-price vectors differ only by a common scalar. -/
theorem endowmentEquilibrium_unique_up_to_shift {a : ℝ} {q w : I → ℝ} {K : I → I → ℝ}
    (ha : 0 < a) (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i) (hK : ∀ i j, 0 < K i j)
    (hsym : ∀ i j, K i j = K j i) {v z : I → ℝ}
    (hv : Margins (CESDemand a q w K v) (endowmentIncome q v) (endowmentIncome q v))
    (hz : Margins (CESDemand a q w K z) (endowmentIncome q z) (endowmentIncome q z)) :
    ∃ t : ℝ, ∀ i, v i = z i + t := by
  obtain ⟨s, hs⟩ := clearing_has_normalized_shift ha hq hw hK hsym hv
  obtain ⟨t, ht⟩ := clearing_has_normalized_shift ha hq hw hK hsym hz
  have hA (i j : I) : 0 < endowmentCoefficients q w K i j :=
    mul_pos (mul_pos (div_pos (hw i) (hq i)) (hK i j)) (hw j)
  have he := (existsUnique_priceSystem ha hA).unique hs ht
  refine ⟨t-s, ?_⟩
  intro i
  have hi := congrFun he i
  linarith

end MathEconLib.Examples.Trade
