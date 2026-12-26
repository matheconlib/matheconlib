/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Choice.RationalInattention.SupportCompression

/-!
# Sharpness of Shannon support compression

For any prior, offer one matching action per state. Set the exponential
matching bonus inversely proportional to prior mass. Every optimum has
the prior itself as its marginal, including its zeros.
-/

noncomputable section
open MathEconLib.Probability MathEconLib.Choice.RI
namespace MathEconLibTest.SupportCompression

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (μ : FinDist Ω)

private def bonus (ω j : Ω) : ℝ :=
  Real.log (1 + if ω = j then (μ.pmf j)⁻¹ else 0)

private lemma exponential (ω j : Ω) : Real.exp (bonus μ ω j) =
    1 + if ω = j then (μ.pmf j)⁻¹ else 0 := by
  apply Real.exp_log
  exact add_pos_of_pos_of_nonneg one_pos
    (by split <;> first | exact inv_nonneg.mpr (μ.nonneg _) | exact le_rfl)

private lemma formula (m : FinDist Ω) (ω : Ω) :
    partition m (bonus μ ω) = 1 + m.pmf ω * (μ.pmf ω)⁻¹ := by
  simp only [partition, exponential, mul_add, mul_one, Finset.sum_add_distrib, m.sum_one,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma gain (j : Ω) :
    score μ (bonus μ) μ j = (1 + μ.pmf j * (μ.pmf j)⁻¹) / 2 := by
  have e : score μ (bonus μ) μ j = μ.expect (fun ω ↦ Real.exp (bonus μ ω j) / 2) := by
    apply expect_congr_mass
    intro ω h
    rw [formula, mul_inv_cancel₀ h.ne', one_add_one_eq_two]
  rw [e]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, exponential, ← mul_div_assoc,
    ← Finset.sum_div, mul_add, mul_one, Finset.sum_add_distrib, μ.sum_one,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma cert : Certified μ (bonus μ) μ := by
  intro j
  rw [gain]
  by_cases h : μ.pmf j = 0
  · rw [h]; norm_num
  rw [mul_inv_cancel₀ h]
  norm_num

/-- Every optimal marginal is pinned down, including actions matching null states. -/
private theorem forced (p : Ω → FinDist Ω) (hp : Optimal μ (bonus μ) p) :
    μ.finMixture p = μ := by
  have hn := ((optimal_iff μ (bonus μ) p).mp hp).2
  apply FinDist.ext
  intro j
  rcases (μ.nonneg j).eq_or_lt with h | h
  · have hs := (certified_active μ (bonus μ) _ hn j)
    have hz : score μ (bonus μ) (μ.finMixture p) j = score μ (bonus μ) μ j := by
      apply expect_congr_mass
      intro ω hw
      rw [(certified_iff_partition_eq μ (bonus μ) _ _ (cert μ)).mp hn ω hw]
    rw [hz, gain, ← h] at hs
    rw [← h]
    exact le_antisymm (le_of_not_gt fun ht ↦ by have := hs ht; norm_num at this)
      ((μ.finMixture p).nonneg j)
  · have e := (certified_iff_partition_eq μ (bonus μ) _ _ (cert μ)).mp hn j h
    rw [formula, formula] at e
    exact mul_right_cancel₀ (inv_ne_zero h.ne') (add_left_cancel e)

example : ∃ u : Ω → Ω → ℝ, (∃ p, Optimal μ u p) ∧
    ∀ p, Optimal μ u p → (μ.finMixture p).support.card = μ.support.card := by
  exact ⟨bonus μ, ⟨_, policy_optimal μ _ μ (cert μ)⟩, fun p hp ↦ by rw [forced μ p hp]⟩

end MathEconLibTest.SupportCompression
