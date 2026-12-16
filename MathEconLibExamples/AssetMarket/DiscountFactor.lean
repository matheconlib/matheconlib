/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.DiscountFactorMeasure
public import MathEconLibExamples.AssetMarket.Pricing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Discount factors with and without full support

In the two-state replication example an equal-weight prior gives a unique positive
discount factor. A second family of complete markets prices the first unit claim at
one and the second at `r`. With all probability on the first state, `r = 0` permits
distinct strictly positive factors and a statewise arbitrage. For `r = 1` the market
is arbitrage-free but the pricing equation has no solution under that prior.
-/

@[expose] public section

open MathEconLib.AssetMarket MathEconLib.Probability

namespace MathEconLib.Examples

namespace TwoState

/-- The two equally likely states have prices `1/4` and `1/2`. -/
theorem sdf : market.IsSDF FinDist.uniform ![1 / 2, 1] := by
  rw [Market.isSDF_iff_isStatePrice]
  have he : (FinDist.uniform.pmf : Fin 2 → ℝ) * ![1 / 2, 1] = ![1 / 4, 1 / 2] := by
    ext ω
    fin_cases ω <;> norm_num [FinDist.uniform_pmf]
  rw [he]
  exact price_vector

theorem unique_pos_sdf :
    ∃! m, (∀ ω, 0 < m ω) ∧ market.IsSDF FinDist.uniform m := by
  rw [Market.existsUnique_pos_isSDF_iff]
  exact ⟨fun ω ↦ by norm_num [FinDist.uniform_pmf], noArbitrage, complete⟩

/-- Read the discount bond price directly from the factor's mean. -/
theorem discount_bond :
    FinDist.uniform.expect (![1 / 2, 1] : Fin 2 → ℝ) = 3 / 4 := by
  have hb : market.delivery (Pi.single 0 1) = 1 := by
    rw [Market.delivery_single_one]
    ext ω
    fin_cases ω <;> rfl
  rw [← sdf.cost_eq_expect_of_delivery_one FinDist.uniform hb, Market.cost_single_one]
  rfl

end TwoState

namespace NullState

/-- The second state is economically possible but has zero prior mass. -/
noncomputable def prior : FinDist (Fin 2) := FinDist.pure 0

/-- Both unit claims trade. The price of the second one is the variable quote. -/
noncomputable def quoted (r : ℝ) : Market (Fin 2) (Fin 2) where
  price := ![1, r]
  payoff := 1

theorem complete (r : ℝ) : (quoted r).IsComplete := by
  apply (quoted r).isComplete_iff_surjective.mpr
  intro y
  exact ⟨y, by simp [Market.delivery_apply, quoted]⟩

/-- The prior can represent the prices precisely at the zero quote. The off-support
value is arbitrary. -/
theorem sdf_iff (m : Fin 2 → ℝ) (r : ℝ) :
    (quoted r).IsSDF prior m ↔ m 0 = 1 ∧ r = 0 := by
  rw [Market.isSDF_iff_isStatePrice, Market.isStatePrice_iff_transpose_mulVec_eq]
  simp only [quoted, Matrix.transpose_one, Matrix.one_mulVec]
  constructor
  · intro h
    constructor
    · simpa [prior, FinDist.pure_pmf] using congrFun h 0
    · simpa [prior, FinDist.pure_pmf] using (congrFun h 1).symm
  · rintro ⟨h, rfl⟩
    ext i
    fin_cases i <;> simp [prior, h]

theorem two_positive_factors :
    (∃ m n, (∀ ω, 0 < m ω) ∧ (∀ ω, 0 < n ω) ∧
      (quoted 0).IsSDF prior m ∧ (quoted 0).IsSDF prior n ∧
      m ≠ n ∧ m =ᵐ[prior.toMeasure] n) := by
  have hm := (sdf_iff ![1, 1] 0).mpr ⟨rfl, rfl⟩
  have hn := (sdf_iff ![1, 2] 0).mpr ⟨rfl, rfl⟩
  refine ⟨_, _, ?_, ?_, hm, hn, ?_, (complete 0).ae_eq_of_isSDF hm hn⟩
  · intro ω
    fin_cases ω <;> norm_num
  · intro ω
    fin_cases ω <;> norm_num
  · intro h
    have := congrFun h 1
    norm_num at this

theorem arbitrage : (quoted 0).IsArbitrage (Pi.single 1 1) := by
  unfold Market.IsArbitrage
  rw [Market.cost_single_one, Market.delivery_single_one]
  refine ⟨le_rfl, ?_, Or.inr ⟨1, ?_⟩⟩
  · intro ω
    fin_cases ω <;> simp [quoted, Matrix.col]
  · simp [quoted, Matrix.col]

theorem noArbitrage_no_sdf : (quoted 1).NoArbitrage ∧ ¬∃ m, (quoted 1).IsSDF prior m := by
  constructor
  · apply (quoted 1).noArbitrage_iff_exists_pos_isStatePrice.mpr
    refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, ?_⟩
    rw [Market.isStatePrice_iff_transpose_mulVec_eq]
    simp only [quoted, Matrix.transpose_one, Matrix.one_mulVec]
    ext ω
    fin_cases ω <;> rfl
  · rintro ⟨m, hm⟩
    exact one_ne_zero ((sdf_iff m 1).mp hm).2

end NullState

end MathEconLib.Examples
