/-
Copyright (c) 2026 Siyang Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu
-/
module

public import MathEconLib.Decision.CertaintyEquivalent
public import MathEconLibExamples.Decision.RiskAversion

/-!
# Certainty equivalents and risk premia: worked examples

Checked applications of `IsCertaintyEquivalent` and `IsRiskPremium`, continuing the square-root
coin of `MathEconLibExamples/Decision/RiskAversion.lean`:

* the fair coin on outcomes `1` and `4` has certainty equivalent `9/4` and risk premium `1/4`;
* the general existence, uniqueness and sign results apply to that coin: `1/4` is its only risk
  premium, and every risk premium of it is nonnegative;
* a zero-probability outcome outside the domain does not prevent existence;
* the defining equation can hold for a lottery with an inadmissible outcome, so the predicate alone
  does not certify admissibility;
* for a constant utility, which is risk averse and weakly increasing, every point is a certainty
  equivalent and a negative number is a risk premium. Uniqueness therefore needs injectivity and
  the sign result needs strict monotonicity.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.Decision.CertaintyEquivalentExamples

open RiskAversionExamples

/-- The fair coin on outcomes `1` and `4`. -/
noncomputable abbrev coin : FinDist (Fin 2) := FinDist.uniform

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma sqrt_nine_fourths : Real.sqrt (9 / 4) = 3 / 2 := by
  rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private lemma coin_admissible : ∀ a, 0 < coin.pmf a → (![1, 4] : Fin 2 → ℝ) a ∈ Set.Ici (0 : ℝ) :=
  fun a _ ↦ by fin_cases a <;> norm_num

/-- The coin has expected outcome `5/2`. -/
theorem coin_expect : coin.expect (![1, 4] : Fin 2 → ℝ) = 5 / 2 := by
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two]

/-- Two-outcome application. Under the square-root utility the coin has expected utility `3/2`, so
its certainty equivalent is `9/4`. -/
theorem coin_isCertaintyEquivalent :
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) coin ![1, 4] (9 / 4) := by
  refine ⟨by norm_num, ?_⟩
  rw [sqrt_nine_fourths]
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two, sqrt_four]

/-- The coin has risk premium `5/2 - 9/4 = 1/4`, obtained from its certainty equivalent through the
conversion. -/
theorem coin_isRiskPremium : IsRiskPremium Real.sqrt (Set.Ici 0) coin ![1, 4] (1 / 4) := by
  have h := coin_isCertaintyEquivalent.isRiskPremium
  rwa [coin_expect, show (5 / 2 - 9 / 4 : ℝ) = 1 / 4 by norm_num] at h

/-- Application of the existence and uniqueness result: the square root is continuous and strictly
increasing on `[0, ∞)`, so the coin has exactly one risk premium. -/
theorem coin_existsUnique_isRiskPremium :
    ∃! π, IsRiskPremium Real.sqrt (Set.Ici 0) coin ![1, 4] π :=
  existsUnique_isRiskPremium (convex_Ici 0) Real.continuous_sqrt.continuousOn
    Real.strictMonoOn_sqrt.injOn coin coin_admissible

/-- Application of the uniqueness result: every risk premium of the coin equals `1/4`. -/
theorem coin_isRiskPremium_iff {π : ℝ} :
    IsRiskPremium Real.sqrt (Set.Ici 0) coin ![1, 4] π ↔ π = 1 / 4 :=
  ⟨fun h ↦ h.eq_of_injOn Real.strictMonoOn_sqrt.injOn coin_isRiskPremium,
    fun h ↦ h ▸ coin_isRiskPremium⟩

/-- Application of the sign result: the square root is risk averse and strictly increasing on
`[0, ∞)`, so every risk premium of the coin is nonnegative. -/
theorem coin_riskPremium_nonneg {π : ℝ}
    (hπ : IsRiskPremium Real.sqrt (Set.Ici 0) coin ![1, 4] π) : 0 ≤ π :=
  hπ.nonneg (convex_Ici 0) lotteryRiskAverse_sqrt Real.strictMonoOn_sqrt coin_admissible

/-- Support boundary: outcome `1` has zero probability and lies outside `[0, ∞)`. Existence
requires only the positive-probability outcome `4` to lie in the domain. -/
theorem zero_prob_exists_isCertaintyEquivalent :
    ∃ c, IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (FinDist.pure (0 : Fin 2)) ![4, -5] c := by
  refine exists_isCertaintyEquivalent (convex_Ici 0) Real.continuous_sqrt.continuousOn _
    fun a ha ↦ ?_
  fin_cases a
  · norm_num
  · simp at ha

/-- Support boundary: the fair coin on `-1` and `4` has the inadmissible outcome `-1`, with
positive probability and outside `[0, ∞)`. Since `Real.sqrt (-1) = 0`, the defining equation still
holds at `c = 1`. The predicate alone therefore does not certify admissible outcomes. -/
theorem inadmissible_isCertaintyEquivalent :
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) coin ![-1, 4] 1 := by
  refine ⟨by norm_num, ?_⟩
  have h : Real.sqrt (-1) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two, sqrt_four, h]

/-- Uniqueness boundary: for a constant utility every point of the domain is a certainty equivalent
of every lottery. Uniqueness therefore needs injectivity. -/
theorem const_isCertaintyEquivalent {α : Type*} [Fintype α] (d : FinDist α) (x : α → ℝ) (c : ℝ) :
    IsCertaintyEquivalent (fun _ : ℝ ↦ (0 : ℝ)) Set.univ d x c :=
  ⟨Set.mem_univ c, (d.expect_const (0 : ℝ)).symm⟩

/-- Sign boundary: a constant utility is risk averse and weakly increasing, yet `-1` is a risk
premium of every lottery. The sign result therefore needs strict monotonicity. -/
theorem const_riskAverse_monotone_isRiskPremium_neg {α : Type*} [Fintype α] (d : FinDist α)
    (x : α → ℝ) :
    LotteryRiskAverse (fun _ : ℝ ↦ (0 : ℝ)) Set.univ ∧
      MonotoneOn (fun _ : ℝ ↦ (0 : ℝ)) Set.univ ∧
      IsRiskPremium (fun _ : ℝ ↦ (0 : ℝ)) Set.univ d x (-1) :=
  ⟨fun _ _ d _ _ ↦ (d.expect_const (0 : ℝ)).le, monotoneOn_const,
    const_isCertaintyEquivalent d x _⟩

end MathEconLib.Decision.CertaintyEquivalentExamples
