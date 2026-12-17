/-
Copyright (c) 2026 Siyang Liu, Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siyang Liu, Bradford Cowgill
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
* under square-root utility, the fair coin on `0` and `2` is below the sure payoff `1`
  in increasing concave order, and their certainty equivalents are `1/2` and `1`;
* a zero-probability outcome outside the domain does not prevent existence;
* the defining equation can hold for a lottery with an inadmissible outcome, so the predicate alone
  does not certify admissibility;
* for a constant utility, which is risk averse and weakly increasing, every point is a certainty
  equivalent and a negative number is a risk premium. Uniqueness therefore needs injectivity and
  the sign result needs strict monotonicity;
* on the nonconvex domain `{0, 1}`, a utility that dips at the midpoint satisfies the wealth-form
  condition but is not risk averse. The converse wealth-form bridge therefore needs convexity.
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

/-- The fair coin on `0` and `2` is below sure `1` in increasing concave order. For square-root
utility on `[0, ∞)`, their certainty equivalents are `1/2` and `1`, respectively. -/
theorem coin_zero_two_sqrt_comparison :
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) coin ![0, 2] (1 / 2) ∧
    IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (FinDist.pure ()) (fun _ ↦ 1) 1 ∧
    (1 / 2 : ℝ) ≤ 1 := by
  have hcoin : IsCertaintyEquivalent Real.sqrt (Set.Ici 0) coin ![0, 2] (1 / 2) := by
    refine ⟨by norm_num, ?_⟩
    rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by
      nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]]
    rw [Real.sqrt_sq (by positivity)]
    norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two]
    ring
  have hsure : IsCertaintyEquivalent Real.sqrt (Set.Ici 0) (FinDist.pure ()) (fun _ ↦ 1) 1 :=
    ⟨by norm_num, (FinDist.expect_pure () (Real.sqrt ∘ fun _ ↦ 1)).symm⟩
  have horder : FinDist.IncreasingConcaveLE coin ![0, 2] (FinDist.pure ()) (fun _ ↦ 1) := by
    intro t
    rw [FinDist.expect_pure]
    have hmean : coin.expect (fun i ↦ max (t - (![0, 2] : Fin 2 → ℝ) i) 0) =
        (max t 0 + max (t - 2) 0) / 2 := by
      norm_num [FinDist.expect_eq_sum, Fin.sum_univ_two]
      ring
    rw [hmean]
    refine max_le ?_ (div_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num))
    linarith [le_max_left t 0, le_max_left (t - 2) 0]
  exact ⟨hcoin, hsure, hcoin.le_of_increasingConcaveLE hsure horder
    (by intro i; fin_cases i <;> norm_num) (by intro i; norm_num)
    Real.strictMonoOn_sqrt Real.strictConcaveOn_sqrt.concaveOn⟩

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

/-- A utility on the nonconvex domain `{0, 1}`: `0` everywhere except `-1` at the midpoint `1/2`,
which lies outside the domain. -/
noncomputable def midpointDip (t : ℝ) : ℝ := if t = 1 / 2 then -1 else 0

/-- Convexity boundary, wealth side: on `{0, 1}` the wealth-form condition holds for `midpointDip`,
because the base wealth and every outcome lie in the domain, where the utility is `0`. -/
theorem midpointDip_expect_const_add_le :
    ∀ w ∈ ({0, 1} : Set ℝ), ∀ (n : ℕ) (d : FinDist (Fin n)) (z : Fin n → ℝ), d.expect z = 0 →
      (∀ i, w + z i ∈ ({0, 1} : Set ℝ)) →
        d.expect (fun i ↦ midpointDip (w + z i)) ≤ midpointDip w := by
  intro w hw n d z _ hmem
  have hval : ∀ t ∈ ({0, 1} : Set ℝ), midpointDip t = 0 := by
    intro t ht
    rcases ht with rfl | rfl <;> norm_num [midpointDip]
  have hconst : (fun i ↦ midpointDip (w + z i)) = fun _ ↦ (0 : ℝ) :=
    funext fun i ↦ hval _ (hmem i)
  rw [hconst, FinDist.expect_const, hval w hw]

/-- Convexity boundary, lottery side: `midpointDip` is not risk averse on `{0, 1}`. The fair coin
on `0` and `1` has expected utility `0`, but its mean `1/2` has utility `-1`. Together with
`midpointDip_expect_const_add_le`, this shows that the converse wealth-form bridge
`lotteryRiskAverse_of_forall_expect_const_add_le` needs a convex domain. -/
theorem not_lotteryRiskAverse_midpointDip : ¬ LotteryRiskAverse midpointDip {0, 1} := by
  intro h
  have h' := h (Fin 2) coin ![0, 1] (by
    intro a _
    fin_cases a <;> simp)
  norm_num [coin, FinDist.expect_eq_sum, Fin.sum_univ_two, midpointDip] at h'

end MathEconLib.Decision.CertaintyEquivalentExamples
