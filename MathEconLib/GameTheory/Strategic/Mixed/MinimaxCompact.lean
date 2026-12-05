/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import MathEconLib.ForMathlib.Order.SaddlePoint
import MathEconLib.GameTheory.Strategic.Existence

/-!
# Minimax for continuous payoffs on compact action spaces

In a two-player game with nonempty compact metrizable action spaces, let player 0 maximize and
player 1 minimize player 0's expected payoff over independent mixed actions, which are Borel
probability measures. If player 0's payoff is continuous, there is a saddle point: a mixed profile
at which player 0 cannot raise, and player 1 cannot lower, player 0's expected payoff by changing
their own mixed action. Player 0's expected payoff at any saddle point equals player 0's security
level and player 1's ceiling, so they coincide.

As in `MathEconLib.GameTheory.Strategic.Mixed.Minimax`, the statements concern player 0's payoff
alone and assume no relation between the two players' payoffs. Only player 0's payoff needs to be
continuous; the game need not be an instance of `StrategicGame.Continuous`.

## Main statements

* `StrategicGame.exists_saddlePoint_mixedExtension_payoff`: Every two-player game with nonempty
  compact metrizable action spaces and continuous payoff for player 0 has a mixed profile that is a
  saddle point of player 0's expected payoff.
* `StrategicGame.iSup_iInf_mixedExtension_payoff_eq_of_saddlePoint` and
  `StrategicGame.iInf_iSup_mixedExtension_payoff_eq_of_saddlePoint`: If player 0's payoff is
  bounded and measurable, player 0's expected payoff at a saddle point is player 0's security level
  and player 1's ceiling.
* `StrategicGame.iSup_iInf_mixedExtension_payoff_eq_iInf_iSup`: Player 0's security level equals
  player 1's ceiling for continuous payoffs on compact action spaces.
* `StrategicGame.isSaddlePoint_finiteExpectedPayoff_iff_mixedExtension_payoff`,
  `StrategicGame.iSup_iInf_mixedExtension_payoff_eq_finiteExpectedPayoff` and
  `StrategicGame.iInf_iSup_mixedExtension_payoff_eq_finiteExpectedPayoff`: On finite discrete
  action spaces, the probability-measure formulation has the same saddle points and the same
  security values as the finite formulation of `MathEconLib.GameTheory.Strategic.Mixed.Minimax`.

## Implementation notes

Expected payoffs are the payoffs of `StrategicGame.mixedExtension`. Security values range over
mixed profiles `σ` and replace the opponent's mixed action using `Function.update`, as in the
finite case.

The saddle point is a mixed Nash equilibrium, given by
`StrategicGame.exists_isMixedNash_of_isCompact`, of the zero-sum game in which player 1 receives
the negative of player 0's payoff. The value equalities apply
`IsSaddlePointOn.ciSup_ciInf_eq` and `IsSaddlePointOn.ciInf_ciSup_eq`, with expected payoffs
bounded by a bound on player 0's payoff. Their proofs use only the bound, but the game-facing value
lemmas also assume that player 0's payoff is measurable, so that player 0's payoff is integrable
under every mixed profile and each expected payoff in the statement is a genuine expectation.

On finite discrete action spaces, `StrategicGame.toProbability` and `StrategicGame.toSimplex`
translate between the two formulations, including every unilateral deviation.

## References

* Irving L. Glicksberg (1952), *A further generalization of the Kakutani fixed theorem, with
  application to Nash equilibrium points*, *Proceedings of the American Mathematical Society*
  **3**(1), 170–174.
  [DOI: 10.1090/S0002-9939-1952-0046638-5](https://doi.org/10.1090/S0002-9939-1952-0046638-5).

## Tags

minimax theorem, zero-sum games, mixed strategies, saddle points, compact action spaces
-/

@[expose] public section

open MathEconLib.Probability MeasureTheory

namespace MathEconLib.GameTheory.StrategicGame

variable {A : Fin 2 → Type*} [∀ i, MeasurableSpace (A i)]

/-! ### Bounded expected payoffs -/

/-- A bound on player 0's payoff bounds player 0's expected payoff. -/
private lemma norm_mixedExtension_payoff_zero_le (G : StrategicGame (Fin 2) A ℝ) {C : ℝ}
    (hC : ∀ a, ‖G.payoff 0 a‖ ≤ C) (σ : MixedStrategy A) :
    ‖G.mixedExtension.payoff 0 σ‖ ≤ C := by
  simpa [mixedExtension] using norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun j ↦ (σ j : Measure (A j))) (Filter.Eventually.of_forall hC)

private lemma bddBelow_range_mixedExtension_payoff_update (G : StrategicGame (Fin 2) A ℝ)
    {C : ℝ} (hC : ∀ a, ‖G.payoff 0 a‖ ≤ C) (σ : MixedStrategy A) (i : Fin 2) :
    BddBelow (Set.range fun τ : ProbabilityMeasure (A i) ↦
      G.mixedExtension.payoff 0 (Function.update σ i τ)) :=
  ⟨-C, by
    rintro _ ⟨τ, rfl⟩
    exact neg_le_of_abs_le (G.norm_mixedExtension_payoff_zero_le hC _)⟩

private lemma bddAbove_range_mixedExtension_payoff_update (G : StrategicGame (Fin 2) A ℝ)
    {C : ℝ} (hC : ∀ a, ‖G.payoff 0 a‖ ≤ C) (σ : MixedStrategy A) (i : Fin 2) :
    BddAbove (Set.range fun τ : ProbabilityMeasure (A i) ↦
      G.mixedExtension.payoff 0 (Function.update σ i τ)) :=
  ⟨C, by
    rintro _ ⟨τ, rfl⟩
    exact le_of_abs_le (G.norm_mixedExtension_payoff_zero_le hC _)⟩

/-! ### The zero-sum game of player 0's payoff -/

/-- The zero-sum game in which player 0 receives player 0's payoff in `G` and player 1 receives its
negative. -/
private def zeroSumOfPayoffZero (G : StrategicGame (Fin 2) A ℝ) : StrategicGame (Fin 2) A ℝ where
  payoff i := if i = 0 then G.payoff 0 else -G.payoff 0

private lemma mixedExtension_zeroSumOfPayoffZero_payoff_zero (G : StrategicGame (Fin 2) A ℝ)
    (σ : MixedStrategy A) :
    (zeroSumOfPayoffZero G).mixedExtension.payoff 0 σ = G.mixedExtension.payoff 0 σ := by
  simp [zeroSumOfPayoffZero, mixedExtension]

private lemma mixedExtension_zeroSumOfPayoffZero_payoff_one (G : StrategicGame (Fin 2) A ℝ)
    (σ : MixedStrategy A) :
    (zeroSumOfPayoffZero G).mixedExtension.payoff 1 σ = -G.mixedExtension.payoff 0 σ := by
  simp [zeroSumOfPayoffZero, mixedExtension, integral_neg]

/-! ### Saddle points and security values -/

/-- Player 0's expected payoff at a saddle point is player 0's security level, provided player 0's
payoff is bounded and measurable: the supremum over profiles `σ'` of the infimum of player 0's
expected payoff when player 1 replaces `σ' 1` by any mixed action.

The proof uses only the bound. Measurability makes player 0's payoff integrable under every mixed
profile, so the expected payoffs are genuine expectations. -/
theorem iSup_iInf_mixedExtension_payoff_eq_of_saddlePoint (G : StrategicGame (Fin 2) A ℝ)
    (hbound : ∃ C, ∀ a, ‖G.payoff 0 a‖ ≤ C) (_hmeas : Measurable (G.payoff 0))
    {σ : MixedStrategy A}
    (h₀ : ∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ)
    (h₁ : ∀ τ : ProbabilityMeasure (A 1),
      G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ)) :
    ⨆ σ' : MixedStrategy A, ⨅ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (Function.update σ' 1 τ) = G.mixedExtension.payoff 0 σ := by
  obtain ⟨C, hC⟩ := hbound
  -- Player 1's mixed action minimizes; player 0 maximizes over whole profiles.
  have hsaddle : IsSaddlePointOn Set.univ Set.univ
      (fun (τ : ProbabilityMeasure (A 1)) (σ' : MixedStrategy A) ↦
        G.mixedExtension.payoff 0 (Function.update σ' 1 τ)) (σ 1) σ := by
    intro τ _ σ' _
    refine le_trans ?_ (h₁ τ)
    convert h₀ (σ' 0) using 2
    funext i
    fin_cases i <;> simp
  simpa only [Function.update_eq_self] using
    hsaddle.ciSup_ciInf_eq (G.bddBelow_range_mixedExtension_payoff_update hC · 1)

/-- Player 0's expected payoff at a saddle point is player 1's ceiling, provided player 0's payoff
is bounded and measurable: the infimum over profiles `σ'` of the supremum of player 0's expected
payoff when player 0 replaces `σ' 0` by any mixed action.

The proof uses only the bound. Measurability makes player 0's payoff integrable under every mixed
profile, so the expected payoffs are genuine expectations. -/
theorem iInf_iSup_mixedExtension_payoff_eq_of_saddlePoint (G : StrategicGame (Fin 2) A ℝ)
    (hbound : ∃ C, ∀ a, ‖G.payoff 0 a‖ ≤ C) (_hmeas : Measurable (G.payoff 0))
    {σ : MixedStrategy A}
    (h₀ : ∀ τ : ProbabilityMeasure (A 0),
      G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ)
    (h₁ : ∀ τ : ProbabilityMeasure (A 1),
      G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ)) :
    ⨅ σ' : MixedStrategy A, ⨆ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ' 0 τ) = G.mixedExtension.payoff 0 σ := by
  obtain ⟨C, hC⟩ := hbound
  -- Player 1 minimizes over whole profiles; player 0's mixed action maximizes.
  have hsaddle : IsSaddlePointOn Set.univ Set.univ
      (fun (σ' : MixedStrategy A) (τ : ProbabilityMeasure (A 0)) ↦
        G.mixedExtension.payoff 0 (Function.update σ' 0 τ)) σ (σ 0) := by
    intro σ' _ τ _
    refine (h₀ τ).trans ?_
    convert h₁ (σ' 1) using 2
    funext i
    fin_cases i <;> simp
  simpa only [Function.update_eq_self] using
    hsaddle.ciInf_ciSup_eq (G.bddAbove_range_mixedExtension_payoff_update hC · 0)

/-! ### Agreement with finite mixed actions -/

section Finite

variable [∀ i, Fintype (A i)] [∀ i, DiscreteMeasurableSpace (A i)]

private lemma finiteExpectedPayoff_eq_mixedExtension_payoff (G : StrategicGame (Fin 2) A ℝ)
    (i : Fin 2) (σ : FiniteMixedStrategy A) :
    G.finiteExpectedPayoff i σ = G.mixedExtension.payoff i (toProbability σ) := by
  rw [mixedExtension_payoff_eq_finiteExpectedPayoff, toSimplex_toProbability]

/-- Replacing one player's probability measure in the measure profile of finite weights is the
same as replacing that player's weights. -/
private lemma mixedExtension_payoff_update_toProbability (G : StrategicGame (Fin 2) A ℝ)
    (σ : FiniteMixedStrategy A) (i : Fin 2) (τ : FinDist (A i)) :
    G.mixedExtension.payoff 0
        (Function.update (toProbability σ) i (ProbabilityMeasure.equivStdSimplex.symm τ)) =
      G.finiteExpectedPayoff 0 (Function.update σ i τ) := by
  rw [finiteExpectedPayoff_eq_mixedExtension_payoff, toProbability_update]

/-- On finite discrete action spaces, a profile of finite weights is a saddle point of player 0's
finite expected payoff exactly when its profile of probability measures is a saddle point of player
0's expected payoff under `mixedExtension`. Each side quantifies over all unilateral deviations of
its own kind. -/
theorem isSaddlePoint_finiteExpectedPayoff_iff_mixedExtension_payoff
    (G : StrategicGame (Fin 2) A ℝ) (σ : FiniteMixedStrategy A) :
    ((∀ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) ↔
      (∀ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update (toProbability σ) 0 τ) ≤
          G.mixedExtension.payoff 0 (toProbability σ)) ∧
      ∀ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (toProbability σ) ≤
          G.mixedExtension.payoff 0 (Function.update (toProbability σ) 1 τ) := by
  simp only [← ProbabilityMeasure.equivStdSimplex.symm.forall_congr_right,
    mixedExtension_payoff_update_toProbability, ← finiteExpectedPayoff_eq_mixedExtension_payoff]

/-- On finite discrete action spaces, player 0's security level over probability measures equals
player 0's security level over finite weights. -/
theorem iSup_iInf_mixedExtension_payoff_eq_finiteExpectedPayoff (G : StrategicGame (Fin 2) A ℝ) :
    ⨆ σ : MixedStrategy A, ⨅ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (Function.update σ 1 τ) =
      ⨆ σ : FiniteMixedStrategy A, ⨅ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ 1 τ) := by
  have hσ : Function.Surjective (toProbability : FiniteMixedStrategy A → MixedStrategy A) :=
    fun σ ↦ ⟨toSimplex σ, toProbability_toSimplex σ⟩
  rw [← hσ.iSup_comp]
  refine iSup_congr fun σ ↦ ?_
  rw [← ProbabilityMeasure.equivStdSimplex.symm.surjective.iInf_comp]
  simp only [mixedExtension_payoff_update_toProbability]

/-- On finite discrete action spaces, player 1's ceiling over probability measures equals player
1's ceiling over finite weights. -/
theorem iInf_iSup_mixedExtension_payoff_eq_finiteExpectedPayoff (G : StrategicGame (Fin 2) A ℝ) :
    ⨅ σ : MixedStrategy A, ⨆ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ 0 τ) =
      ⨅ σ : FiniteMixedStrategy A, ⨆ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) := by
  have hσ : Function.Surjective (toProbability : FiniteMixedStrategy A → MixedStrategy A) :=
    fun σ ↦ ⟨toSimplex σ, toProbability_toSimplex σ⟩
  rw [← hσ.iInf_comp]
  refine iInf_congr fun σ ↦ ?_
  rw [← ProbabilityMeasure.equivStdSimplex.symm.surjective.iSup_comp]
  simp only [mixedExtension_payoff_update_toProbability]

end Finite

section Compact

variable [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]

omit [∀ i, MeasurableSpace (A i)] in
/-- A continuous payoff for player 0 on compact action spaces is bounded. -/
private lemma exists_norm_payoff_zero_le (G : StrategicGame (Fin 2) A ℝ)
    (hG : Continuous (G.payoff 0)) : ∃ C, ∀ a, ‖G.payoff 0 a‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨C, fun a ↦ hC a (Set.mem_univ a)⟩

variable [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)]

/-- **Minimax theorem for compact action spaces**, saddle-point form: every two-player game with
nonempty compact metrizable action spaces in which player 0's payoff is continuous has a mixed
profile at which player 0 cannot raise player 0's expected payoff by changing player 0's mixed
action, and player 1 cannot lower it by changing player 1's mixed action. -/
theorem exists_saddlePoint_mixedExtension_payoff [∀ i, Nonempty (A i)]
    (G : StrategicGame (Fin 2) A ℝ) (hG : Continuous (G.payoff 0)) :
    ∃ σ : MixedStrategy A,
      (∀ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ 0 τ) ≤ G.mixedExtension.payoff 0 σ) ∧
      ∀ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 σ ≤ G.mixedExtension.payoff 0 (Function.update σ 1 τ) := by
  have hcont : (zeroSumOfPayoffZero G).Continuous :=
    ⟨fun i ↦ by
      dsimp only [zeroSumOfPayoffZero]
      split_ifs
      exacts [hG, hG.neg]⟩
  obtain ⟨σ, hσ⟩ := (zeroSumOfPayoffZero G).exists_isMixedNash_of_isCompact
  have hle (i : Fin 2) (τ : ProbabilityMeasure (A i)) :
      (zeroSumOfPayoffZero G).mixedExtension.payoff i (Function.update σ i τ) ≤
        (zeroSumOfPayoffZero G).mixedExtension.payoff i σ :=
    ((isMixedNash_iff _ σ).1 hσ).2 i τ (hcont.continuous_payoff i).integrable
  refine ⟨σ, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simpa only [mixedExtension_zeroSumOfPayoffZero_payoff_zero] using hle 0 τ
  · simpa only [mixedExtension_zeroSumOfPayoffZero_payoff_one, neg_le_neg_iff] using hle 1 τ

/-- **Minimax theorem for compact action spaces**: in a two-player game with nonempty compact
metrizable action spaces in which player 0's payoff is continuous, player 0's security level
equals player 1's ceiling for player 0's expected payoff under independent mixed actions.

No relation between the players' payoffs is assumed. Both sides equal player 0's expected payoff
at the saddle point given by `exists_saddlePoint_mixedExtension_payoff`. -/
theorem iSup_iInf_mixedExtension_payoff_eq_iInf_iSup [∀ i, Nonempty (A i)]
    (G : StrategicGame (Fin 2) A ℝ) (hG : Continuous (G.payoff 0)) :
    ⨆ σ : MixedStrategy A, ⨅ τ : ProbabilityMeasure (A 1),
        G.mixedExtension.payoff 0 (Function.update σ 1 τ) =
      ⨅ σ : MixedStrategy A, ⨆ τ : ProbabilityMeasure (A 0),
        G.mixedExtension.payoff 0 (Function.update σ 0 τ) := by
  obtain ⟨σ, h₀, h₁⟩ := G.exists_saddlePoint_mixedExtension_payoff hG
  have hbound := G.exists_norm_payoff_zero_le hG
  rw [G.iSup_iInf_mixedExtension_payoff_eq_of_saddlePoint hbound hG.measurable h₀ h₁,
    G.iInf_iSup_mixedExtension_payoff_eq_of_saddlePoint hbound hG.measurable h₀ h₁]

end Compact

end MathEconLib.GameTheory.StrategicGame
