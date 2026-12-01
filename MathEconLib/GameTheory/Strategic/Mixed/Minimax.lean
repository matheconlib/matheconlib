/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import Mathlib.Topology.Sion

/-!
# Von Neumann's minimax theorem

In a two-player game with nonempty finite action sets, let player 0 maximize and player 1 minimize
player 0's expected payoff over independent mixed actions. Player 0's security level is the
supremum, over player 0's mixed actions, of the infimum of player 0's expected payoff over player
1's mixed actions; player 1's ceiling is the infimum, over player 1's mixed actions, of the
supremum over player 0's. Every such game has a saddle point: a mixed profile at which player 0
cannot raise, and player 1 cannot lower, player 0's expected payoff by changing their own mixed
action. Player 0's expected payoff at any saddle point equals both security values, so they
coincide.

The statements concern player 0's payoff alone and assume no relation between the two players'
payoffs. In a two-player zero-sum game, where player 1 receives the negative of player 0's payoff,
the common security value is the value of the game.

## Main statements

* `StrategicGame.exists_saddlePoint_finiteExpectedPayoff`: Every two-player game with nonempty
  finite action sets has a mixed profile that is a saddle point of player 0's expected payoff.
* `StrategicGame.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint` and
  `StrategicGame.iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint`: Player 0's expected payoff at a
  saddle point is player 0's security level and player 1's ceiling.
* `StrategicGame.iSup_iInf_finiteExpectedPayoff_eq_iInf_iSup`: **Von Neumann's minimax theorem**.

## Implementation notes

Mixed profiles are the library's `FiniteMixedStrategy A`. A security value ranges over profiles `σ`
and replaces the opponent's mixed action using `Function.update`, so player 0's security level
depends only on `σ 0` and player 1's ceiling only on `σ 1`.

The proof applies Mathlib's `Sion.exists_isSaddlePointOn` to player 0's expected payoff as a
bilinear function of the two players' probability-weight vectors, with player 1's weights as the
minimizing variable. It does not reproduce von Neumann's original argument.

## References

* John von Neumann (1928), *Zur Theorie der Gesellschaftsspiele*, *Mathematische Annalen* **100**,
  295–320. [DOI: 10.1007/BF01448847](https://doi.org/10.1007/BF01448847).
* Maurice Sion (1958), *On general minimax theorems*, *Pacific Journal of Mathematics* **8**(1),
  171–176. [DOI: 10.2140/pjm.1958.8.171](https://doi.org/10.2140/pjm.1958.8.171).

## Provenance

Ported from Arthur Freitas Ramos's `minimax-theorem-lean`, *Von Neumann's minimax theorem in Lean*
(Palomar registration `PALOMAR-2026-10-01-000004`, version 1), at commit
[`0d5e3fd`](https://github.com/Arthur742Ramos/minimax-theorem-lean/tree/0d5e3fd6ec3d56f5cafa34886019c46668fcf9ff).
The source's probability vectors, expected payoff, and coordinate simplices are replaced by
`FinDist`, `StrategicGame.finiteExpectedPayoff`, and the weight vectors of `FinDist`; its value
definitions are written out here as the corresponding suprema and infima.

## Tags

minimax theorem, zero-sum games, mixed strategies, saddle points, Sion's theorem
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {A : Fin 2 → Type*} [∀ i, Fintype (A i)]

/-! ### Player 0's payoff on probability-weight vectors -/

/-- The probability-weight vectors of finite distributions. -/
private def weightVectors (α : Type*) [Fintype α] : Set (α → ℝ) :=
  Set.range fun d : FinDist α ↦ ⇑d

private lemma weightVectors_nonempty (α : Type*) [Fintype α] [Nonempty α] :
    (weightVectors α).Nonempty :=
  ⟨_, FinDist.uniform, rfl⟩

private lemma convex_weightVectors (α : Type*) [Fintype α] : Convex ℝ (weightVectors α) := by
  rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩ s t hs ht hst
  refine ⟨⟨s • ⇑d₁ + t • ⇑d₂, fun a ↦ ?_, ?_⟩, rfl⟩
  · exact add_nonneg (mul_nonneg hs (d₁.nonneg a)) (mul_nonneg ht (d₂.nonneg a))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [show ∑ a, d₁ a = 1 from d₁.sum_one, show ∑ a, d₂ a = 1 from d₂.sum_one, mul_one,
      mul_one, hst]

private lemma isCompact_weightVectors (α : Type*) [Fintype α] : IsCompact (weightVectors α) :=
  isCompact_range continuous_subtype_val

/-- Player 0's expected payoff, extended bilinearly to arbitrary weight vectors. Player 1's weights
come first, matching the minimizing variable in Sion's theorem. -/
private noncomputable def weightedPayoff (G : StrategicGame (Fin 2) A ℝ) (y : A 1 → ℝ)
    (x : A 0 → ℝ) : ℝ :=
  ∑ a : ∀ i, A i, x (a 0) * y (a 1) * G.payoff 0 a

private lemma finiteExpectedPayoff_zero_eq_weightedPayoff (G : StrategicGame (Fin 2) A ℝ)
    (σ : FiniteMixedStrategy A) :
    G.finiteExpectedPayoff 0 σ = weightedPayoff G (σ 1) (σ 0) := by
  simp only [finiteExpectedPayoff_eq_sum, Fin.prod_univ_two, smul_eq_mul, weightedPayoff]

/-- Player 0's payoff is linear in player 0's weights. -/
private noncomputable def weightedPayoffLeft (G : StrategicGame (Fin 2) A ℝ) (y : A 1 → ℝ) :
    (A 0 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := weightedPayoff G y x
  map_add' x x' := by simp only [weightedPayoff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [weightedPayoff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_assoc]

/-- Player 0's payoff is linear in player 1's weights. -/
private noncomputable def weightedPayoffRight (G : StrategicGame (Fin 2) A ℝ) (x : A 0 → ℝ) :
    (A 1 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := weightedPayoff G y x
  map_add' y y' := by
    simp only [weightedPayoff, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [weightedPayoff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuous_weightedPayoff_left (G : StrategicGame (Fin 2) A ℝ) (y : A 1 → ℝ) :
    Continuous fun x ↦ weightedPayoff G y x := by
  unfold weightedPayoff
  fun_prop

private lemma continuous_weightedPayoff_right (G : StrategicGame (Fin 2) A ℝ) (x : A 0 → ℝ) :
    Continuous fun y ↦ weightedPayoff G y x := by
  unfold weightedPayoff
  fun_prop

/-- Every expected payoff is bounded by the sum of the absolute pure payoffs. -/
private lemma abs_finiteExpectedPayoff_zero_le (G : StrategicGame (Fin 2) A ℝ)
    (σ : FiniteMixedStrategy A) :
    |G.finiteExpectedPayoff 0 σ| ≤ ∑ a : ∀ i, A i, |G.payoff 0 a| := by
  rw [finiteExpectedPayoff_zero_eq_weightedPayoff, weightedPayoff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  have h₀ : |σ 0 (a 0)| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ σ 0 (a 0) from (σ 0).nonneg (a 0))]
    exact (σ 0).pmf_le_one (a 0)
  have h₁ : |σ 1 (a 1)| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ σ 1 (a 1) from (σ 1).nonneg (a 1))]
    exact (σ 1).pmf_le_one (a 1)
  rw [abs_mul, abs_mul]
  calc |σ 0 (a 0)| * |σ 1 (a 1)| * |G.payoff 0 a| ≤ 1 * 1 * |G.payoff 0 a| := by gcongr
    _ = |G.payoff 0 a| := by rw [one_mul, one_mul]

private lemma bddBelow_range_finiteExpectedPayoff_update (G : StrategicGame (Fin 2) A ℝ)
    (σ : FiniteMixedStrategy A) (i : Fin 2) :
    BddBelow (Set.range fun τ : FinDist (A i) ↦ G.finiteExpectedPayoff 0 (Function.update σ i τ)) :=
  ⟨-∑ a : ∀ i, A i, |G.payoff 0 a|, by
    rintro _ ⟨τ, rfl⟩
    exact neg_le_of_abs_le (G.abs_finiteExpectedPayoff_zero_le _)⟩

private lemma bddAbove_range_finiteExpectedPayoff_update (G : StrategicGame (Fin 2) A ℝ)
    (σ : FiniteMixedStrategy A) (i : Fin 2) :
    BddAbove (Set.range fun τ : FinDist (A i) ↦ G.finiteExpectedPayoff 0 (Function.update σ i τ)) :=
  ⟨∑ a : ∀ i, A i, |G.payoff 0 a|, by
    rintro _ ⟨τ, rfl⟩
    exact le_of_abs_le (G.abs_finiteExpectedPayoff_zero_le _)⟩

/-! ### Saddle points and security values -/

variable [∀ i, Nonempty (A i)]

/-- **Von Neumann's minimax theorem**, saddle-point form: every two-player game with nonempty finite
action sets has a mixed profile at which player 0 cannot raise player 0's expected payoff by
changing player 0's mixed action, and player 1 cannot lower it by changing player 1's mixed
action. -/
theorem exists_saddlePoint_finiteExpectedPayoff (G : StrategicGame (Fin 2) A ℝ) :
    ∃ σ : FiniteMixedStrategy A,
      (∀ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ) ∧
      ∀ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ) := by
  -- Player 1's weights minimize; player 0's weights maximize.
  obtain ⟨_, ⟨y, rfl⟩, _, ⟨x, rfl⟩, hsaddle⟩ := Sion.exists_isSaddlePointOn
    (f := weightedPayoff G) (weightVectors_nonempty (A 1)) (convex_weightVectors (A 1))
    (isCompact_weightVectors (A 1))
    (fun x _ ↦ (G.continuous_weightedPayoff_right x).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x _ ↦ ((weightedPayoffRight G x).convexOn (convex_weightVectors _)).quasiconvexOn)
    (convex_weightVectors (A 0)) (weightVectors_nonempty (A 0)) (isCompact_weightVectors (A 0))
    (fun y _ ↦ (G.continuous_weightedPayoff_left y).upperSemicontinuous.upperSemicontinuousOn _)
    (fun y _ ↦ ((weightedPayoffLeft G y).concaveOn (convex_weightVectors _)).quasiconcaveOn)
  let σ : FiniteMixedStrategy A :=
    Function.update (Function.update (fun _ ↦ FinDist.uniform) 0 x) 1 y
  have hσ₀ : σ 0 = x := by simp [σ]
  have hσ₁ : σ 1 = y := by simp [σ]
  refine ⟨σ, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simpa [finiteExpectedPayoff_zero_eq_weightedPayoff, hσ₀, hσ₁] using
      hsaddle _ ⟨y, rfl⟩ _ ⟨τ, rfl⟩
  · simpa [finiteExpectedPayoff_zero_eq_weightedPayoff, hσ₀, hσ₁] using
      hsaddle _ ⟨τ, rfl⟩ _ ⟨x, rfl⟩

/-- Player 0's expected payoff at a saddle point is player 0's security level: the supremum over
profiles `σ'` of the infimum of player 0's expected payoff when player 1 replaces `σ' 1` by any
mixed action. -/
theorem iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint (G : StrategicGame (Fin 2) A ℝ)
    {σ : FiniteMixedStrategy A}
    (h₀ : ∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ)
    (h₁ : ∀ τ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :
    ⨆ σ' : FiniteMixedStrategy A, ⨅ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ' 1 τ) = G.finiteExpectedPayoff 0 σ := by
  apply le_antisymm
  · refine ciSup_le fun σ' ↦ ?_
    refine (ciInf_le (G.bddBelow_range_finiteExpectedPayoff_update σ' 1) (σ 1)).trans ?_
    convert h₀ (σ' 0) using 2
    funext i
    fin_cases i <;> simp
  · refine le_ciSup_of_le ?_ σ (le_ciInf h₁)
    refine ⟨∑ a : ∀ i, A i, |G.payoff 0 a|, ?_⟩
    rintro _ ⟨σ', rfl⟩
    exact (ciInf_le (G.bddBelow_range_finiteExpectedPayoff_update σ' 1) (σ 1)).trans
      (le_of_abs_le (G.abs_finiteExpectedPayoff_zero_le _))

/-- Player 0's expected payoff at a saddle point is player 1's ceiling: the infimum over profiles
`σ'` of the supremum of player 0's expected payoff when player 0 replaces `σ' 0` by any mixed
action. -/
theorem iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint (G : StrategicGame (Fin 2) A ℝ)
    {σ : FiniteMixedStrategy A}
    (h₀ : ∀ τ : FinDist (A 0),
      G.finiteExpectedPayoff 0 (Function.update σ 0 τ) ≤ G.finiteExpectedPayoff 0 σ)
    (h₁ : ∀ τ : FinDist (A 1),
      G.finiteExpectedPayoff 0 σ ≤ G.finiteExpectedPayoff 0 (Function.update σ 1 τ)) :
    ⨅ σ' : FiniteMixedStrategy A, ⨆ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ' 0 τ) = G.finiteExpectedPayoff 0 σ := by
  apply le_antisymm
  · refine ciInf_le_of_le ?_ σ (ciSup_le h₀)
    refine ⟨-∑ a : ∀ i, A i, |G.payoff 0 a|, ?_⟩
    rintro _ ⟨σ', rfl⟩
    exact (neg_le_of_abs_le (G.abs_finiteExpectedPayoff_zero_le _)).trans
      (le_ciSup (G.bddAbove_range_finiteExpectedPayoff_update σ' 0) (σ 0))
  · refine le_ciInf fun σ' ↦ ?_
    refine le_trans ?_ (le_ciSup (G.bddAbove_range_finiteExpectedPayoff_update σ' 0) (σ 0))
    convert h₁ (σ' 1) using 2
    funext i
    fin_cases i <;> simp

/-- **Von Neumann's minimax theorem**: in a finite two-player game, player 0's security level
equals player 1's ceiling for player 0's expected payoff under independent mixed actions.

No relation between the players' payoffs is assumed. In a zero-sum game, where player 1 receives
the negative of player 0's payoff, this common value is the value of the game. Both sides equal
player 0's expected payoff at the saddle point given by
`exists_saddlePoint_finiteExpectedPayoff`. -/
theorem iSup_iInf_finiteExpectedPayoff_eq_iInf_iSup (G : StrategicGame (Fin 2) A ℝ) :
    ⨆ σ : FiniteMixedStrategy A, ⨅ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ 1 τ) =
      ⨅ σ : FiniteMixedStrategy A, ⨆ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) := by
  obtain ⟨σ, h₀, h₁⟩ := G.exists_saddlePoint_finiteExpectedPayoff
  rw [G.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁,
    G.iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁]

end MathEconLib.GameTheory.StrategicGame
