/-
Copyright (c) 2026 Arthur Freitas Ramos, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, Bo Cowgill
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

* `StrategicGame.iSup_finiteExpectedPayoff_update_eq_iSup_pure` and
  `StrategicGame.iInf_finiteExpectedPayoff_update_eq_iInf_pure`: A pure deviation attains
  each unilateral extremum of a player's expected payoff.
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

/-! ### Unilateral payoff extrema -/

section UnilateralExtrema

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]

/-- With the other players' laws fixed, a pure deviation by player `i` attains the highest
expected payoff to player `k`. -/
theorem iSup_finiteExpectedPayoff_update_eq_iSup_pure (G : StrategicGame I A ℝ)
    (k : I) (σ : FiniteMixedStrategy A) (i : I) [DecidableEq (A i)] :
    (⨆ τ : FinDist (A i), G.finiteExpectedPayoff k (Function.update σ i τ)) =
      ⨆ a : A i, G.finiteExpectedPayoff k (Function.update σ i (FinDist.pure a)) := by
  let f (a : A i) := G.finiteExpectedPayoff k (Function.update σ i (FinDist.pure a))
  have : Nonempty (A i) := (σ i).exists_pmf_pos.elim fun a _ ↦ ⟨a⟩
  have : Nonempty (FinDist (A i)) := ⟨σ i⟩
  obtain ⟨a, ha⟩ := Finite.exists_max f
  have h (τ : FinDist (A i)) : G.finiteExpectedPayoff k (Function.update σ i τ) ≤ f a := by
    rw [G.finiteExpectedPayoff_update_eq_expect, ← τ.expect_const (f a)]
    exact τ.expect_mono _ _ ha
  apply le_antisymm
  · exact (ciSup_le h).trans (le_ciSup (Set.finite_range f).bddAbove a)
  · apply ciSup_le
    intro b
    exact le_ciSup ⟨f a, Set.forall_mem_range.mpr h⟩ (FinDist.pure b)

/-- With the other players' laws fixed, a pure deviation by player `i` attains the lowest
expected payoff to player `k`. -/
theorem iInf_finiteExpectedPayoff_update_eq_iInf_pure (G : StrategicGame I A ℝ)
    (k : I) (σ : FiniteMixedStrategy A) (i : I) [DecidableEq (A i)] :
    (⨅ τ : FinDist (A i), G.finiteExpectedPayoff k (Function.update σ i τ)) =
      ⨅ a : A i, G.finiteExpectedPayoff k (Function.update σ i (FinDist.pure a)) := by
  let f (a : A i) := G.finiteExpectedPayoff k (Function.update σ i (FinDist.pure a))
  have : Nonempty (A i) := (σ i).exists_pmf_pos.elim fun a _ ↦ ⟨a⟩
  have : Nonempty (FinDist (A i)) := ⟨σ i⟩
  obtain ⟨a, ha⟩ := Finite.exists_min f
  have h (τ : FinDist (A i)) : f a ≤ G.finiteExpectedPayoff k (Function.update σ i τ) := by
    rw [G.finiteExpectedPayoff_update_eq_expect, ← τ.expect_const (f a)]
    exact τ.expect_mono _ _ ha
  apply le_antisymm
  · apply le_ciInf
    intro b
    exact ciInf_le ⟨f a, Set.forall_mem_range.mpr h⟩ (FinDist.pure b)
  · exact (ciInf_le (Set.finite_range f).bddBelow a).trans (le_ciInf h)

end UnilateralExtrema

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
  refine ⟨FinDist.mixture ⟨s, hs, by linarith⟩ d₁ d₂, funext fun a ↦ ?_⟩
  have ht' : 1 - s = t := by linarith
  simpa [ht'] using FinDist.mixture_pmf ⟨s, hs, by linarith⟩ d₁ d₂ a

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
  have h (a : ∀ i, A i) : |G.payoff 0 a| ≤ ∑ a : ∀ i, A i, |G.payoff 0 a| :=
    Finset.single_le_sum (fun b _ ↦ abs_nonneg (G.payoff 0 b)) (Finset.mem_univ a)
  unfold finiteExpectedPayoff
  rw [abs_le]
  constructor
  · rw [← FinDist.expect_const (FinDist.productD σ) (-∑ a : ∀ i, A i, |G.payoff 0 a|)]
    exact FinDist.expect_mono _ _ _ fun a ↦ neg_le_of_abs_le (h a)
  · rw [← FinDist.expect_const (FinDist.productD σ) (∑ a : ∀ i, A i, |G.payoff 0 a|)]
    exact FinDist.expect_mono _ _ _ fun a ↦ le_of_abs_le (h a)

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

/-- **Von Neumann's minimax theorem**, saddle-point form: every two-player game with nonempty finite
action sets has a mixed profile at which player 0 cannot raise player 0's expected payoff by
changing player 0's mixed action, and player 1 cannot lower it by changing player 1's mixed
action. -/
theorem exists_saddlePoint_finiteExpectedPayoff [∀ i, Nonempty (A i)]
    (G : StrategicGame (Fin 2) A ℝ) :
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
  let σ : FiniteMixedStrategy A := (piFinTwoEquiv fun i ↦ FinDist (A i)).symm (x, y)
  have hσ₀ : σ 0 = x := rfl
  have hσ₁ : σ 1 = y := rfl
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
  have : Nonempty (FiniteMixedStrategy A) := ⟨σ⟩
  have : Nonempty (FinDist (A 1)) := ⟨σ 1⟩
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
  have : Nonempty (FiniteMixedStrategy A) := ⟨σ⟩
  have : Nonempty (FinDist (A 0)) := ⟨σ 0⟩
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
theorem iSup_iInf_finiteExpectedPayoff_eq_iInf_iSup [∀ i, Nonempty (A i)]
    (G : StrategicGame (Fin 2) A ℝ) :
    ⨆ σ : FiniteMixedStrategy A, ⨅ τ : FinDist (A 1),
        G.finiteExpectedPayoff 0 (Function.update σ 1 τ) =
      ⨅ σ : FiniteMixedStrategy A, ⨆ τ : FinDist (A 0),
        G.finiteExpectedPayoff 0 (Function.update σ 0 τ) := by
  obtain ⟨σ, h₀, h₁⟩ := G.exists_saddlePoint_finiteExpectedPayoff
  rw [G.iSup_iInf_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁,
    G.iInf_iSup_finiteExpectedPayoff_eq_of_saddlePoint h₀ h₁]

end MathEconLib.GameTheory.StrategicGame
