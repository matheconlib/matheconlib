/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed Nash equilibria of a six-player harmonic game

Players choose signs independently. Within each pair, the players take opposite sides of
a matching-pennies bet. Its signed stake is the dot product of the other two pairs' signs.
The unit-weight harmonic identity holds at every pure profile. At equilibrium both members
of at least one pair must randomize uniformly; the four remaining players are unrestricted.

This adapts the harmonicity calculation and the Nash-set part of Lemma 2 in §2 of Wang
(2026). The source Lean proof works with signed means. Here we derive the mixed payoffs
from the finite product law and test all unilateral changes of distribution. We do not
cover the diagonal distance or gap, the learning dynamics, or any convergence rate.

## References

* Yuanhongde Wang (2026), *Polynomial Last-Iterate Convergence in Harmonic Games*,
  [preprint, v1.0.0](https://doi.org/10.5281/zenodo.25277085).
  [Source](https://github.com/zianyan233/harmonic-games-sublinear-ftrl-plus),
  `lean/HarmonicRates.lean`: `harmonic`, `mixed_extension`, `nash_iff`.
* Davide Legacci, Panayotis Mertikopoulos, Christos Papadimitriou, Georgios Piliouras
  and Bary Pradelski (2024), *No-Regret Learning in Harmonic Games: Extrapolation in
  the Face of Conflicting Interests*, [NeurIPS 37](https://doi.org/10.52202/079017-3931),
  Definition 1 and the rate conjecture in §5, p. 10 (motivation only).
-/

noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.HarmonicPairs

/-- Pair indices cycle modulo three. Action 0 means −1 and action 1 means +1.
The second member of a pair receives the stake on agreement, the first on disagreement. -/
@[expose] public def game : StrategicGame (Fin 3 × Fin 2) (fun _ ↦ Fin 2) ℝ where
  payoff i s :=
    let j := i.1
    let x := fun k ↦ if s k = 0 then (-1 : ℝ) else 1
    (if i.2 = 0 then -1 else 1) * (x (j, 0) * x (j, 1)) *
      (x (j + 1, 0) * x (j + 2, 0) + x (j + 1, 1) * x (j + 2, 1))

private abbrev Player := Fin 3 × Fin 2

private def sign (a : Fin 2) : ℝ := if a = 0 then -1 else 1

private def bias (p : FinDist (Fin 2)) : ℝ := p 1 - p 0

private def stake (x : Player → ℝ) (j : Fin 3) : ℝ :=
  x (j + 1, 0) * x (j + 2, 0) + x (j + 1, 1) * x (j + 2, 1)

/-- Summed over all players and both replacement actions, the payoff losses cancel. -/
public theorem harmonic (s : Fin 3 × Fin 2 → Fin 2) :
    ∑ i, ∑ a, (game.payoff i s - game.payoff i (Function.update s i a)) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  simp [Fin.sum_univ_two, game, Function.update_apply, -ite_mul, -mul_ite]

-- Each term uses both signs in pair j and one sign in each other pair.
private def term (j : Fin 3) (k : Fin 2) (x : Player → ℝ) : ℝ :=
  x (j, 0) * x (j, 1) * (x (j + 1, k) * x (j + 2, k))

private lemma term_eq_prod (j : Fin 3) (k : Fin 2) (x : Player → ℝ) :
    term j k x = ∏ i : Player, if i.1 = j ∨ i.2 = k then x i else 1 := by
  rw [Fintype.prod_prod_type]
  fin_cases j <;> fin_cases k <;>
    norm_num [term, Fin.prod_univ_three, Fin.prod_univ_two, Fin.reduceAdd] <;> ring

private lemma mean_term (σ : Player → FinDist (Fin 2)) (j : Fin 3) (k : Fin 2) :
    (∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j k (sign ∘ s)) =
      term j k (bias ∘ σ) := by
  let f (i : Player) (a : Fin 2) := if i.1 = j ∨ i.2 = k then sign a else 1
  calc
    _ = (FinDist.productD σ).expect (fun s : Player → Fin 2 ↦ ∏ i, f i (s i)) := by
      rw [FinDist.expect_eq_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [term_eq_prod, smul_eq_mul]
      rfl
    _ = ∏ i, (σ i).expect (f i) := FinDist.expect_productD_prod σ f
    _ = _ := by
      rw [term_eq_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i.1 = j ∨ i.2 = k
      · simp [f, h, FinDist.expect_eq_sum, Fin.sum_univ_two, sign, bias]
        ring
      · simp [f, h, FinDist.expect_const]

private lemma expected (σ : Player → FinDist (Fin 2)) (j : Fin 3) (r : Fin 2) :
    game.finiteExpectedPayoff (j, r) σ =
      sign r * (bias (σ (j, 0)) * bias (σ (j, 1))) * stake (bias ∘ σ) j := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum]
  calc
    _ = sign r * ((∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j 0 (sign ∘ s)) +
        ∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j 1 (sign ∘ s)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [game, smul_eq_mul, term, Function.comp_apply, sign]
      ring
    _ = _ := by
      rw [mean_term, mean_term]
      simp only [term, stake, Function.comp_apply]
      ring

-- If the stake is nonzero, the four pure deviations force both biases to vanish.
-- Conversely, zero biases or a zero stake make every mixed deviation unprofitable.
private lemma pair_incentives (a b d : ℝ) :
    ((∀ p, -(bias p * b) * d ≤ -(a * b) * d) ∧
      (∀ p, a * bias p * d ≤ a * b * d)) ↔ (a = 0 ∧ b = 0) ∨ d = 0 := by
  constructor
  · rintro ⟨h, g⟩
    have h₀ := h (FinDist.pure 0)
    have h₁ := h (FinDist.pure 1)
    have g₀ := g (FinDist.pure 0)
    have g₁ := g (FinDist.pure 1)
    have b₀ : bias (FinDist.pure 0) = -1 := by simp [bias]
    have b₁ : bias (FinDist.pure 1) = 1 := by simp [bias]
    rw [b₀] at h₀ g₀
    rw [b₁] at h₁ g₁
    by_cases hd : d = 0
    · exact Or.inr hd
    have ha : a * d = 0 := by linarith
    have hb : b * d = 0 := by linarith
    exact Or.inl ⟨(mul_eq_zero.mp ha).resolve_right hd, (mul_eq_zero.mp hb).resolve_right hd⟩
  · rintro (⟨rfl, rfl⟩ | rfl) <;> simp

private lemma nash_by_pairs (σ : Player → FinDist (Fin 2)) :
    game.IsFiniteMixedNash σ ↔ ∀ j : Fin 3,
      (bias (σ (j, 0)) = 0 ∧ bias (σ (j, 1)) = 0) ∨ stake (bias ∘ σ) j = 0 := by
  rw [StrategicGame.isFiniteMixedNash_iff, Prod.forall]
  apply forall_congr'
  intro j
  rw [Fin.forall_fin_two, ← pair_incentives]
  simp [expected, sign, stake]

-- The three stakes cannot all be zero for three nonzero planar vectors:
-- the determinant of their Gram matrix vanishes.
private lemma zero_pair (x : Player → ℝ) :
    (∀ j : Fin 3, (x (j, 0) = 0 ∧ x (j, 1) = 0) ∨ stake x j = 0) ↔
      ∃ j : Fin 3, x (j, 0) = 0 ∧ x (j, 1) = 0 := by
  constructor
  · intro h
    by_contra hn
    have nz (j : Fin 3) : ¬(x (j, 0) = 0 ∧ x (j, 1) = 0) := fun e ↦ hn ⟨j, e⟩
    have hs (j : Fin 3) : stake x j = 0 := (h j).resolve_left (nz j)
    let q (j : Fin 3) := x (j, 0) ^ 2 + x (j, 1) ^ 2
    have pos (j : Fin 3) : 0 < q j := by
      by_cases hj : x (j, 0) = 0
      · have hy : x (j, 1) ≠ 0 := fun e ↦ nz j ⟨hj, e⟩
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hj) (sq_nonneg _)
    have gram : q 0 * q 1 * q 2 =
        q 0 * stake x 0 ^ 2 + q 1 * stake x 1 ^ 2 + q 2 * stake x 2 ^ 2 -
          2 * stake x 0 * stake x 1 * stake x 2 := by
      norm_num [q, stake, Fin.reduceAdd]
      ring
    simp only [hs, sq, mul_zero, add_zero, sub_zero] at gram
    exact (mul_pos (mul_pos (pos 0) (pos 1)) (pos 2)).ne' gram
  · rintro ⟨i, hi, hi'⟩ j
    have cycle : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := by decide
    rcases cycle i j with rfl | rfl | rfl
    · exact Or.inl ⟨hi, hi'⟩
    · right; simp [stake, hi, hi']
    · right; simp [stake, hi, hi']

private lemma bias_eq_zero (p : FinDist (Fin 2)) : bias p = 0 ↔ p = FinDist.uniform := by
  constructor
  · intro h
    unfold bias at h
    have hp : p 0 + p 1 = 1 := p.sum_pmf_two
    ext i
    fin_cases i <;> norm_num <;> linarith
  · rintro rfl
    simp [bias]

/-- A mixed profile is Nash exactly when some pair consists of two fair coins.
This includes profiles where any or all of the other four players play pure actions. -/
public theorem isFiniteMixedNash_iff (σ : Fin 3 × Fin 2 → FinDist (Fin 2)) :
    game.IsFiniteMixedNash σ ↔ ∃ j : Fin 3, ∀ r : Fin 2, σ (j, r) = FinDist.uniform := by
  rw [nash_by_pairs]
  refine (zero_pair (bias ∘ σ)).trans ?_
  simp only [Function.comp_apply, bias_eq_zero, Fin.forall_fin_two]

end MathEconLibExamples.GameTheory.HarmonicPairs

end
