/-
Copyright (c) 2026 Yuanhongde Wang, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang, Bo Cowgill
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
The squared Euclidean distance to equilibrium in signed means is the smallest squared pair
norm. The sum of best unilateral gains is a sum of the absolute stakes weighted by the
absolute signed means in each pair.

This adapts the harmonicity calculation and Lemma 2 in §2 of Wang (2026). We derive
the mixed payoffs from the finite product law and test all unilateral changes of
distribution. The distance and gap formulas apply to all mixed profiles and specialize
to the diagonal formulas of Lemma 2.

## References

* Yuanhongde Wang (2026), *Polynomial Last-Iterate Convergence in Harmonic Games*,
  [preprint, v1.0.0](https://doi.org/10.5281/zenodo.25277085).
  [Lemma 2](https://github.com/zianyan233/harmonic-games-sublinear-ftrl-plus/blob/ae5b1cc4f2949a8f3fba19756a349f8ea7529857/paper/main.tex#L115-L132).
  [Lean source](https://github.com/zianyan233/harmonic-games-sublinear-ftrl-plus/blob/ae5b1cc4f2949a8f3fba19756a349f8ea7529857/lean/HarmonicRates.lean),
  `harmonic`, `mixed_extension`, `nash_iff`, and the diagonal `exact_distance`.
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

/-- The mean of a sign with law `p`, where action 0 means −1 and action 1 means +1. -/
@[expose] public def bias (p : FinDist (Fin 2)) : ℝ := p 1 - p 0

/-- The signed stake of pair `j`, the dot product of the other two pairs' signed means. -/
@[expose] public def stake (x : Fin 3 × Fin 2 → ℝ) (j : Fin 3) : ℝ :=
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
  let f (i : Player) (a : Fin 2) :=
    σ i a * (if i.1 = j ∨ i.2 = k then sign a else 1)
  calc
    _ = ∑ s : Player → Fin 2, ∏ i, f i (s i) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [term_eq_prod, ← Finset.prod_mul_distrib]
      rfl
    _ = ∏ i, ∑ a, f i a := (Fintype.prod_sum (κ := fun _ ↦ Fin 2) f).symm
    _ = _ := by
      rw [term_eq_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i.1 = j ∨ i.2 = k
      · simp [f, h, Fin.sum_univ_two, sign, bias]
        ring
      · simp only [f, ite_eq_right h, mul_one]
        exact (σ i).sum_one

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

/-- Squared Euclidean distance between two profiles in signed-mean coordinates. -/
@[expose] public def profileDistanceSq (σ τ : Fin 3 × Fin 2 → FinDist (Fin 2)) : ℝ :=
  ∑ j : Fin 3, ∑ r : Fin 2, (bias (σ (j, r)) - bias (τ (j, r))) ^ 2

/-- The squared Euclidean norm of the two signed means in pair `j`. -/
@[expose] public def pairNormSq (σ : Fin 3 × Fin 2 → FinDist (Fin 2)) (j : Fin 3) : ℝ :=
  bias (σ (j, 0)) ^ 2 + bias (σ (j, 1)) ^ 2

/-- The least squared norm among the three pairs of signed means. -/
@[expose] public def minPairNormSq (σ : Fin 3 × Fin 2 → FinDist (Fin 2)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (pairNormSq σ)

/-- The least squared distance to a Nash profile is the smallest squared pair norm.
A closest Nash profile plays uniformly in a minimizing pair and agrees elsewhere. -/
public theorem isLeast_profileDistanceSq_nash (σ : Fin 3 × Fin 2 → FinDist (Fin 2)) :
    IsLeast {d | ∃ τ, game.IsFiniteMixedNash τ ∧ profileDistanceSq σ τ = d}
      (minPairNormSq σ) := by
  have hu : bias FinDist.uniform = 0 := (bias_eq_zero _).2 rfl
  constructor
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (pairNormSq σ)
    let τ : Player → FinDist (Fin 2) := fun i ↦ if i.1 = j then FinDist.uniform else σ i
    refine ⟨τ, (isFiniteMixedNash_iff τ).2 ⟨j, fun r ↦ by simp [τ]⟩, ?_⟩
    rw [profileDistanceSq, Finset.sum_eq_single j]
    · simpa [τ, Fin.sum_univ_two, hu, pairNormSq, minPairNormSq] using hj.symm
    · intro k _ hk
      simp [τ, hk]
    · simp
  · rintro d ⟨τ, hτ, rfl⟩
    obtain ⟨j, hj⟩ := (isFiniteMixedNash_iff τ).1 hτ
    calc
      _ ≤ pairNormSq σ j := Finset.inf'_le _ (Finset.mem_univ j)
      _ = ∑ r : Fin 2, (bias (σ (j, r)) - bias (τ (j, r))) ^ 2 := by
        simp [Fin.sum_univ_two, pairNormSq, hj, hu]
      _ ≤ profileDistanceSq σ τ := by
        unfold profileDistanceSq
        exact Finset.single_le_sum
          (f := fun k ↦ ∑ r : Fin 2, (bias (σ (k, r)) - bias (τ (k, r))) ^ 2)
          (fun k _ ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- The profile that repeats the same two mixed strategies in every pair. -/
@[expose] public def diagonalProfile (p : Fin 2 → FinDist (Fin 2)) :
    Fin 3 × Fin 2 → FinDist (Fin 2) := fun i ↦ p i.2

/-- The squared distance of a diagonal profile to Nash is the squared norm of its pair. -/
public theorem isLeast_profileDistanceSq_nash_diagonal (p : Fin 2 → FinDist (Fin 2)) :
    IsLeast {d | ∃ τ, game.IsFiniteMixedNash τ ∧ profileDistanceSq (diagonalProfile p) τ = d}
      (bias (p 0) ^ 2 + bias (p 1) ^ 2) := by
  have h : minPairNormSq (diagonalProfile p) = bias (p 0) ^ 2 + bias (p 1) ^ 2 := by
    unfold minPairNormSq
    exact Finset.inf'_eq_of_forall _ _ fun j _ ↦ rfl
  rw [← h]
  exact isLeast_profileDistanceSq_nash (diagonalProfile p)

/-- The best expected payoff from either pure unilateral deviation, less the current payoff. -/
@[expose] public def unilateralGain (σ : Fin 3 × Fin 2 → FinDist (Fin 2))
    (i : Fin 3 × Fin 2) : ℝ :=
  max (game.finiteExpectedPayoff i (Function.update σ i (FinDist.pure 0)))
    (game.finiteExpectedPayoff i (Function.update σ i (FinDist.pure 1))) -
    game.finiteExpectedPayoff i σ

private def deviationCoefficient (σ : Player → FinDist (Fin 2)) (j : Fin 3) (r : Fin 2) : ℝ :=
  sign r * bias (σ (j, r + 1)) * stake (bias ∘ σ) j

private lemma expected_update (σ : Player → FinDist (Fin 2)) (j : Fin 3) (r : Fin 2)
    (p : FinDist (Fin 2)) :
    game.finiteExpectedPayoff (j, r) (Function.update σ (j, r) p) =
      bias p * deviationCoefficient σ j r := by
  fin_cases r <;> simp [expected, deviationCoefficient, sign, stake, Fin.reduceAdd] <;> ring

private lemma unilateralGain_eq (σ : Player → FinDist (Fin 2)) (j : Fin 3) (r : Fin 2) :
    unilateralGain σ (j, r) =
      |deviationCoefficient σ j r| - game.finiteExpectedPayoff (j, r) σ := by
  rw [unilateralGain, expected_update, expected_update]
  simp only [bias, FinDist.pure_apply, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true, zero_sub, sub_zero, neg_mul, one_mul]
  rw [max_comm, ← abs_eq_max_neg]

/-- The maximum over the two pure deviations bounds the gain from any mixed deviation. -/
public theorem mixedDeviationGain_le_unilateralGain (σ : Fin 3 × Fin 2 → FinDist (Fin 2))
    (i : Fin 3 × Fin 2) (p : FinDist (Fin 2)) :
    game.finiteExpectedPayoff i (Function.update σ i p) - game.finiteExpectedPayoff i σ ≤
      unilateralGain σ i := by
  obtain ⟨j, r⟩ := i
  rw [unilateralGain_eq, expected_update]
  apply sub_le_sub_right
  have hb : |bias p| ≤ 1 := by
    rw [abs_le, bias]
    constructor
    · simpa only [zero_sub, FinDist.pmf_eq_coe] using sub_le_sub (p.nonneg 1) (p.pmf_le_one 0)
    · simpa only [sub_zero, FinDist.pmf_eq_coe] using sub_le_sub (p.pmf_le_one 1) (p.nonneg 0)
  calc
    _ ≤ |bias p * deviationCoefficient σ j r| := le_abs_self _
    _ = |bias p| * |deviationCoefficient σ j r| := abs_mul _ _
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb
        (abs_nonneg (deviationCoefficient σ j r))

/-- Each player's best unilateral gain is attained by a pure action. -/
public theorem exists_pure_unilateralGain (σ : Fin 3 × Fin 2 → FinDist (Fin 2))
    (i : Fin 3 × Fin 2) :
    ∃ a : Fin 2, game.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a)) -
      game.finiteExpectedPayoff i σ = unilateralGain σ i := by
  unfold unilateralGain
  rcases max_choice (game.finiteExpectedPayoff i (Function.update σ i (FinDist.pure 0)))
      (game.finiteExpectedPayoff i (Function.update σ i (FinDist.pure 1))) with h | h
  · exact ⟨0, by rw [h]⟩
  · exact ⟨1, by rw [h]⟩

/-- The sum over players of their best unilateral gains. -/
@[expose] public def totalUnilateralGain (σ : Fin 3 × Fin 2 → FinDist (Fin 2)) : ℝ :=
  ∑ i, unilateralGain σ i

/-- At any profile, each pair contributes its absolute stake times the sum of the absolute
signed means of its two players to the total gain. -/
public theorem totalUnilateralGain_eq (σ : Fin 3 × Fin 2 → FinDist (Fin 2)) :
    totalUnilateralGain σ = ∑ j : Fin 3,
      |stake (bias ∘ σ) j| * (|bias (σ (j, 0))| + |bias (σ (j, 1))|) := by
  rw [totalUnilateralGain, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two, unilateralGain_eq, unilateralGain_eq, expected σ j 0, expected σ j 1]
  simp [deviationCoefficient, sign, Fin.reduceAdd, abs_mul]
  ring

/-- At a diagonal profile with signed means `(x, y)` in every pair, the total gain
is `3 (x² + y²) (|x| + |y|)`. -/
public theorem totalUnilateralGain_diagonal (p : Fin 2 → FinDist (Fin 2)) :
    totalUnilateralGain (diagonalProfile p) =
      3 * (bias (p 0) ^ 2 + bias (p 1) ^ 2) * (|bias (p 0)| + |bias (p 1)|) := by
  rw [totalUnilateralGain_eq]
  have h : |bias (p 0) * bias (p 0) + bias (p 1) * bias (p 1)| =
      bias (p 0) ^ 2 + bias (p 1) ^ 2 := by
    simpa only [pow_two] using abs_of_nonneg
      (add_nonneg (mul_self_nonneg (bias (p 0))) (mul_self_nonneg (bias (p 1))))
  simp [stake, diagonalProfile, h]
  ring

end MathEconLibExamples.GameTheory.HarmonicPairs

end
