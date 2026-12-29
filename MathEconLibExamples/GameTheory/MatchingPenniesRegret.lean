/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLibExamples.GameTheory.MatchingPennies

/-!
# When does the regret pairing have the Minty sign in matching pennies?

At a current mixed profile `σ`, the regret field for action `a` is the player's current payoff
minus the payoff from switching to `a`. This is the negative of the signed deviation gain used
in ordinary regret matching. Pair it with the difference between two vectors of action weights:
current play scaled by mass `m i` and a Nash comparator scaled by `r i`.
The Minty sign asks that the weighted sum of these pairings be nonnegative at every profile.

In matching pennies, the two blocks contribute opposite multiples of player 0's expected payoff.
The current masses disappear. The minimum pairing is the negative absolute difference of the
effective scales `c p0 * r p0` and `c p1 * r p1`. Agreement or disagreement attains it.
Thus the Minty sign holds exactly when the effective scales agree. For positive comparison scales,
reciprocal weights make the pairing zero at every current profile. With unit weights and unequal
scales, some pure profile has a negative pairing.

## Scope and sources

Yuanhongde Wang (2026), *Linear last-iterate convergence without restarts for two
regret-matching algorithms*, independent preprint, version 1.0.0, §2, equation (2)
and the preceding counterexample. [DOI](https://doi.org/10.5281/zenodo.25707040) ·
[Source](https://github.com/zianyan233/regret-matching-linear-last-iterate).
The source Lean lemma `Perspective.cancellation` assumes scalar payoff comparisons.
Here the deviation payoffs and cancellation are derived from the existing game. Player 1
minimizes player 0's payoff and player 0 maximizes it, so the paper's row is player 1.
The sign test specializes to this game and varies both weights. Its algebra needs no bounds
on the masses or scales; the paper uses masses and scales at least one and positive weights.

The motivating question is Cai et al. (2025), *Last-Iterate Convergence Properties of
Regret-Matching Algorithms in Games*, ICLR, §7, p. 10, on Algorithms 3 and 4
([paper](https://arxiv.org/abs/2311.00676v2)). This example concerns a single profile,
not the projected updates, Wang's Theorem 1 on rates or the lower bound in Proposition 4.
-/

@[expose] public noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.MatchingPennies

variable (σ τ : Fin 2 → FinDist (Fin 2))

/-- The incumbent mixture averages the pure deviation payoffs back to the current payoff.
The equilibrium mixture instead earns zero against either current opponent. -/
private lemma regret_block_eq (hτ : matchingPennies.IsFiniteMixedNash τ)
    (i : Fin 2) (m r : ℝ) :
    (∑ a, (matchingPennies.finiteExpectedPayoff i σ -
        matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))) *
      (m * σ i a - r * τ i a)) = -r * matchingPennies.finiteExpectedPayoff i σ := by
  have hτpayoff : matchingPennies.finiteExpectedPayoff i (Function.update σ i (τ i)) = 0 := by
    rw [matchingPennies_mixed_nash_unique τ hτ]
    fin_cases i <;>
      simp [expectedPayoff_p0_closed, expectedPayoff_p1_closed, headsBias, uniformProfile, p0, p1]
  let field (a : Fin 2) : ℝ :=
    matchingPennies.finiteExpectedPayoff i σ -
      matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))
  have expect_field (d : FinDist (Fin 2)) :
      d.expect field = matchingPennies.finiteExpectedPayoff i σ -
        matchingPennies.finiteExpectedPayoff i (Function.update σ i d) := by
    dsimp only [field]
    rw [FinDist.expect_sub, FinDist.expect_const,
      matchingPennies.finiteExpectedPayoff_update_eq_expect i σ i d]
  change (∑ a, field a * (m * σ i a - r * τ i a)) = _
  calc
    _ = m * (σ i).expect field - r * (τ i).expect field := by
      simp only [FinDist.expect_eq_sum, smul_eq_mul, FinDist.pmf_eq_coe, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun a _ ↦ by ring)
    _ = _ := by
      simp only [expect_field, Function.update_eq_self, hτpayoff]
      ring

/-- The weighted pairing with a lifted Nash equilibrium factors through player 0's payoff.
In particular, with unit weights and two heads, it is player 1's scale minus player 0's. -/
theorem regret_pairing_eq (hτ : matchingPennies.IsFiniteMixedNash τ) (m r c : Fin 2 → ℝ) :
    (∑ i, c i * ∑ a, (matchingPennies.finiteExpectedPayoff i σ -
        matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))) *
      (m i * σ i a - r i * τ i a)) =
      (c p1 * r p1 - c p0 * r p0) * matchingPennies.finiteExpectedPayoff p0 σ := by
  simp only [regret_block_eq σ τ hτ, Fin.sum_univ_two, expectedPayoff_p0_closed,
    expectedPayoff_p1_closed, p0, p1]
  ring

/-- The worst pairing over all independent mixed profiles is attained by a pure profile.
Its shortfall below zero is exactly the mismatch between the two effective scales. -/
theorem regret_pairing_minimum (hτ : matchingPennies.IsFiniteMixedNash τ)
    (m r c : Fin 2 → ℝ) :
    IsLeast (Set.range fun σ : Fin 2 → FinDist (Fin 2) ↦
      ∑ i, c i * ∑ a, (matchingPennies.finiteExpectedPayoff i σ -
          matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))) *
        (m i * σ i a - r i * τ i a)) (-|c p1 * r p1 - c p0 * r p0|) := by
  simp only [regret_pairing_eq _ τ hτ m r c, expectedPayoff_p0_closed]
  constructor
  · rcases le_total (c p0 * r p0) (c p1 * r p1) with h | h
    · refine ⟨![FinDist.pure heads, FinDist.pure tails], ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      norm_num [headsBias, heads, tails, p0, p1]
    · refine ⟨fun _ ↦ FinDist.pure heads, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      norm_num [headsBias, heads, tails, p0, p1]
  · rintro _ ⟨ρ, rfl⟩
    have bias (i : Fin 2) : |headsBias ρ i| ≤ 1 := by
      change |(ρ i).pmf 0 - (ρ i).pmf 1| ≤ 1
      rw [abs_le]
      constructor <;> linarith only [(ρ i).nonneg 0, (ρ i).nonneg 1, (ρ i).sum_pmf_two]
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul, abs_mul]
    exact neg_le_neg (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (bias p0)).trans (bias p1)))

/-- The Minty sign at all mixed profiles is equivalent to equal effective scales.
Agreement and disagreement witness the two necessary inequalities. -/
theorem regret_pairing_nonneg_iff (hτ : matchingPennies.IsFiniteMixedNash τ)
    (m r c : Fin 2 → ℝ) :
    (∀ σ : Fin 2 → FinDist (Fin 2),
      0 ≤ ∑ i, c i * ∑ a, (matchingPennies.finiteExpectedPayoff i σ -
          matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))) *
        (m i * σ i a - r i * τ i a)) ↔ c p0 * r p0 = c p1 * r p1 := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := (regret_pairing_minimum τ hτ m r c).1
    have hz := (h ρ).trans_eq hρ
    rw [neg_nonneg, abs_nonpos_iff, sub_eq_zero] at hz
    exact hz.symm
  · intro heq σ
    rw [regret_pairing_eq σ τ hτ m r c, heq, sub_self, zero_mul]

/-- Reciprocal comparison scales make the pairing vanish even away from equilibrium. -/
theorem regret_pairing_reciprocal (m r : Fin 2 → ℝ) (hr : ∀ i, 0 < r i) :
    (∑ i, (r i)⁻¹ * ∑ a, (matchingPennies.finiteExpectedPayoff i σ -
        matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))) *
      (m i * σ i a - r i * uniformProfile i a)) = 0 := by
  rw [regret_pairing_eq σ uniformProfile matchingPennies_uniform_is_mixed_nash m r
    (fun i ↦ (r i)⁻¹)]
  simp [inv_mul_cancel₀ (hr p0).ne', inv_mul_cancel₀ (hr p1).ne']

/-- With both coins heads and comparison scales two and one, the unweighted pairing
is strictly negative despite the comparator being the uniform Nash equilibrium. -/
example :
    let σ : Fin 2 → FinDist (Fin 2) := fun _ ↦ FinDist.pure heads
    let r : Fin 2 → ℝ := ![2, 1]
    (∑ i, ∑ a, (matchingPennies.finiteExpectedPayoff i σ -
        matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))) *
      (σ i a - r i * uniformProfile i a)) = -1 := by
  intro σ r
  have h := regret_pairing_eq σ uniformProfile matchingPennies_uniform_is_mixed_nash
    (fun _ ↦ 1) r (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h]
  norm_num [expectedPayoff_p0_closed, headsBias, σ, r, p0, p1, heads, tails]

end MathEconLibExamples.GameTheory.MatchingPennies
