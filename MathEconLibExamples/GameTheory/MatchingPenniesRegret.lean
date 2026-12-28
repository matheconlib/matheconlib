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
minus the payoff from switching to `a`. Pair it with the difference between two vectors of
action weights: current play scaled by mass `m i` and a Nash comparator scaled by `r i`.
The Minty sign asks that the weighted sum of these pairings be nonnegative at every profile.

In matching pennies, the two blocks contribute opposite multiples of player 0's expected payoff.
The current masses disappear. Testing agreement and disagreement shows that weights `c` give the
Minty sign exactly when `c p0 * r p0 = c p1 * r p1`. In particular, reciprocal weights restore
the sign, whereas ordinary weights fail for unequal comparison scales.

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
  rw [matchingPennies_mixed_nash_unique τ hτ, Fin.sum_univ_two]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [dev_p0_payoff, dev_p0_payoff, expectedPayoff_p0_closed]
    norm_num [uniformProfile, uniformAction, headsBias, heads, tails, p0, p1]
    linear_combination m * (σ 0 0 - σ 0 1) * (σ 1 0 - σ 1 1) * (σ 0).sum_pmf_two
  · rw [dev_p1_payoff, dev_p1_payoff, expectedPayoff_p1_closed]
    norm_num [uniformProfile, uniformAction, headsBias, heads, tails, p0, p1]
    linear_combination -m * (σ 0 0 - σ 0 1) * (σ 1 0 - σ 1 1) * (σ 1).sum_pmf_two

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

/-- The Minty sign at all mixed profiles is equivalent to equal effective scales.
Agreement and disagreement witness the two necessary inequalities. -/
theorem regret_pairing_nonneg_iff (hτ : matchingPennies.IsFiniteMixedNash τ)
    (m r c : Fin 2 → ℝ) :
    (∀ σ : Fin 2 → FinDist (Fin 2),
      0 ≤ ∑ i, c i * ∑ a, (matchingPennies.finiteExpectedPayoff i σ -
          matchingPennies.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a))) *
        (m i * σ i a - r i * τ i a)) ↔ c p0 * r p0 = c p1 * r p1 := by
  simp only [regret_pairing_eq _ τ hτ m r c, expectedPayoff_p0_closed]
  constructor
  · intro h
    have agree := h (fun _ ↦ FinDist.pure heads)
    have disagree := h ![FinDist.pure heads, FinDist.pure tails]
    norm_num [headsBias, heads, tails, p0, p1] at agree disagree ⊢
    linarith
  · intro heq σ
    simp [heq]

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
