/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equilibria of a harmonic game with five pairs

The ten players choose signs independently. Each pair plays matching pennies with a stake
equal to the product of two dot products of the other four pairs. In contrast to the
three-pair game in `HarmonicPairs`, even a profile of point masses can be Nash.

The product calculation adapts the sign-monomial argument from `HarmonicPairs` and
uses the product-expectation lemma of Bo Cowgill. The alternating mixed profile is
the test proposed by Cowgill in [#1862](https://github.com/matheconlib/matheconlib/issues/1862).

This is the static five-pair instance of the higher-order family in §5. We prove the
harmonic identity and characterize all independent mixed equilibria. We do not treat
the dynamics, convergence rates or higher numbers of pairs.

## References

* Yuanhongde Wang (2026), *Polynomial Last-Iterate Convergence in Harmonic Games*,
  [§5](https://doi.org/10.5281/zenodo.25277085).
-/

noncomputable section

open MathEconLib.GameTheory MathEconLib.Probability

namespace MathEconLibExamples.GameTheory.FivePairNash

private abbrev Player := Fin 5 × Fin 2

private def sign (a : Fin 2) : ℝ := if a = 0 then -1 else 1

private def bias (p : FinDist (Fin 2)) : ℝ := p 1 - p 0

private def edge (x : Player → ℝ) (j : Fin 5) : ℝ :=
  x (j, 0) * x (j + 1, 0) + x (j, 1) * x (j + 1, 1)

private def stake (x : Player → ℝ) (j : Fin 5) : ℝ :=
  edge x (j + 1) * edge x (j + 3)

/-- Each pair bets on agreement. The stake is the product of the two adjacent
dot products obtained by removing the focal pair and pairing the rest in order. -/
@[expose] public def game : StrategicGame (Fin 5 × Fin 2) (fun _ ↦ Fin 2) ℝ where
  payoff i s :=
    let j := i.1
    let x := fun k ↦ if s k = 0 then (-1 : ℝ) else 1
    let d := fun k : Fin 5 ↦ x (k, 0) * x (k + 1, 0) + x (k, 1) * x (k + 1, 1)
    (if i.2 = 0 then -1 else 1) * (x (j, 0) * x (j, 1)) * (d (j + 1) * d (j + 3))

private lemma other_pairs (j : Fin 5) :
    j + 1 + 1 ≠ j ∧ j + 3 ≠ j ∧ j + 3 + 1 ≠ j := by
  revert j
  decide

/-- Summed over all players and both replacement actions, the payoff losses cancel. -/
public theorem harmonic (s : Fin 5 × Fin 2 → Fin 2) :
    ∑ i, ∑ a, (game.payoff i s - game.payoff i (Function.update s i a)) = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨h₂, h₃, h₄⟩ := other_pairs j
  simp [Fin.sum_univ_two, game, Function.update_apply, -ite_mul, -mul_ite, h₂, h₃, h₄]

-- Expanding the two dot products gives four monomials. Each uses both players
-- of the focal pair and precisely one player of each of the other pairs.
private def term (j : Fin 5) (k l : Fin 2) (x : Player → ℝ) : ℝ :=
  x (j, 0) * x (j, 1) * ((x (j + 1, k) * x (j + 2, k)) *
    (x (j + 3, l) * x (j + 4, l)))

private def selected (j : Fin 5) (k l : Fin 2) (i : Player) : Bool :=
  decide (i.1 = j ∨ i.2 = if i.1 = j + 1 ∨ i.1 = j + 2 then k else l)

private lemma term_eq_prod (j : Fin 5) (k l : Fin 2) (x : Player → ℝ) :
    term j k l x = ∏ i : Player, if selected j k l i then x i else 1 := by
  rw [Fintype.prod_prod_type, ← Equiv.prod_comp (Equiv.addLeft j), Fin.prod_univ_five]
  fin_cases k <;> fin_cases l <;>
    norm_num [term, selected, Fin.prod_univ_two, mul_assoc]

private lemma mean_term (σ : Player → FinDist (Fin 2)) (j : Fin 5) (k l : Fin 2) :
    (∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j k l (sign ∘ s)) =
      term j k l (bias ∘ σ) := by
  let f (i : Player) (a : Fin 2) := if selected j k l i then sign a else 1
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
      by_cases h : selected j k l i
      · simp [f, h, FinDist.expect_eq_sum, Fin.sum_univ_two, sign, bias]
        ring
      · simp [f, h, FinDist.expect_const]

private lemma expected (σ : Player → FinDist (Fin 2)) (j : Fin 5) (r : Fin 2) :
    game.finiteExpectedPayoff (j, r) σ =
      sign r * (bias (σ (j, 0)) * bias (σ (j, 1))) * stake (bias ∘ σ) j := by
  rw [StrategicGame.finiteExpectedPayoff_eq_sum]
  calc
    _ = sign r * ((∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j 0 0 (sign ∘ s)) +
        (∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j 0 1 (sign ∘ s)) +
        (∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j 1 0 (sign ∘ s)) +
        ∑ s : Player → Fin 2, (∏ i, σ i (s i)) * term j 1 1 (sign ∘ s)) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [game, smul_eq_mul, term, Function.comp_apply, sign, add_assoc, Fin.reduceAdd]
      ring
    _ = _ := by
      rw [mean_term, mean_term, mean_term, mean_term]
      simp only [term, stake, edge, Function.comp_apply, add_assoc, Fin.reduceAdd]
      ring

-- If the stake is nonzero, the four pure deviations force both biases to vanish.
-- Conversely, zero biases or a zero stake make every mixed deviation unprofitable.
private lemma pair_incentives (a b d : ℝ) :
    ((∀ p, -(bias p * b) * d ≤ -(a * b) * d) ∧
      (∀ p, a * bias p * d ≤ a * b * d)) ↔ d = 0 ∨ (a = 0 ∧ b = 0) := by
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
    · exact Or.inl hd
    have ha : a * d = 0 := by linarith
    have hb : b * d = 0 := by linarith
    exact Or.inr ⟨(mul_eq_zero.mp ha).resolve_right hd, (mul_eq_zero.mp hb).resolve_right hd⟩
  · rintro (rfl | ⟨rfl, rfl⟩) <;> simp

private lemma nash_by_pairs (σ : Player → FinDist (Fin 2)) :
    game.IsFiniteMixedNash σ ↔ ∀ j : Fin 5,
      stake (bias ∘ σ) j = 0 ∨ (bias (σ (j, 0)) = 0 ∧ bias (σ (j, 1)) = 0) := by
  rw [StrategicGame.isFiniteMixedNash_iff, Prod.forall]
  apply forall_congr'
  intro j
  rw [Fin.forall_fin_two, ← pair_incentives]
  obtain ⟨h₂, h₃, h₄⟩ := other_pairs j
  simp [expected, sign, stake, edge, h₂, h₃, h₄]

private lemma bias_eq_zero (p : FinDist (Fin 2)) : bias p = 0 ↔ p = FinDist.uniform := by
  constructor
  · intro h
    unfold bias at h
    have hp : p 0 + p 1 = 1 := p.sum_pmf_two
    ext i
    fin_cases i <;> norm_num <;> linarith
  · rintro rfl
    simp [bias]

/-- If no vertex satisfies `z`, a nonzero edge forces both edges at cyclic distance two to vanish.
One of the remaining two edges then vanishes as well. -/
private theorem cyclic_criterion (e : Fin 5 → ℝ) (z : Fin 5 → Prop)
    (h : ∀ i, z i → e i = 0 ∧ e (i - 1) = 0) :
    (∀ i, e (i + 1) * e (i + 3) = 0 ∨ z i) ↔
      (∃ i, z i) ∨ ∃ i, e i = 0 ∧ e (i + 1) = 0 ∧ e (i + 2) = 0 := by
  constructor
  · intro hn
    by_cases hz : ∃ i, z i
    · exact Or.inl hz
    right
    have edge (i : Fin 5) : e i = 0 ∨ e (i + 2) = 0 := by
      have hi := mul_eq_zero.mp ((hn (i - 1)).resolve_right fun hi ↦ hz ⟨_, hi⟩)
      have shift : ∀ j : Fin 5, j - 1 + 3 = j + 2 := by decide
      rwa [sub_add_cancel, shift] at hi
    by_cases hall : ∀ i, e i = 0
    · exact ⟨0, hall _, hall _, hall _⟩
    obtain ⟨i, hi⟩ := not_forall.mp hall
    have h₂ := (edge i).resolve_left hi
    have h₃ := edge (i + 3)
    rw [add_assoc, show (3 : Fin 5) + 2 = 0 by decide, add_zero] at h₃
    have h₃ := h₃.resolve_right hi
    have h₄ := edge (i + 4)
    rw [add_assoc, show (4 : Fin 5) + 2 = 1 by decide] at h₄
    rcases h₄ with h₄ | h₁
    · refine ⟨i + 2, h₂, ?_, ?_⟩
      · rw [add_assoc]; exact h₃
      · rw [add_assoc]; exact h₄
    · refine ⟨i + 1, h₁, ?_, ?_⟩
      · rw [add_assoc]; exact h₂
      · rw [add_assoc]; exact h₃
  · rintro (⟨i, hi⟩ | ⟨i, h₀, h₁, h₂⟩) j
    · obtain ⟨h₀, h₄⟩ := h i hi
      have cover : ∀ i j : Fin 5, j = i ∨ j + 1 = i ∨ j + 1 = i - 1 ∨
          j + 3 = i ∨ j + 3 = i - 1 := by decide
      rcases cover i j with rfl | hj | hj | hj | hj
      · exact Or.inr hi
      all_goals simp [hj, h₀, h₄]
    · have cover : ∀ i j : Fin 5, j + 1 = i ∨ j + 1 = i + 1 ∨ j + 1 = i + 2 ∨
          j + 3 = i ∨ j + 3 = i + 1 ∨ j + 3 = i + 2 := by decide
      rcases cover i j with hj | hj | hj | hj | hj | hj <;> simp [hj, h₀, h₁, h₂]


/-- Dot product of the signed mean vectors of pair `j` and its cyclic successor. -/
@[expose] public def adjacentDot (σ : Fin 5 × Fin 2 → FinDist (Fin 2)) (j : Fin 5) : ℝ :=
  let x := fun k ↦ σ k 1 - σ k 0
  x (j, 0) * x (j + 1, 0) + x (j, 1) * x (j + 1, 1)

/-- Either one pair plays two fair coins, or three consecutive adjacent dot products
vanish. Both alternatives are sufficient, including at the boundary of the simplices. -/
public theorem isFiniteMixedNash_iff (σ : Fin 5 × Fin 2 → FinDist (Fin 2)) :
    game.IsFiniteMixedNash σ ↔ (∃ j : Fin 5, ∀ r : Fin 2, σ (j, r) = FinDist.uniform) ∨
      ∃ j : Fin 5, adjacentDot σ j = 0 ∧ adjacentDot σ (j + 1) = 0 ∧
        adjacentDot σ (j + 2) = 0 := by
  let x := bias ∘ σ
  let z := fun j : Fin 5 ↦ x (j, 0) = 0 ∧ x (j, 1) = 0
  have incident (j : Fin 5) (h : z j) : edge x j = 0 ∧ edge x (j - 1) = 0 := by
    simp [edge, h.1, h.2]
  rw [nash_by_pairs]
  refine (cyclic_criterion (edge x) z incident).trans ?_
  refine or_congr ?_ Iff.rfl
  simp only [z, x, Function.comp_apply, bias_eq_zero, Fin.forall_fin_two]

private lemma nash_of_three_edges (σ : Player → FinDist (Fin 2))
    (h : ∃ j : Fin 5, edge (bias ∘ σ) j = 0 ∧ edge (bias ∘ σ) (j + 1) = 0 ∧
      edge (bias ∘ σ) (j + 2) = 0) : game.IsFiniteMixedNash σ :=
  (isFiniteMixedNash_iff σ).2 (Or.inr h)

/-- The signed means alternate between `(1,0)` and `(0,1)`, starting and ending at `(1,0)`. -/
@[expose] public def alternating (i : Fin 5 × Fin 2) : FinDist (Fin 2) :=
  if i.1.val % 2 = i.2.val then FinDist.pure 1 else FinDist.uniform

private lemma alternating_bias (j : Fin 5) (r : Fin 2) :
    bias (alternating (j, r)) = if j.val % 2 = r.val then 1 else 0 := by
  by_cases h : j.val % 2 = r.val <;> simp [alternating, h, bias]

private lemma alternating_edges (j : Fin 5) :
    edge (bias ∘ alternating) j = if j = 4 then 1 else 0 := by
  fin_cases j <;> norm_num [edge, alternating_bias, Fin.reduceAdd]

/-- A mixed equilibrium with no pair playing uniformly: only the closing edge is nonzero. -/
public theorem alternating_nash :
    game.IsFiniteMixedNash alternating ∧
      ∀ j : Fin 5, ¬ ∀ r : Fin 2, alternating (j, r) = FinDist.uniform := by
  constructor
  · apply nash_of_three_edges
    exact ⟨0, by norm_num [alternating_edges, Fin.reduceAdd]⟩
  · intro j h
    have hc (r : Fin 2) : bias (alternating (j, r)) = 0 := by rw [h r]; simp [bias]
    have hn := hc ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    simp [alternating_bias] at hn

/-- An alternating pure profile with sign vectors `(1,1), (1,-1), (1,1), (1,-1), (1,1)`. -/
@[expose] public def pureCycle (i : Fin 5 × Fin 2) : Fin 2 :=
  if i.2 = 0 ∨ i.1.val % 2 = 0 then 1 else 0

/-- Even point masses suffice to rule out the necessity of a uniformly mixing pair. -/
public theorem pureCycle_nash :
    game.IsFiniteMixedNash (fun i ↦ FinDist.pure (pureCycle i)) ∧
      ∀ j : Fin 5, ¬ ∀ r : Fin 2, FinDist.pure (pureCycle (j, r)) = FinDist.uniform := by
  constructor
  · apply nash_of_three_edges
    refine ⟨0, ?_⟩
    norm_num [edge, bias, pureCycle, Fin.reduceAdd]
  · intro j h
    have hn : bias (FinDist.pure (pureCycle (j, 0))) = 0 := by rw [h 0]; simp [bias]
    simp [bias, pureCycle] at hn

end MathEconLibExamples.GameTheory.FivePairNash

end
