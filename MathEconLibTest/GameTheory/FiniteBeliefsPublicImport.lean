/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib

/-!
# Finite conditional beliefs through the public import

A regression check for `BayesianPrior.finDistBeliefs`, reached only through the public root
`MathEconLib`. Two bidders have binary types; agreeing profiles have mass one third and
disagreeing profiles one sixth. Each own type then has marginal one half, strictly between zero
and one, and the singleton formula `finDistBeliefs_opponents_apply_of_pos` gives the conditional
belief two thirds on a matching opponent. Under a point-mass prior, a type of zero marginal
probability gets the unconditional opponent law, which `condBelief` chooses at null types.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.GameTheory.BayesianPrior

namespace MathEconLibTest.GameTheory.FiniteBeliefsPublicImport

/-- Each bidder has a binary type. -/
abbrev Θ : Bool → Type := fun _ ↦ Bool

/-- Agreeing profiles have mass one third, disagreeing profiles one sixth. -/
def priorMass (θ : ∀ j, Θ j) : ℝ := if θ true = θ false then 1 / 3 else 1 / 6

/-- The correlated prior. -/
def prior : FinDist (∀ j, Θ j) :=
  ⟨priorMass, fun θ ↦ by unfold priorMass; split_ifs <;> norm_num, by
    rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [priorMass, Equiv.boolArrowEquivProd]
    norm_num⟩

lemma insert_const_apply (i s b j : Bool) :
    insert (Θ := Θ) i s (fun _ ↦ b) j = if j = i then s else b := by
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- The one opponent of bidder `i`. -/
def other (i : Bool) : {j : Bool // j ≠ i} := ⟨!i, by cases i <;> decide⟩

instance (i : Bool) : Unique {j : Bool // j ≠ i} where
  default := other i
  uniq j := Subtype.ext (by obtain ⟨j, hj⟩ := j; cases i <;> cases j <;> simp_all [other])

lemma sum_opponent {i : Bool} (g : OpponentProfile Θ i → ℝ) :
    ∑ θo, g θo = g (fun _ ↦ true) + g (fun _ ↦ false) := by
  refine (Fintype.sum_equiv (Equiv.funUnique {j : Bool // j ≠ i} Bool) g (fun b ↦ g (fun _ ↦ b))
    fun θo ↦ congrArg g ?_).trans (Fintype.sum_bool _)
  funext j
  rw [Subsingleton.elim j default]
  rfl

lemma prior_insert_const (i s b : Bool) :
    prior (insert i s (fun _ ↦ b)) = if s = b then 1 / 3 else 1 / 6 := by
  change priorMass _ = _
  simp only [priorMass, insert_const_apply]
  cases i <;> cases s <;> cases b <;> norm_num

lemma marginalD_prior (i s : Bool) : prior.marginalD i s = 1 / 2 := by
  rw [marginalD_eq_sum_insert, sum_opponent, prior_insert_const, prior_insert_const]
  cases s <;> norm_num

/-- The conditional belief is the prior conditioned on the own-type fiber, read on opponents. -/
example (i s : Bool) :
    condBelief prior i s = opponentLaw (prior.conditionalOnOrSelf {θ | θ i = s}) i := rfl

/-- The opponent law is the pushforward of the prior along `drop i`. -/
example (i : Bool) : opponentLaw prior i = prior.map (drop i) := rfl

/-- The fiber of each own type has mass strictly between zero and one. -/
example (i s : Bool) : 0 < prior.marginalD i s ∧ prior.marginalD i s < 1 := by
  rw [marginalD_prior]
  norm_num

/-- Under the point mass at both types high, a low type has zero marginal probability. -/
example (i : Bool) : (FinDist.pure (fun _ ↦ true : ∀ j, Θ j)).marginalD i false = 0 := by
  simp

/-- At that null type the conditional belief is the unconditional opponent law, which puts mass
one on the opponent being high. -/
example (i : Bool) :
    condBelief (FinDist.pure (fun _ ↦ true : ∀ j, Θ j)) i false =
        opponentLaw (FinDist.pure (fun _ ↦ true : ∀ j, Θ j)) i ∧
      opponentLaw (FinDist.pure (fun _ ↦ true : ∀ j, Θ j)) i (fun _ ↦ true) = 1 := by
  refine ⟨condBelief_of_not_pos (FinDist.pure (fun _ ↦ true : ∀ j, Θ j)) i false (by simp), ?_⟩
  rw [opponentLaw_apply, Fintype.sum_bool]
  have ht : insert (Θ := Θ) i true (fun _ ↦ true) = fun _ ↦ true := by
    funext j
    simp [insert_const_apply]
  have hf : (fun _ ↦ true) ≠ insert (Θ := Θ) i false (fun _ ↦ true) := fun h ↦ by
    simpa [insert_const_apply] using congrFun h i
  simp [ht, hf]

variable [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSingletonClass (Θ i)]

/-- On that fiber, the singleton formula gives belief two thirds on a matching opponent and one
third on the other type. -/
example (i s b : Bool) :
    (finDistBeliefs prior).opponents i s {fun _ ↦ b} =
      ENNReal.ofReal (if s = b then 2 / 3 else 1 / 3) := by
  have hpos : 0 < prior.marginalD i s := by rw [marginalD_prior]; norm_num
  rw [finDistBeliefs_opponents_apply_of_pos prior i s hpos,
    prior.condProbD_eq_of_pos i s (insert_self _ _ _) hpos, prior_insert_const, marginalD_prior]
  split_ifs <;> norm_num

end MathEconLibTest.GameTheory.FiniteBeliefsPublicImport

end
