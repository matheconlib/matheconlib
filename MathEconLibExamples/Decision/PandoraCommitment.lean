/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Choice.Value
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cost of committing a Pandora box before observing a fallback

A risk-neutral searcher can keep two prizes. Two free boxes supply a sure unit and a fair
binary fallback `x`. The remaining independent box pays `1 / p` on a hit and zero otherwise.
Only this box can beat the unit, so we keep the unit and optimize the other slot. The searcher
can take the fallback, claim the box unopened at its mean, or pay half a unit to inspect it
and take the better of the prize and the fallback.

Commitment fixes whether the box may be claimed closed or inspected, **not** whether it must
be used. Plans specify actions at both fallback values. A lottery draws a plan before the
fallback is observed. Under commitment each supported plan must respect one designation,
but the designation itself may be randomized.

## Source and scope

Yuanhongde Wang (2026), *Unbounded Backup Identities and Logarithmic Inspection Menus in
Multi-Selection Pandora Search*, Proposition 5.3(2), `prop:upper`.
[Manuscript](https://doi.org/10.5281/zenodo.24963619) and
[original Lean proof](https://github.com/zianyan233/multi-selection-pandora-orders)
(`lean/EndToEnd.lean`, `MultiPandora.committing_upper_family`).

This example solves the reduced decision problem with both free boxes opened first and optimal
terminal selection built into the payoffs. The source also proves a reduction from arbitrary
inspection trees. We do not formalize that reduction, inspection orders or a limit theorem.
-/

namespace MathEconLibExamples.Decision.PandoraCommitment

open MathEconLib.Choice MathEconLib.Probability

/-- A plan lists the actions at zero and one, respectively. `none` takes the fallback,
`some false` claims closed, and `some true` inspects. The adaptive optimum claims closed at
zero and inspects at one. Always claiming closed is optimal under commitment. Even allowing
lotteries over committing plans, the minimum loss is `1 / 4 - p / 2 > 0`. -/
public theorem optimal_plans (p : ℝ) (hp : 0 < p) (hp' : p < 1 / 2) :
    let law := FinDist.mixture ⟨p, hp.le, by linarith⟩ (FinDist.pure true) (FinDist.pure false)
    let prize : Bool → ℝ := fun hit ↦ if hit then 1 / p else 0
    let payoff : ℝ → Option Bool → ℝ := fun x a ↦
      match a with
      | none => x
      | some false => law.expect prize
      | some true => law.expect (fun hit ↦ max x (prize hit)) - 1 / 2
    let net := fun π : Option Bool × Option Bool ↦ 1 + (payoff 0 π.1 + payoff 1 π.2) / 2
    let value := fun d : FinDist (Option Bool × Option Bool) ↦ d.expect net
    let committing := {d : FinDist (Option Bool × Option Bool) | ∀ π ∈ d.support,
      ∃ b, (π.1 = none ∨ π.1 = some b) ∧ (π.2 = none ∨ π.2 = some b)}
    let flexible := FinDist.pure (some false, some true)
    let closed := FinDist.pure (some false, some false)
    flexible ∈ ChoiceFunction.ofValue value Set.univ ∧
      closed ∈ ChoiceFunction.ofValue value committing ∧
      value flexible = 9 / 4 - p / 2 ∧ value closed = 2 ∧
      ∀ d ∈ committing, value d < value flexible := by
  intro law prize payoff net value committing flexible closed
  have hhit : 1 ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith)
  have hmean : law.expect prize = 1 := by
    simp only [law, FinDist.expect_mixture, FinDist.expect_pure, prize, ↓reduceIte,
      Bool.false_eq_true, smul_eq_mul, mul_zero, add_zero, one_div, mul_inv_cancel₀ hp.ne']
  have hlow : payoff 0 (some true) = 1 / 2 := by
    have hnonneg : ∀ hit, 0 ≤ prize hit := by
      intro hit
      cases hit <;> simp [prize, hp.le]
    change law.expect (fun hit ↦ max 0 (prize hit)) - 1 / 2 = _
    simp only [max_eq_right (hnonneg _), hmean]
    norm_num
  have hhigh : payoff 1 (some true) = 3 / 2 - p := by
    change law.expect (fun hit ↦ max 1 (prize hit)) - 1 / 2 = _
    simp only [law, FinDist.expect_mixture, FinDist.expect_pure, prize, ↓reduceIte,
      Bool.false_eq_true, max_eq_right hhit, max_eq_left zero_le_one, smul_eq_mul]
    rw [one_div, mul_inv_cancel₀ hp.ne']
    ring
  have hclosed (x : ℝ) : payoff x (some false) = 1 := hmean
  have hskip (x : ℝ) : payoff x none = x := rfl
  have hflex : value flexible = 9 / 4 - p / 2 := by
    simp only [value, flexible, FinDist.expect_pure, net, hclosed, hhigh]
    ring
  have hfixed : value closed = 2 := by
    simp only [value, closed, FinDist.expect_pure, net, hclosed]
    norm_num
  -- Without commitment each branch can attain its own maximum.
  have hzero (a : Option Bool) : payoff 0 a ≤ 1 := by
    rcases a with _ | (_ | _) <;> simp only [hskip, hclosed, hlow] <;> norm_num
  have hone (a : Option Bool) : payoff 1 a ≤ 3 / 2 - p := by
    rcases a with _ | (_ | _) <;> simp only [hskip, hclosed, hhigh] <;> linarith
  -- Inspect-only plans lose at zero even when they inspect. Closed-only plans cannot
  -- exploit the high fallback to insure against a miss.
  have hbound : ∀ d ∈ committing, value d ≤ 2 := by
    intro d hd
    refine (d.expect_mono_of_support net (fun _ ↦ (2 : ℝ)) ?_).trans_eq (d.expect_const _)
    intro π hπ
    obtain ⟨b, h₀, h₁⟩ := hd π hπ
    dsimp only [net]
    cases b
    · rcases h₁ with h | h <;> rw [h] <;> simp only [hskip, hclosed] <;> linarith [hzero π.1]
    · rcases h₀ with h | h <;> rw [h] <;> simp only [hskip, hlow] <;> linarith [hone π.2]
  refine ⟨(ChoiceFunction.mem_ofValue _).2 ⟨Set.mem_univ _, ?_⟩,
    (ChoiceFunction.mem_ofValue _).2 ⟨?_, ?_⟩, hflex, hfixed, ?_⟩
  · rw [isMaxOn_iff]
    intro d _
    rw [hflex]
    refine (d.expect_mono net (fun _ ↦ 9 / 4 - p / 2) ?_).trans_eq (d.expect_const _)
    intro π
    dsimp only [net]
    linarith [hzero π.1, hone π.2]
  · intro π hπ
    simp only [closed, FinDist.support_pure, Finset.mem_singleton] at hπ
    subst π
    exact ⟨false, Or.inr rfl, Or.inr rfl⟩
  · rw [isMaxOn_iff, hfixed]
    exact hbound
  · intro d hd
    linarith [hbound d hd]

end MathEconLibExamples.Decision.PandoraCommitment
