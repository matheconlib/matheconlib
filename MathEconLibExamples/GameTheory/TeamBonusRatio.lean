/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A two-to-one bonus cap in a three-agent effort game

After observing their bonuses, an expert (agent 0) and two ordinary workers (agents 1 and 2)
simultaneously choose whether to work on a project.
The principal values success at one and pays every promised bonus on success, even to
an idle agent. Only agents who work count towards the bonus ratio. Indifferent agents
work: an idle agent must strictly prefer not to deviate. Ordinary Nash alone allows
additional outcomes at the threshold bonuses.

This is the additive construction in Wang (2026), §§2–3, at N = 2, β = 2, j = 0
(r = 4, x = 3/2, u = 1/4). The expert contributes 3/5 to success at cost 1/5;
each ordinary worker contributes 1/5 at cost ε/5. For 0 < ε ≤ 1/9 we compute
both attained optima. The source uses a feasible unrestricted offer and a fair
upper bound for a limiting argument. Here we prove optimality for this family
at positive costs, not the worst-case price or the large-population limit.

Why 1/9? With the expert already working, hiring both ordinary workers at their
thresholds yields 2/3 - 2ε, compared with (4/5)(2/3 - ε) for hiring just one.
Under the cap, each ordinary worker hired alongside the expert must instead receive
at least 1/6. Hiring the expert alone then does as well as hiring the best pair.

## References

* Yuanhongde Wang (2026), *The exact price of non-discrimination near a linear payment
  ratio*, preprint, [DOI](https://doi.org/10.5281/zenodo.25136820).
  [Lean source](https://github.com/zianyan233/linear-payment-ratio-contracts),
  revision 87cc56d7f576cdf4804ab0e814438dff8329f24b:
  DMarket, DStar and DOpt. We use strategic-game deviations rather than team inequalities.
* Ke Ding, Bo Li and Ankang Sun (2026), *Multi-Agent Non-Discriminatory Contracts*,
  [IJCAI article 376](https://doi.org/10.24963/ijcai.2026/376), §2 and Lemmas 7–8
  (the expert and ordinary workers construction). This example does not settle the
  near-population-size question in §6.
-/

noncomputable section

open MathEconLib.GameTheory Function

namespace MathEconLib.Examples.TeamBonusRatio

-- For a binary action, the tie rule strengthens only the idle agent's Nash inequality.
private theorem selected_iff (G : StrategicGame (Fin 3) (fun _ ↦ Bool) ℝ)
    (a : Fin 3 → Bool) :
    (G.IsNash a ∧ ∀ i, a i = false → G.payoff i (update a i true) < G.payoff i a) ↔
      ∀ i, a i = true ↔ G.payoff i (update a i false) ≤ G.payoff i (update a i true) := by
  rw [StrategicGame.isNash_iff]
  constructor
  · rintro ⟨hn, hi⟩ i
    cases h : a i with
    | false =>
      rw [update_eq_self_iff.mpr h.symm]
      exact iff_of_false (by decide) (hi i h).not_ge
    | true =>
      have hu : update a i true = a := update_eq_self_iff.mpr h.symm
      rw [hu]
      exact iff_of_true rfl (hn i false)
  · intro h
    have idle (i) (hi : a i = false) : G.payoff i (update a i true) < G.payoff i a := by
      have hl := (h i).not.mp (by simp [hi])
      rwa [update_eq_self_iff.mpr hi.symm, not_le] at hl
    refine ⟨?_, idle⟩
    intro i b
    by_cases hb : b = a i
    · rw [update_eq_self_iff.mpr hb]
    cases hi : a i <;> cases b <;> simp [hi] at hb
    · exact (idle i hi).le
    · have hu : update a i true = a := update_eq_self_iff.mpr hi.symm
      simpa only [hu] using (h i).mp hi

-- Keep all three bonuses in the objective, including any paid to idle agents.
private theorem profit_le {ε : ℝ} (hε : ε ≤ 1 / 9) (cap : Bool)
    (p : Fin 3 → ℝ) (a : Fin 3 → Bool) (hp : ∀ i, 0 ≤ p i)
    (work : ∀ i, a i = true → (if i = 0 then 1 / 3 else ε) ≤ p i)
    (fair : cap = true → ∀ i j, a i = true → a j = true → p i ≤ 2 * p j) :
    (1 - (p 0 + p 1 + p 2)) *
      ((if a 0 then 3 / 5 else 0) + (if a 1 then 1 / 5 else 0) +
        (if a 2 then 1 / 5 else 0)) ≤ if cap then 2 / 5 else 2 / 3 - 2 * ε := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  by_cases he : a 0 = true
  · have expert : 1 / 3 ≤ p 0 := by simpa using work 0 he
    -- With the expert, the cap raises each active ordinary worker's floor to 1/6.
    have floor (i : Fin 3) (hi : i ≠ 0) (ha : a i = true) :
        (if cap then 1 / 6 else ε) ≤ p i := by
      cases cap
      · simpa [hi] using work i ha
      · simp only [ite_true]
        linarith [fair rfl 0 i he ha]
    have f1 := floor 1 (by decide)
    have f2 := floor 2 (by decide)
    cases cap <;> cases ha : a 1 <;> cases hb : a 2 <;>
      norm_num [he, ha, hb] at f1 f2 ⊢ <;> linarith
  · -- Without the expert the success probability is at most 2/5.
    cases cap <;> cases ha : a 1 <;> cases hb : a 2 <;>
      norm_num [he] <;> linarith

/-- Full effort maximizes unrestricted profit. Under the cap the expert alone attains
the optimum. The unrestricted-to-capped profit ratio is exactly 5/3 - 5ε. -/
public theorem optimalProfits (ε : ℝ) (hpos : 0 < ε) (hε : ε ≤ 1 / 9) :
    let success (a : Fin 3 → Bool) : ℝ :=
      (if a 0 then 3 / 5 else 0) + (if a 1 then 1 / 5 else 0) + (if a 2 then 1 / 5 else 0)
    let game (p : Fin 3 → ℝ) : StrategicGame (Fin 3) (fun _ ↦ Bool) ℝ :=
      { payoff := fun i a ↦
          p i * success a - if a i then (if i = 0 then 1 / 5 else ε / 5) else 0 }
    let profits (cap : Bool) : Set ℝ :=
      {v | ∃ (p : Fin 3 → ℝ) (a : Fin 3 → Bool),
        (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) ∧
        ((game p).IsNash a ∧ ∀ i, a i = false →
          (game p).payoff i (update a i true) < (game p).payoff i a) ∧
        (cap = true → ∀ i j, a i = true → a j = true → p i ≤ 2 * p j) ∧
        (1 - (p 0 + p 1 + p 2)) * success a = v}
    IsGreatest (profits false) (2 / 3 - 2 * ε) ∧ IsGreatest (profits true) (2 / 5) ∧
      sSup (profits false) / sSup (profits true) = 5 / 3 - 5 * ε := by
  intro success game profits
  have response (p : Fin 3 → ℝ) (a : Fin 3 → Bool) (i : Fin 3) :
      (game p).payoff i (update a i false) ≤ (game p).payoff i (update a i true) ↔
        (if i = 0 then 1 / 3 else ε) ≤ p i := by
    fin_cases i <;> norm_num [game, success, update_apply] <;> constructor <;>
      intro h <;> linarith
  have bound (cap : Bool) :
      (if cap then 2 / 5 else 2 / 3 - 2 * ε) ∈ upperBounds (profits cap) := by
    rintro _ ⟨p, a, hp, hn, hf, rfl⟩
    rw [selected_iff] at hn
    exact profit_le hε cap p a (fun i ↦ (hp i).1)
      (fun i hi ↦ (response p a i).mp ((hn i).mp hi)) hf
  have free : IsGreatest (profits false) (2 / 3 - 2 * ε) := by
    refine ⟨⟨fun i ↦ if i = 0 then 1 / 3 else ε, fun _ ↦ true, ?_, ?_, ?_, ?_⟩, bound false⟩
    · intro i
      by_cases hi : i = 0 <;> norm_num [hi]
      exact ⟨hpos.le, by linarith⟩
    · rw [selected_iff]
      intro i
      rw [response]
      simp
    · simp
    · norm_num [success]
      ring
  have capped : IsGreatest (profits true) (2 / 5) := by
    refine ⟨⟨fun i ↦ if i = 0 then 1 / 3 else 0, fun i ↦ decide (i = 0),
      ?_, ?_, ?_, ?_⟩, bound true⟩
    · intro i
      by_cases hi : i = 0 <;> norm_num [hi]
    · rw [selected_iff]
      intro i
      rw [response]
      by_cases hi : i = 0 <;> simp [hi, hpos.not_ge]
    · simp
    · norm_num [success]
  refine ⟨free, capped, ?_⟩
  rw [free.csSup_eq, capped.csSup_eq]
  ring

end MathEconLib.Examples.TeamBonusRatio
