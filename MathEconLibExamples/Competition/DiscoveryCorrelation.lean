/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.FundingFrontier

/-!
# Correlation boundary and mutually exclusive discoveries

The two marginal probabilities are one half. Joint success and joint failure
both have probability q. At exactly zero, the treasury need never pay two
successful labs at once. The model uses a dummy outcome with no successes
in place of the impossible double payout.
-/

@[expose] public section

namespace MathEconLibExamples

open MathEconLibExamples SharedProcurement FieldPortfolio
open MathEconLib.Probability Lottery SharedCheck PriorityLottery Frontier

namespace Correlation

variable {B q : ℝ} {hb : 0 ≤ B}

noncomputable def jointLaw (q : ℝ) (l : 0 ≤ q) (u : q ≤ 1 / 2) : FinDist Pair :=
  ⟨fun w ↦ if w.1 = w.2 then q else 1 / 2 - q, by
    constructor
    · rintro ⟨a,b⟩
      cases a <;> cases b <;> norm_num <;> linarith
    · rw [states]; norm_num; ring⟩

theorem mass (l : 0 ≤ q) (u : q ≤ 1 / 2) (w : Pair) :
    (jointLaw q l u).pmf w = (if w.1 = w.2 then q else 1 / 2 - q) := rfl

def exclusive (w : Pair) (i : Bool) := bit w i && !(w.1 && w.2)

noncomputable def disjoint (B : ℝ) (hb : 0 ≤ B) : Model Pair Bool Pair :=
  { agency 6 B hb with win := exclusive }

noncomputable def instanceAt (q B : ℝ) (hb : 0 ≤ B) :=
  if q = 0 then disjoint B hb else agency (6 - 16*q) B hb

theorem marginal (l : 0 ≤ q) (u : q ≤ 1 / 2) (i : Bool) :
    ScientificDiversity.hit (jointLaw q l u) (fun w ↦ (instanceAt q B hb).win w i) =
      (instanceAt q B hb).p i := by
  by_cases h : q = 0 <;> cases i <;>
    simp only [ScientificDiversity.hit, FinDist.expect_eq_sum, states] <;>
    norm_num [instanceAt, h, disjoint, agency, market, m, exclusive, bit, mass,
      -FinDist.pmf_eq_coe]

set_option maxHeartbeats 2000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
theorem value (l : 0 ≤ q) (u : q ≤ 1 / 2) (s : Finset Bool) :
    (instanceAt q B hb).value s = 16 * ScientificDiversity.hit (jointLaw q l u)
      (fun w ↦ decide (0 < (s.filter fun i ↦ (instanceAt q B hb).win w i = true).card)) := by
  by_cases h : q = 0 <;> rcases subsets s with rfl | rfl | rfl | rfl <;>
    simp only [ScientificDiversity.hit, FinDist.expect_eq_sum, states] <;>
    norm_num [instanceAt, h, disjoint, agency, market, m, exclusive, bit, mass,
      -FinDist.pmf_eq_coe, Finset.filter_insert, Finset.filter_singleton, Finset.ext_iff];
    linarith

-- When successes are exclusive, each lab can be offered the entire cap.
private def low (x : Pair) := ({false,true} : Finset Bool).filter (fun i ↦ bit x i = false)
private def full (_ : Pair) := pair
private def nobody (_ : Pair) := (∅ : Finset Bool)
private noncomputable def flat (p : ℝ) (_ : Pair) (_ : Bool) := p

set_option maxHeartbeats 5000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem nobodyBest (hi : B < 2) : FirstBest (disjoint B hb) := by
  have ic : m.Honest nobody (flat 0) := by
    intro i ⟨a,b⟩
    constructor
    · cases i <;> cases a <;> cases b <;>
        norm_num [Model.utility, m, flat, nobody, pair, cost, bit, Finset.filter_insert,
          Finset.filter_singleton]
    · rintro ⟨c,e⟩ _
      cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
        norm_num [Model.utility, m, flat, nobody, pair, cost, bit, Finset.filter_insert,
          Finset.filter_singleton]
  have safe : (disjoint B hb).Solvent nobody (flat 0) := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, nobody, flat, pair, disjoint, exclusive, agency, market,
        m, bit, Finset.filter_insert, Finset.filter_singleton] <;> linarith
  refine ⟨⟨_, _, ic, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have t := hs hl
  have z := hs lh
  change (disjoint B hb).welfare _ s - (disjoint B hb).welfare (a,b) (nobody (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, disjoint, exclusive, agency, market, m, bit, cost, hl] at t <;>
    norm_num [Market.payout, disjoint, exclusive, agency, market, m, bit, cost, lh] at z <;>
    norm_num [Model.welfare, disjoint, agency, market, m, bit, cost, nobody, pair,
      Finset.filter_insert, Finset.filter_singleton, Finset.ext_iff] <;> linarith

set_option maxHeartbeats 5000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem lowBest (lo : 2 ≤ B) (hi : B < 4) : FirstBest (disjoint B hb) := by
  have ic : m.Honest low (flat 2) := by
    intro i ⟨a,b⟩
    constructor
    · cases i <;> cases a <;> cases b <;>
        norm_num [Model.utility, m, flat, low, pair, cost, bit, Finset.filter_insert,
          Finset.filter_singleton]
    · rintro ⟨c,e⟩ _
      cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
        norm_num [Model.utility, m, flat, low, pair, cost, bit, Finset.filter_insert,
          Finset.filter_singleton]
  have safe : (disjoint B hb).Solvent low (flat 2) := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, low, flat, pair, disjoint, exclusive, agency, market,
        m, bit, Finset.filter_insert, Finset.filter_singleton] <;> linarith
  refine ⟨⟨_, _, ic, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have t := hs hl
  have z := hs lh
  change (disjoint B hb).welfare _ s - (disjoint B hb).welfare (a,b) (low (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, disjoint, exclusive, agency, market, m, bit, cost, hl] at t <;>
    norm_num [Market.payout, disjoint, exclusive, agency, market, m, bit, cost, lh] at z <;>
    norm_num [Model.welfare, disjoint, agency, market, m, bit, cost, low, pair,
      Finset.filter_insert, Finset.filter_singleton, Finset.ext_iff] <;> linarith

set_option maxHeartbeats 5000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem fullBest (lo : 4 ≤ B) : FirstBest (disjoint B hb) := by
  have ic : m.Honest full (flat 4) := by
    intro i ⟨a,b⟩
    constructor
    · cases i <;> cases a <;> cases b <;>
        norm_num [Model.utility, m, flat, full, pair, cost, bit, Finset.filter_insert,
          Finset.filter_singleton]
    · rintro ⟨c,e⟩ _
      cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
        norm_num [Model.utility, m, flat, full, pair, cost, bit, Finset.filter_insert,
          Finset.filter_singleton]
  have safe : (disjoint B hb).Solvent full (flat 4) := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, full, flat, pair, disjoint, exclusive, agency, market,
        m, bit, Finset.filter_insert, Finset.filter_singleton] <;> linarith
  refine ⟨⟨_, _, ic, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have t := hs hl
  have z := hs lh
  change (disjoint B hb).welfare _ s - (disjoint B hb).welfare (a,b) (full (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, disjoint, exclusive, agency, market, m, bit, cost, hl] at t <;>
    norm_num [Market.payout, disjoint, exclusive, agency, market, m, bit, cost, lh] at z <;>
    norm_num [Model.welfare, disjoint, agency, market, m, bit, cost, full, pair,
      Finset.filter_insert, Finset.filter_singleton, Finset.ext_iff]

theorem disjoint_best : FirstBest (disjoint B hb) := by
  by_cases small : B < 2
  · exact nobodyBest small
  by_cases medium : B < 4
  · exact lowBest (le_of_not_gt small) medium
  exact fullBest (le_of_not_gt medium)

/-- Full strict improvement criterion including the support discontinuity at zero. -/
theorem helps (hq : 0 ≤ q) (B : ℝ) (hb : 0 ≤ B) :
    (∃ D, Possible (instanceAt q B hb) D ∧ ¬ Fixed (instanceAt q B hb) D) ↔
      6 ≤ B ∧ B < 8 ∧ 0 < q ∧ q < 3/8 := by
  by_cases z : q = 0
  · rw [instanceAt, ite_eq_left z]
    constructor
    · rintro ⟨D, p, no⟩
      have best : FirstBest (disjoint B hb) := disjoint_best
      have bound := Frontier.nonnegative best p
      obtain ⟨t, ht⟩ := best
      exact (no ⟨t, fun x s hs ↦ (ht x s hs).trans bound⟩).elim
    · rintro ⟨_, _, pos, _⟩
      linarith
  · rw [instanceAt, ite_eq_right z, helps_iff]
    have pos := lt_of_le_of_ne hq (Ne.symm z)
    simp only [pos, true_and]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- The complete loss formula, including mutually exclusive successes. -/
noncomputable def gap (q B : ℝ) : ℝ :=
  if 6 ≤ B ∧ B < 8 ∧ 0 < q ∧ q < 3/8 then 6 - 16*q else 0

theorem sharp_bounds (l : 0 ≤ q) (B D : ℝ) (hb : 0 ≤ B) :
    (Fixed (instanceAt q B hb) D ↔ gap q B ≤ D) ∧
    (Possible (instanceAt q B hb) D ↔ gap q B / 2 ≤ D) := by
  by_cases z : q = 0
  · have a : FirstBest (disjoint B hb) := disjoint_best
    have up (hD : 0 ≤ D) : Fixed (disjoint B hb) D := by
      obtain ⟨t, ht⟩ := a
      exact ⟨t, fun x s hs ↦ (ht x s hs).trans hD⟩
    have out : ¬ (6 ≤ B ∧ B < 8 ∧ 0 < q ∧ q < 3/8) := fun e ↦ e.2.2.1.ne z.symm
    rw [instanceAt, ite_eq_left z, gap, ite_eq_right out, zero_div]
    exact ⟨⟨fun f ↦ Frontier.nonnegative a (Frontier.constant f), up⟩,
      ⟨Frontier.nonnegative a, fun hD ↦ Frontier.constant (up hD)⟩⟩
  · have pos := lt_of_le_of_ne l (Ne.symm z)
    have eq : gap q B = price (6 - 16*q) B := by
      have e : q < 3/8 ↔ 0 < 6 - 16*q := by constructor <;> intro hh' <;> linarith
      simp only [gap, price, pos, true_and, e]
    rw [instanceAt, ite_eq_right z, eq]
    exact frontier _ _ _ _

end Correlation

end MathEconLibExamples
