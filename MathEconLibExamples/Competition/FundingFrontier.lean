/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.PriorityLottery

/-!
# Exact budget regimes for two labs with simultaneous success possible

Here B is the actual, nonnegative appropriation. For an expected joint
discovery value 10+d, randomization helps precisely for 6 ≤ B < 8 and 0 < d.
The two labs each succeed with probability one half.
-/

@[expose] public section

namespace MathEconLibExamples

open MathEconLibExamples SharedProcurement FieldPortfolio
open MathEconLib.Probability Lottery SharedCheck PriorityLottery

namespace Frontier

noncomputable def agency (d B : ℝ) (h : 0 ≤ B) : Model Pair Bool Pair :=
  { market d B with budget := B, cash := h }

variable {d B : ℝ} {h : 0 ≤ B}

/-- Tight public-cost comparison for a deterministic rule. -/
def FirstBest (M : Model Pair Bool Pair) := ∃ a : Ticket M, M.Within a.fund 0

private def noneFund (_ : Pair) : Finset Bool := ∅
private noncomputable def nonePay (_ : Pair) (_ : Bool) : ℝ := 0

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem noneHonest : m.Honest noneFund nonePay := by
  intro i ⟨a,b⟩
  constructor
  · cases i <;> cases a <;> cases b <;>
      norm_num [Model.utility, m, nonePay, noneFund, pair, cost, bit]
  · rintro ⟨c,e⟩ same
    have hf := same false
    have ht := same true
    cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [m, cost, bit] at hf <;> norm_num [m, cost, bit] at ht <;>
      norm_num [Model.utility, m, nonePay, noneFund, pair, cost, bit]

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem noneBest (small : B < 2) :
    FirstBest (agency d B h) := by
  have safe : (agency d B h).Solvent noneFund nonePay := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, noneFund, nonePay, pair, agency, market, m, bit] <;> linarith
  refine ⟨⟨_, _, noneHonest, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have test := hs hh
  change (agency d B h).welfare _ s - (agency d B h).welfare (a,b) (noneFund (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, agency, market, m, bit, cost, hh] at test <;>
    norm_num [Model.welfare, agency, market, m, bit, cost, noneFund, pair, Finset.ext_iff] <;>
    linarith

private def cheapFund (x : Pair) : Finset Bool :=
  if !x.1 then {false} else if !x.2 then {true} else ∅
private noncomputable def cheapPay (_ : Pair) (_ : Bool) : ℝ := 2

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem cheapHonest : m.Honest cheapFund cheapPay := by
  intro i ⟨a,b⟩
  constructor
  · cases i <;> cases a <;> cases b <;>
      norm_num [Model.utility, m, cheapPay, cheapFund, pair, cost, bit]
  · rintro ⟨c,e⟩ same
    have hf := same false
    have ht := same true
    cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [m, cost, bit] at hf <;> norm_num [m, cost, bit] at ht <;>
      norm_num [Model.utility, m, cheapPay, cheapFund, pair, cost, bit]

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem cheapBest (lo : 2 ≤ B) (hi : B < 4) :
    FirstBest (agency d B h) := by
  have safe : (agency d B h).Solvent cheapFund cheapPay := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, cheapFund, cheapPay, pair, agency, market, m, bit] <;> linarith
  refine ⟨⟨_, _, cheapHonest, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have test := hs hh
  change (agency d B h).welfare _ s - (agency d B h).welfare (a,b) (cheapFund (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, agency, market, m, bit, cost, hh] at test <;>
    norm_num [Model.welfare, agency, market, m, bit, cost, cheapFund, pair, Finset.ext_iff] <;>
    linarith

private def oneFund (x : Pair) : Finset Bool :=
  if x.1 && !x.2 then {true} else {false}
private noncomputable def onePay (x : Pair) (i : Bool) : ℝ := if !i && x.2 then 4 else 2

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem oneHonest : m.Honest oneFund onePay := by
  intro i ⟨a,b⟩
  constructor
  · cases i <;> cases a <;> cases b <;>
      norm_num [Model.utility, m, onePay, oneFund, pair, cost, bit]
  · rintro ⟨c,e⟩ same
    have hf := same false
    have ht := same true
    cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [m, cost, bit] at hf <;> norm_num [m, cost, bit] at ht <;>
      norm_num [Model.utility, m, onePay, oneFund, pair, cost, bit]

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem oneBest (lo : 4 ≤ B) (low : d ≤ -1) :
    FirstBest (agency d B h) := by
  have safe : (agency d B h).Solvent oneFund onePay := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, oneFund, onePay, pair, agency, market, m, bit] <;> linarith
  refine ⟨⟨_, _, oneHonest, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have test := hs hh
  change (agency d B h).welfare _ s - (agency d B h).welfare (a,b) (oneFund (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, agency, market, m, bit, cost, hh] at test <;>
    norm_num [Model.welfare, agency, market, m, bit, cost, oneFund, pair, Finset.ext_iff] <;>
    linarith

private def splitFund (x : Pair) : Finset Bool :=
  if x.2 then {false} else if x.1 then {true} else pair
private noncomputable def splitPay (x : Pair) (i : Bool) : ℝ := if !i && x.2 then 4 else 2

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem splitHonest : m.Honest splitFund splitPay := by
  intro i ⟨a,b⟩
  constructor
  · cases i <;> cases a <;> cases b <;>
      norm_num [Model.utility, m, splitPay, splitFund, pair, cost, bit]
  · rintro ⟨c,e⟩ same
    have hf := same false
    have ht := same true
    cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [m, cost, bit] at hf <;> norm_num [m, cost, bit] at ht <;>
      norm_num [Model.utility, m, splitPay, splitFund, pair, cost, bit]

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem splitBest (lo : 4 ≤ B) (high : -1 ≤ d) (rest : B < 6 ∨ d ≤ 0) :
    FirstBest (agency d B h) := by
  have safe : (agency d B h).Solvent splitFund splitPay := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, splitFund, splitPay, pair, agency, market, m, bit] <;> linarith
  refine ⟨⟨_, _, splitHonest, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have test := hs hh
  change (agency d B h).welfare _ s - (agency d B h).welfare (a,b) (splitFund (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, agency, market, m, bit, cost, hh] at test <;>
    norm_num [Model.welfare, agency, market, m, bit, cost, splitFund, pair, Finset.ext_iff] <;>
    rcases rest with e | e <;> linarith

private def allFund (_ : Pair) : Finset Bool := pair
private noncomputable def allPay (_ : Pair) (_ : Bool) : ℝ := 4

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem allHonest : m.Honest allFund allPay := by
  intro i ⟨a,b⟩
  constructor
  · cases i <;> cases a <;> cases b <;>
      norm_num [Model.utility, m, allPay, allFund, pair, cost, bit]
  · rintro ⟨c,e⟩ same
    have hf := same false
    have ht := same true
    cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [m, cost, bit] at hf <;> norm_num [m, cost, bit] at ht <;>
      norm_num [Model.utility, m, allPay, allFund, pair, cost, bit]

set_option maxHeartbeats 4000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
private theorem allBest (lo : 8 ≤ B) (high : 0 ≤ d) :
    FirstBest (agency d B h) := by
  have safe : (agency d B h).Solvent allFund allPay := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [Market.payout, allFund, allPay, pair, agency, market, m, bit] <;> linarith
  refine ⟨⟨_, _, allHonest, safe⟩, ?_⟩
  rintro ⟨a,b⟩ s hs
  have test := hs hh
  change (agency d B h).welfare _ s - (agency d B h).welfare (a,b) (allFund (a,b)) ≤ 0
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [Market.payout, agency, market, m, bit, cost, hh] at test <;>
    norm_num [Model.welfare, agency, market, m, bit, cost, allFund, pair, Finset.ext_iff] <;>
    linarith


/-- Outside the strict-gain region, a deterministic contract is efficient. -/
theorem outside (out : ¬ (6 ≤ B ∧ B < 8 ∧ 0 < d)) :
    FirstBest (agency d B h) := by
  by_cases small : B < 2
  · exact noneBest small
  by_cases medium : B < 4
  · exact cheapBest (by linarith) medium
  by_cases low : d ≤ -1
  · exact oneBest (by linarith) low
  by_cases high : 0 < d
  · by_cases big : 8 ≤ B
    · exact allBest big high.le
    exact splitBest (by linarith) (by linarith)
      (.inl (lt_of_not_ge fun e ↦ out ⟨e, lt_of_not_ge big, high⟩))
  exact splitBest (by linarith) (by linarith) (.inr (le_of_not_gt high))

/-- A finite draw of complete mechanisms independent of reports. -/
def Possible (M : Model Pair Bool Pair) (D : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (μ : FinDist I) (draw : I → Ticket M), Guarantee μ draw D

def Fixed (M : Model Pair Bool Pair) (D : ℝ) :=
  ∃ a : Ticket M, M.Within a.fund D

theorem constant {M : Model Pair Bool Pair} {D : ℝ} (a : Fixed M D) :
    Possible M D := by
  obtain ⟨t, ht⟩ := a
  refine ⟨Bool, inferInstance, FinDist.pure true, fun _ ↦ t, ?_⟩
  intro x s hx
  rw [FinDist.expect_const]
  exact ht x s hx

theorem nonnegative {M : Model Pair Bool Pair} {D : ℝ} (a : FirstBest M)
    (p : Possible M D) : 0 ≤ D := by
  obtain ⟨t, ht⟩ := a
  obtain ⟨I, inst, μ, draw, g⟩ := p
  have aff (u : Ticket M) := M.affordable _ _ u.honest u.safe ll
  have bound := g ll _ (aff t)
  refine le_trans (μ.expect_nonneg _ ?_) bound
  intro i
  have w := ht ll _ (aff (draw i))
  unfold loss
  linarith

/-- Exact loss under deterministic procurement. -/
noncomputable def price (d B : ℝ) := if 6 ≤ B ∧ B < 8 ∧ 0 < d then d else 0

/-- A pair of sharp feasibility tests for all nonnegative budgets. -/
theorem frontier (d B D : ℝ) (hb : 0 ≤ B) :
    (Fixed (agency d B hb) D ↔ price d B ≤ D) ∧
    (Possible (agency d B hb) D ↔ price d B / 2 ≤ D) := by
  by_cases region : 6 ≤ B ∧ B < 8 ∧ 0 < d
  · have e : agency d B hb = market d B := by
      unfold agency market
      simp only [max_eq_right region.1]
    rw [e, price, ite_eq_left region]
    exact ⟨deterministic region.2.2.le region.2.1 D,
      PriorityLottery.sharp region.2.2.le region.2.1 D⟩
  · rw [price, ite_eq_right region, zero_div]
    have a : FirstBest (agency d B hb) := outside region
    have up (hD : 0 ≤ D) : Fixed (agency d B hb) D := by
      obtain ⟨t, ht⟩ := a
      exact ⟨t, fun x s hs ↦ (ht x s hs).trans hD⟩
    exact ⟨⟨fun f ↦ nonnegative a (constant f), up⟩,
      ⟨nonnegative a, fun hD ↦ constant (up hD)⟩⟩

/-- Strict improvement happens exactly in the intermediate budget interval
and only when the incremental gross benefit exceeds the high cost. -/
theorem helps_iff (d B : ℝ) (hb : 0 ≤ B) :
    (∃ D, Possible (agency d B hb) D ∧ ¬ Fixed (agency d B hb) D) ↔
      6 ≤ B ∧ B < 8 ∧ 0 < d := by
  constructor
  · rintro ⟨D, p, no⟩
    have l := (frontier d B D hb).2.mp p
    have u := mt (frontier d B D hb).1.mpr no
    by_contra miss
    rw [price, ite_eq_right miss] at l u
    linarith
  · intro good
    refine ⟨d / 2, (frontier d B _ hb).2.mpr ?_, mt (frontier d B _ hb).1.mp ?_⟩
    · rw [price, ite_eq_left good]
    · rw [price, ite_eq_left good]
      linarith [good.2.2]

end Frontier

end MathEconLibExamples
