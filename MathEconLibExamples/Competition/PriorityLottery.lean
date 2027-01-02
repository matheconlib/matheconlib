/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.FundingLottery
public import MathEconLibExamples.Competition.TwoLabProcurement

/-!
# A sharp randomization gain for two laboratories

The single-lab value is 8, the joint value is 10+d, and each lab has success
probability 1/2. With discovery worth 16, joint success has probability
(6-d)/16. Both can succeed in a covered state. Each cost is 1 or 2.
-/

@[expose] public section

namespace MathEconLibExamples

open MathEconLibExamples SharedProcurement Model FieldPortfolio
open MathEconLib.Probability Lottery SharedCheck

namespace PriorityLottery

noncomputable def market (d B : ℝ) : Model Pair Bool Pair :=
  { m with
    value := fun s ↦ if s = ∅ then 0 else if s = {false,true} then 10 + d else 8
    budget := max 6 B
    cash := le_trans (by norm_num : (0 : ℝ) ≤ 6) (le_max_left _ _) }

theorem original : market 1 6 = m := by
  norm_num [market, m]

abbrev hl : Pair := (true,false)
abbrev lh : Pair := (false,true)
abbrev ll : Pair := (false,false)
abbrev hh : Pair := (true,true)
abbrev pair : Finset Bool := {false,true}

variable {d B : ℝ}

private theorem fits (d B : ℝ) (x : Pair) (h : x ≠ hh) :
    (market d B).Affordable x pair :=
  fun w ↦ (pair_fits x h w).trans (le_max_left _ _)

private theorem below_eight (hb : B < 8) : max 6 B < 8 := max_lt (by norm_num) hb

/-- Funding both labs on both mixed profiles forces both high prizes
at low-low, even if selection there was originally unspecified. -/
theorem conflict (hb : B < 8) (a : Ticket (market d B)) :
    ¬ (a.fund hl = pair ∧ a.fund lh = pair) := by
  rintro ⟨left, right⟩
  have e : (market d B).Same false ll hl := by
    intro j hj; cases j <;> first | rfl | exact (hj rfl).elim
  have f : (market d B).Same true ll lh := by
    intro j hj; cases j <;> first | rfl | exact (hj rfl).elim
  have l : false ∈ a.fund hl := by simp [left, pair]
  have r : true ∈ a.fund lh := by simp [right, pair]
  have mono := (market d B).downward _ _ a.honest
  have u := mono false ll hl e l (by norm_num [market, m, ll, hl, SharedCheck.cost, bit])
  have v := mono true ll lh f r (by norm_num [market, m, ll, lh, SharedCheck.cost, bit])
  have lo : a.fund ll = pair := by
    ext j; cases j <;> simp [u, v, pair]
  have x := (market d B).cover _ _ a.honest e u l
  have y := (market d B).cover _ _ a.honest f v r
  have z := a.safe ll hh
  rw [lo] at z
  norm_num [market, m, Market.payout, pair, hl, lh, hh, SharedCheck.cost, bit] at x y z
  rcases z with z | z <;> linarith

/-- A common pair of adversarial cost profiles works for every mechanism. -/
theorem obstruction (hd : 0 ≤ d) (hb : B < 8) (a : Ticket (market d B)) :
    d ≤ loss a hl pair + loss a lh pair := by
  have bad := conflict hb a
  unfold loss
  rcases subsets (a.fund hl) with l | l | l | l <;>
    rcases subsets (a.fund lh) with r | r | r | r <;>
    rw [l, r] <;>
    first | exact (bad ⟨l, r⟩).elim |
      (norm_num [welfare, market, m, pair, hl, lh, SharedCheck.cost, bit,
        Finset.ext_iff]; linarith)

def reverseSelect (x : Pair) : Finset Bool :=
  if x.1 then {true} else pair

noncomputable def reversePay (_x : Pair) (i : Bool) : ℝ := if i then 4 else 2

set_option maxHeartbeats 2000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
theorem reverse_honest : m.Honest reverseSelect reversePay := by
  intro i ⟨a,b⟩
  constructor
  · cases i <;> cases a <;> cases b <;>
      norm_num [utility, m, reversePay, reverseSelect, pair, SharedCheck.cost, bit]
  · rintro ⟨c,e⟩ h
    have hf := h false
    have ht := h true
    cases i <;> cases a <;> cases b <;> cases c <;> cases e <;>
      norm_num [m, SharedCheck.cost, bit] at hf <;> norm_num [m, SharedCheck.cost, bit] at ht <;>
      norm_num [utility, m, reversePay, reverseSelect, pair, SharedCheck.cost, bit]

theorem reverse_safe : m.Solvent reverseSelect reversePay := by
  rintro ⟨a,b⟩ ⟨c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    norm_num [Market.payout, reverseSelect, reversePay, pair, m, bit]

noncomputable def liftTicket (d B : ℝ) (a : Pair → Finset Bool) (r : Pair → Bool → ℝ)
    (h : m.Honest a r) (c : m.Solvent a r) : Ticket (market d B) :=
  ⟨a, r, h, fun x w ↦ (c x w).trans (le_max_left _ _)⟩

noncomputable def priority (d B : ℝ) : Bool → Ticket (market d B)
  | true => liftTicket d B select pay truthful safe
  | false => liftTicket d B reverseSelect reversePay reverse_honest reverse_safe

noncomputable def fair : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

set_option maxHeartbeats 2000000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
theorem fair_upper (hd : 0 ≤ d) (hb : B < 8) :
    Guarantee (coin fair) (priority d B) (d / 2) := by
  rintro ⟨a,b⟩ s hs
  have h := hs hh
  have bound := below_eight hb
  rw [coin_mean]
  rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
    norm_num [market, m, Market.payout, SharedCheck.cost, bit, hh] at h <;>
    norm_num [loss, priority, liftTicket, welfare, market, m, select, reverseSelect,
      pair, fair, SharedCheck.cost, bit, Finset.ext_iff] <;> linarith

/-- Sharp among lotteries with any finite number of deterministic tables. -/
theorem lower_bound {I : Type*} [Fintype I] (hd : 0 ≤ d) (hb : B < 8)
    {μ : FinDist I} {draw : I → Ticket (market d B)} {D : ℝ}
    (h : Guarantee μ draw D) : d / 2 ≤ D :=
  two_tests (fits d B hl (by decide)) (fits d B lh (by decide)) (obstruction hd hb) h

/-- Every optimal lottery must equalize its expected losses at both mixed profiles. -/
theorem equalize {I : Type*} [Fintype I] (hd : 0 ≤ d) (hb : B < 8)
    {μ : FinDist I} {draw : I → Ticket (market d B)}
    (h : Guarantee μ draw (d / 2)) :
    μ.expect (fun i ↦ loss (draw i) hl pair) = d / 2 ∧
    μ.expect (fun i ↦ loss (draw i) lh pair) = d / 2 :=
  balance (fits d B hl (by decide)) (fits d B lh (by decide)) (obstruction hd hb) h

theorem fair_required (hd : 0 < d) (hb : B < 8) (q : unitInterval)
    (h : Guarantee (coin q) (priority d B) (d / 2)) : (q : ℝ) = 1/2 := by
  have eq := (equalize hd.le hb h).2
  rw [coin_mean] at eq
  norm_num [loss, priority, liftTicket, welfare, market, m, select, reverseSelect,
    pair, lh, SharedCheck.cost, bit, Finset.ext_iff] at eq
  apply mul_right_cancel₀ hd.ne'
  linarith


/-- Even arbitrary random seed spaces cannot improve the fair lottery.
Every seed implements a truthful, affordable rule. -/
theorem sharp (hd : 0 ≤ d) (hb : B < 8) (D : ℝ) :
    (∃ (I : Type) (_ : Fintype I) (μ : FinDist I) (draw : I → Ticket (market d B)),
      Guarantee μ draw D) ↔ d / 2 ≤ D := by
  constructor
  · rintro ⟨I, inst, μ, draw, h⟩
    exact lower_bound hd hb h
  · exact fun h ↦ ⟨Bool, inferInstance, coin fair, priority d B,
      fun x s hx ↦ (fair_upper hd hb x s hx).trans h⟩

theorem original_sharp (D : ℝ) :
    (∃ (I : Type) (_ : Fintype I) (μ : FinDist I) (draw : I → Ticket m),
      Guarantee μ draw D) ↔ 1 / 2 ≤ D := by
  rw [← original]
  exact sharp (by norm_num) (by norm_num) D

private theorem missed (a : Ticket (market d B)) (x : Pair) (mix : x = hl ∨ x = lh)
    (no : a.fund x ≠ pair) : d ≤ loss a x pair := by
  unfold loss
  rcases subsets (a.fund x) with e | e | e | e
  all_goals try exact (no e).elim
  all_goals rw [e]
  all_goals rcases mix with rfl | rfl <;>
    norm_num [welfare, market, m, pair, hl, lh, SharedCheck.cost, bit, Finset.ext_iff] <;>
    linarith

set_option maxHeartbeats 1500000 in
-- Exhaustive finite case analysis normalizes many allocation and payment expressions.
theorem deterministic (hd : 0 ≤ d) (hb : B < 8) (D : ℝ) :
    (∃ a : Ticket (market d B), (market d B).Within a.fund D) ↔ d ≤ D := by
  constructor
  · rintro ⟨a, h⟩
    by_cases f : a.fund hl = pair
    · have no := fun g ↦ conflict hb a ⟨f, g⟩
      exact (missed a lh (.inr rfl) no).trans (h lh pair (fits d B lh (by decide)))
    · exact (missed a hl (.inl rfl) f).trans (h hl pair (fits d B hl (by decide)))
  · intro hD
    refine ⟨priority d B true, ?_⟩
    rintro ⟨a,b⟩ s hs
    have h := hs hh
    rcases subsets s with rfl | rfl | rfl | rfl <;> cases a <;> cases b <;>
      norm_num [market, m, Market.payout, SharedCheck.cost, bit, hh] at h <;>
      norm_num [priority, liftTicket, welfare, market, m, select,
        pair, SharedCheck.cost, bit, Finset.ext_iff] <;> linarith

/-- For any optimal lottery, the probability of joint funding is exactly
one half in each mixed profile. This allows arbitrary truthful tie-breaks. -/
theorem half_joint {I : Type*} [Fintype I] (hd : 0 < d) (hb : B < 8)
    {μ : FinDist I} {draw : I → Ticket (market d B)}
    (h : Guarantee μ draw (d / 2)) (x : Pair) (mix : x = hl ∨ x = lh) :
    μ.expect (fun i ↦ if (draw i).fund x = pair then (1 : ℝ) else 0) = 1/2 := by
  let f (z : Pair) (i : I) : ℝ := if (draw i).fund z = pair then 1 else 0
  have half (z : Pair) (hz : z = hl ∨ z = lh) : 1/2 ≤ μ.expect (f z) := by
    have lo : μ.expect (fun j ↦ d - (d • f z) j) ≤
        μ.expect (fun i ↦ loss (draw i) z pair) := by
      apply μ.expect_mono
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, f]
      split
      next eq => simp [loss, eq]
      next ne => simpa using missed (draw i) z hz ne
    rw [μ.expect_sub (fun _ ↦ d) (d • f z), μ.expect_const, μ.expect_smul, smul_eq_mul] at lo
    have fit : (market d B).Affordable z pair := by
      rcases hz with rfl | rfl <;> apply fits <;> decide
    have up := lo.trans (h z pair fit)
    apply le_of_mul_le_mul_left _ hd
    linarith
  have sum : μ.expect (f hl + f lh) ≤ μ.expect (fun _ ↦ (1 : ℝ)) := by
    apply μ.expect_mono
    intro i
    by_cases l : (draw i).fund hl = pair
    · have r : (draw i).fund lh ≠ pair := fun e ↦ conflict hb (draw i) ⟨l, e⟩
      simp [f, l, r]
    · simp [f, l]; split <;> norm_num
  rw [μ.expect_add, μ.expect_const] at sum
  change μ.expect (f x) = _
  rcases mix with rfl | rfl <;> linarith [half hl (.inl rfl), half lh (.inr rfl)]

end PriorityLottery

end MathEconLibExamples
