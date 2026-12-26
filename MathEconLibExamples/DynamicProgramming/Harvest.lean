/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.DynamicProgramming.PolicyLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When should a firm harvest an asset?

Keeping a productive asset pays 1 and preserves production with probability 1 / 2.
Harvesting pays 3 / 2 once. The exhausted state pays zero. The stationary keep
rule satisfies the Bellman equations exactly for discounts from 2 / 3 through 1.
With one period left, harvesting still pays more.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman.Harvest

variable (β : ℝ≥0)

/-- Admissible survival probabilities. -/
abbrev Prob := Set.Icc (0 : ℝ) 1

/-- Bernoulli law on the two asset states. -/
def coin (p : Prob) : FinDist Bool :=
  ⟨fun x => if x then p.val else 1 - p.val,
    by
      constructor
      · intro x
        cases x
        · exact sub_nonneg.mpr p.property.2
        · exact p.property.1
      · simp⟩

/-- Certain exhaustion. -/
def zeroProb : Prob := ⟨0, le_rfl, zero_le_one⟩

/-- Survival rows with an absorbing exhausted state. -/
def two (k q : Prob) : Model Bool Bool where
  menu := fun _ => Finset.univ
  available := fun _ => ⟨false, Finset.mem_univ _⟩
  reward := fun _ _ => 0
  row := fun x a => coin (if x then (if a then k else q) else zeroProb)

theorem tv_coin (p q : Prob) : tv (coin p) (coin q) = |p.val - q.val| := by
  simp only [tv, Fintype.sum_bool, FinDist.pmf, coin, ite_true, Bool.false_eq_true, ite_false]
  rw [show 1 - p.val - (1 - q.val) = -(p.val - q.val) by ring, abs_neg]
  ring

theorem two_mixes (k q : Prob) (hq : q.val ≤ k.val) :
    ∀ i j, i ≠ j → ∀ a ∈ (two k q).menu i, ∀ b ∈ (two k q).menu j,
      tv ((two k q).row i a) ((two k q).row j b) ≤ k.val := by
  intro i j hij a _ b _
  cases i <;> cases j <;> first
    | exact (hij rfl).elim
    | cases a <;> cases b <;>
        simp [two, tv_coin, zeroProb, abs_of_nonneg k.property.1, abs_of_nonneg q.property.1, hq]

/-- Continuation survival probability. -/
def half : Prob := ⟨1 / 2, by norm_num, by norm_num⟩

/-- True means productive for the state and continue for the action. -/
def asset : Model Bool Bool :=
  {two half zeroProb with
    reward := fun s a => if s then (if a then 1 else 3 / 2) else 0}

/-- Continue whenever possible. -/
def keep : Bool → Bool := fun _ => true
/-- Trial continuation used at both endpoints. -/
def bias : Bool → ℝ := fun s => if s then 2 else 0

theorem asset_score (v : Bool → ℝ) (s a : Bool) :
    score asset β v s a =
      if s then
        (if a then 1 + (β : ℝ) * ((v true + v false) / 2)
        else 3 / 2 + (β : ℝ) * v false)
      else (β : ℝ) * v false := by
  cases s <;> cases a <;>
    norm_num [score, asset, two, FinDist.expect_eq_sum, FinDist.pmf, coin, zeroProb, half]
  ring_nf
  exact Or.inl trivial

theorem asset_backup (s : Bool) : bellman asset 1 bias s = bias s := by
  obtain ⟨a, _, ha⟩ := attained asset 1 bias s
  have ht := score_le_bellman asset 1 bias s (a := true) (Finset.mem_univ _)
  rw [ha, asset_score, asset_score] at ht
  rw [ha, asset_score]
  cases s <;> cases a <;> norm_num [bias] at ht <;> norm_num [bias]

theorem asset_immediate (s : Bool) :
    bellman asset 0 0 s = if s then (3 / 2 : ℝ) else 0 := by
  obtain ⟨a, _, ha⟩ := attained asset 0 0 s
  have ht := score_le_bellman asset 0 0 s (a := false) (Finset.mem_univ _)
  rw [ha, asset_score, asset_score] at ht
  rw [ha, asset_score]
  cases s <;> cases a <;> norm_num at ht <;> norm_num

theorem asset_test (t : ℝ) (ht : t = 2 / 3 ∨ t = 1) (s b : Bool) :
    MarginTest asset bias (1 / 2) t s (keep s) b 0 := by
  intro i j
  simp only [defect, asset_backup, gap, asset_score]
  rcases ht with rfl | rfl <;> cases s <;> cases b <;> cases i <;> cases j <;>
    norm_num [asset, two, tv_coin, half, zeroProb, keep, bias]

/-- A direct application of the margin test to the productive state. -/
theorem keep_advantage (hb : β < 1) (hl : 2 / 3 ≤ (β : ℝ)) :
    0 ≤ gap asset β (valueFunction asset β hb) true true false := by
  have hm : RowBound asset (1 / 2) := two_mixes half zeroProb (by norm_num [half, zeroProb])
  exact (interval_certificate asset false (k := 1 / 2) (l := 2 / 3)
    (by norm_num) (by norm_num) hm (by norm_num) bias true true false 0
    (asset_test _ (.inl rfl) true false) (asset_test _ (.inr rfl) true false)).1 β hl hb

private theorem keep_backup (x : ℝ) (hx : 3 / 2 ≤ 1 + 3 / 4 * (x / 2)) (s : Bool) :
    bellman asset (3 / 4) (fun i => if i then x else 0) s =
      if s then 1 + 3 / 4 * (x / 2) else 0 := by
  let v := fun i : Bool => if i then x else 0
  obtain ⟨a, _, ha⟩ := attained asset (3 / 4) v s
  have ht := score_le_bellman asset (3 / 4) v s (a := true) (Finset.mem_univ _)
  rw [ha, asset_score, asset_score] at ht
  rw [ha, asset_score]
  cases s <;> cases a <;> norm_num [v] at ht ⊢
  linarith

/-- Harvesting now pays 3/2 and leaves nothing to harvest later.
The trial table is the harvest policy's own payoff. Its residual span is 1/16.
The one-step advantage 1/16 plus the correction 3/80 covers the entire loss
because the policy moves to exhaustion with certainty. -/
theorem harvest_now_loss :
    ∀ s : Bool, valueFunction asset (3 / 4) (by norm_num) s -
      (if s then 3 / 2 else 0) ∈ Set.Icc 0 (if s then 1 / 10 else 0) := by
  let w : Bool → ℝ := fun s => if s then 3 / 2 else 0
  have hm : RowBound asset (1 / 2) := two_mixes half zeroProb (by norm_num [half, zeroProb])
  refine policy_loss_le_of_residual asset (3 / 4) (by norm_num) (k := 1 / 2)
    (δ := 1 / 16) (by norm_num) hm (by norm_num) w ?_ (fun _ => false)
    (fun _ => Finset.mem_univ _) w (fun s => if s then 1 / 10 else 0) ?_ ?_
  · intro i j
    unfold w
    rw [keep_backup (3 / 2) (by norm_num), keep_backup (3 / 2) (by norm_num)]
    cases i <;> cases j <;> norm_num
  · funext s
    rw [policyStep, asset_score]
    cases s <;> norm_num [w]
  · intro i b _
    rw [gap, asset_score, asset_score]
    simp only [asset, two, tv_coin]
    cases i <;> cases b <;>
      norm_num [w, half, zeroProb, FinDist.expect_eq_sum, FinDist.pmf, coin]

/-- At discount three quarters the trial value 8/3 gives a gap of 1/2.
The correction is 2/5, leaving exactly the true advantage of keeping. -/
theorem keep_margin_tight :
    gap asset (3 / 4) (valueFunction asset (3 / 4) (by norm_num)) true true false = 1 / 10 := by
  have hm : RowBound asset (1 / 2) := two_mixes half zeroProb (by norm_num [half, zeroProb])
  have hr : ∀ i j : Bool,
      ((if i then (8 / 3 : ℝ) else 0) -
        bellman asset (3 / 4) (fun s => if s then 8 / 3 else 0) i) -
      ((if j then (8 / 3 : ℝ) else 0) -
        bellman asset (3 / 4) (fun s => if s then 8 / 3 else 0) j) ≤ 2 / 3 := by
    intro i j
    rw [keep_backup (8 / 3) (by norm_num), keep_backup (8 / 3) (by norm_num)]
    cases i <;> cases j <;> norm_num
  apply le_antisymm
  · have he : valueFunction asset (3 / 4) (by norm_num) =
        (fun s => if s then 8 / 5 else 0) := by
      symm
      apply (contracts asset (3 / 4) (by norm_num)).fixedPoint_unique
      funext s
      rw [keep_backup (8 / 5) (by norm_num)]
      cases s <;> norm_num
    rw [he, gap, asset_score, asset_score]
    norm_num
  · have h := discounted_gap_lower_bound asset (3 / 4) (by norm_num) (k := 1 / 2)
      (δ := 2 / 3) (by norm_num) hm
      (by norm_num) (fun s => if s then 8 / 3 else 0) hr true true false
    rw [gap, asset_score, asset_score] at h
    norm_num [asset, two, tv_coin, half, zeroProb] at h
    exact h

/-- The cutoff certified by the endpoint test is exact, including the tie.
The right side requires a Bellman solution and the same policy at every horizon
with bounded regret, even at unit discount. -/
theorem asset_cutoff (hb : β ≤ 1) :
    2 / 3 ≤ (β : ℝ) ↔
    ∃ w : Bool → ℝ, ∃ g : ℝ, (β < 1 → g = 0) ∧ (∀ s, bellman asset β w s = w s + g) ∧
      (∀ s, policyStep asset β keep w s = w s + g) ∧
      ∀ n : ℕ, ∀ s, (bellman asset β)^[n] 0 s - (policyStep asset β keep)^[n] 0 s ≤
        (β : ℝ) ^ n * ((3 / 2) / (1 - (β : ℝ) * (1 / 2))) := by
  constructor
  · intro h
    have hm : RowBound asset (1 / 2) := two_mixes half zeroProb (by norm_num [half, zeroProb])
    refine uniform_policy asset β false (k := 1 / 2) (l := 2 / 3) (R := 3 / 2)
      (by norm_num) (by norm_num) hm (by norm_num) ?_ bias keep
      (fun _ => Finset.mem_univ _) (fun s b _ => asset_test _ (.inl rfl) s b)
      (fun s b _ => asset_test _ (.inr rfl) s b) h hb
    intro i j
    rw [asset_immediate, asset_immediate]
    cases i <;> cases j <;> norm_num
  · rintro ⟨w, g, _, hs, hπ, _⟩
    have h0 := hπ false
    have h1 := hπ true
    have hh := score_le_bellman asset β w true (a := false) (Finset.mem_univ _)
    rw [hs] at hh
    simp only [policyStep, keep, asset_score, ite_true, Bool.false_eq_true, ite_false] at h0 h1 hh
    have he : (3 / 2 : ℝ) ≤ w true - w false := by linarith only [h0, hh]
    have hp : 0 ≤ 1 - (β : ℝ) / 2 := by linarith only [show (β : ℝ) ≤ 1 from hb]
    linarith only [mul_le_mul_of_nonneg_left he hp, h0, h1]

theorem asset_tie :
    gap asset (2 / 3) (valueFunction asset (2 / 3) (by norm_num)) true true false = 0 := by
  let w : Bool → ℝ := fun s => if s then 3 / 2 else 0
  have hw : bellman asset (2 / 3) w = w := by
    funext s
    obtain ⟨a, _, ha⟩ := attained asset (2 / 3) w s
    rw [ha, asset_score]
    cases s <;> cases a <;> norm_num [w]
  have he : w = valueFunction asset (2 / 3) (by norm_num) :=
    (contracts asset (2 / 3) (by norm_num)).fixedPoint_unique hw
  rw [← he, gap, asset_score, asset_score]
  norm_num [w]

/-- The stationary recommendation need not maximize the one-period payoff. -/
theorem one_period_loss :
    bellman asset 1 0 true - policyStep asset 1 keep 0 true = 1 / 2 := by
  obtain ⟨a, _, ha⟩ := attained asset 1 0 true
  have ht := score_le_bellman asset 1 0 true (a := false) (Finset.mem_univ _)
  rw [ha, asset_score, asset_score] at ht
  rw [ha, policyStep, asset_score, asset_score]
  cases a <;> norm_num at ht
  norm_num [keep]

/-- A perennial asset with a unit payoff and no alternative action. -/
def perennial : Model Unit Unit where
  menu := fun _ => Finset.univ
  available := fun _ => ⟨(), Finset.mem_univ _⟩
  reward := fun _ _ => 1
  row := fun _ _ => FinDist.pure ()

/-- At unit discount the uniform certificate returns gain one.
A zero-gain fixed point would be impossible for this self-loop. -/
theorem perennial_gain :
    ∃ w : Unit → ℝ, ∀ s, bellman perennial 1 w s = w s + 1 := by
  have hm : RowBound perennial 0 := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have he (t : ℝ) (s b : Unit) (_ : b ∈ perennial.menu s) :
      MarginTest perennial 0 0 t s () b 0 := by
    intro i j
    rw [Subsingleton.elim i j, Subsingleton.elim b ()]
    simp only [gap, sub_self, mul_zero, le_refl]
  have hr (i j : Unit) : bellman perennial 0 0 i - bellman perennial 0 0 j ≤ 0 := by
    rw [Subsingleton.elim i j, sub_self]
  obtain ⟨w, g, _, hs, hp, _⟩ := uniform_policy perennial 1 () (k := 0) (l := 0)
    le_rfl zero_lt_one hm zero_lt_one hr 0 (fun _ => ()) (fun _ => Finset.mem_univ _)
    (he 0) (he 1) (by norm_num) le_rfl
  have hg := hp ()
  simp only [policyStep, score, perennial, FinDist.expect_pure, NNReal.coe_one, one_mul] at hg
  have h : g = 1 := by linarith
  exact ⟨w, by simpa only [h] using hs⟩

end MathEconLib.DynamicProgramming.StochasticBellman.Harvest
