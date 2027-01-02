/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite investment and consumption under purchase-price uncertainty

A finite wealth state has an affordable menu of nonnegative investment
quantities, including an option of investing zero. Consumption is the
remaining wealth. For a fixed purchased quantity, the next-state row is
independent of the current quote.

The existing native stochastic Bellman operator therefore gives exact
endpoint value envelopes, including when higher quotes delete actions.
A high-price optimal sequence of decision rules is feasible at all lower
quotes. If the menu is stable over the interval, a consumption-utility
Lipschitz bound provides a finite-horizon price-error tariff. The stable
menu condition is essential: small quote changes can entirely delete a
profitable investment.

This is discrete finite portfolio dynamic programming, not the continuous-time
Merton model or a claim about quote-dependent return laws.
-/

@[expose] public noncomputable section

open MathEconLib.Probability
open MathEconLib.DynamicProgramming.StochasticBellman
open NNReal
open scoped BigOperators

namespace MathEconLibExamples.InvestmentPrice

variable {S A : Type*}

/-- Static purchase budgets, not a second dynamic-programming or probability carrier. -/
structure PurchaseBudget (S A : Type*) where
  wealth : S → ℝ
  units : S → A → ℝ
  base : S → Finset A
  wealth_nonneg : ∀ s, 0 ≤ wealth s
  units_nonneg : ∀ s a, 0 ≤ units s a
  zero_available : ∀ s, ∃ a ∈ base s, units s a = 0

namespace PurchaseBudget

variable (B : PurchaseBudget S A)

/-- The physical purchase is feasible precisely when the current quote fits the budget. -/
def affordable (p : S → ℝ) (s : S) : Finset A := by
  classical
  exact (B.base s).filter (fun a ↦ p s * B.units s a ≤ B.wealth s)

@[simp] theorem mem_affordable (p : S → ℝ) (s : S) (a : A) :
    a ∈ B.affordable p s ↔ a ∈ B.base s ∧ p s * B.units s a ≤ B.wealth s := by
  classical
  simp [affordable]

/-- Zero investment is feasible for every quote. -/
theorem affordable_nonempty (p : S → ℝ) (s : S) : (B.affordable p s).Nonempty := by
  obtain ⟨a, ha, hz⟩ := B.zero_available s
  exact ⟨a, (B.mem_affordable p s a).mpr ⟨ha, by simpa [hz] using B.wealth_nonneg s⟩⟩

/-- Higher prices cannot expand the menu of nonnegative purchases. -/
theorem affordable_subset {l h : S → ℝ} (hlh : l ≤ h) (s : S) :
    B.affordable h s ⊆ B.affordable l s := by
  intro a ha
  obtain ⟨hm, hb⟩ := (B.mem_affordable h s a).mp ha
  exact (B.mem_affordable l s a).mpr
    ⟨hm, (mul_le_mul_of_nonneg_right (hlh s) (B.units_nonneg s a)).trans hb⟩

/-- Both endpoint menus are attained: the high one is the common feasible set,
and the low one the set of possibly feasible actions. -/
theorem affordable_interval (l h : S → ℝ) (hlh : l ≤ h) (s : S) (a : A) :
    (a ∈ B.affordable h s ↔ ∀ p, l ≤ p → p ≤ h → a ∈ B.affordable p s) ∧
      (a ∈ B.affordable l s ↔ ∃ p, l ≤ p ∧ p ≤ h ∧ a ∈ B.affordable p s) := by
  constructor
  · constructor
    · intro ha p _ hph
      exact B.affordable_subset hph s ha
    · intro ha
      exact ha h hlh le_rfl
  · constructor
    · intro ha
      exact ⟨l, le_rfl, hlh, ha⟩
    · rintro ⟨p, hlp, _, ha⟩
      exact B.affordable_subset hlp s ha

/-- Exact stability test: no base action crosses its affordability threshold. -/
theorem affordable_eq_iff_no_cliff (l h : S → ℝ) (hlh : l ≤ h) :
    B.affordable l = B.affordable h ↔
      ∀ s a, a ∈ B.base s → ¬ (l s * B.units s a ≤ B.wealth s ∧
        B.wealth s < h s * B.units s a) := by
  constructor
  · intro he s a ha hcliff
    have hm := (B.mem_affordable l s a).mpr ⟨ha, hcliff.1⟩
    rw [he] at hm
    exact (not_lt_of_ge ((B.mem_affordable h s a).mp hm).2) hcliff.2
  · intro hn
    funext s
    ext a
    constructor
    · intro ha
      obtain ⟨hm, hb⟩ := (B.mem_affordable l s a).mp ha
      exact (B.mem_affordable h s a).mpr
        ⟨hm, le_of_not_gt (fun hf ↦ hn s a hm ⟨hb, hf⟩)⟩
    · intro ha
      exact B.affordable_subset hlh s ha

variable [Fintype S]

/-- An economic budget client of the native stochastic Bellman model.
Feasible actions consume leftover cash and carry their given next-state row. -/
def quotedModel (u : S → ℝ → ℝ) (row : S → A → FinDist S) (p : S → ℝ) :
    Model S A where
  menu := B.affordable p
  available := B.affordable_nonempty p
  reward s a := u s (B.wealth s - p s * B.units s a)
  row := row

variable (u : S → ℝ → ℝ) (row : S → A → FinDist S) (β : ℝ≥0)

private theorem score_price_mono (hu : ∀ s, Monotone (u s))
    {l h : S → ℝ} (hlh : l ≤ h) {v w : S → ℝ} (hvw : v ≤ w) (s : S) (a : A) :
    score (B.quotedModel u row h) β v s a ≤ score (B.quotedModel u row l) β w s a := by
  have hcost := mul_le_mul_of_nonneg_right (hlh s) (B.units_nonneg s a)
  have hreward := hu s (sub_le_sub_left hcost (B.wealth s))
  have he := (row s a).expect_mono v w hvw
  exact add_le_add hreward (mul_le_mul_of_nonneg_left he β.coe_nonneg)

/-- Higher quotes and a smaller continuation cannot increase optimal value.
The two native menus may differ. -/
theorem bellman_price_mono (hu : ∀ s, Monotone (u s))
    {l h : S → ℝ} (hlh : l ≤ h) {v w : S → ℝ} (hvw : v ≤ w) :
    bellman (B.quotedModel u row h) β v ≤ bellman (B.quotedModel u row l) β w := by
  intro s
  obtain ⟨a, ha, he⟩ := attained (B.quotedModel u row h) β v s
  have hl : a ∈ (B.quotedModel u row l).menu s := B.affordable_subset hlh s ha
  rw [he]
  exact (B.score_price_mono u row β hu hlh hvw s a).trans
    (score_le_bellman (B.quotedModel u row l) β w s hl)

/-- Native finite-horizon reoptimization from a specified terminal value. -/
theorem horizon_price_mono (hu : ∀ s, Monotone (u s))
    {l h : S → ℝ} (hlh : l ≤ h) (z : S → ℝ) (n : ℕ) :
    (bellman (B.quotedModel u row h) β)^[n] z ≤
      (bellman (B.quotedModel u row l) β)^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact B.bellman_price_mono u row β hu hlh ih

/-- The interval value envelope is exact, with the endpoint prices witnessing
its least and greatest values. This permits affordability cliffs. -/
theorem horizon_price_interval (hu : ∀ s, Monotone (u s))
    (l h : S → ℝ) (hl : 0 ≤ l) (hlh : l ≤ h) (z : S → ℝ) (n : ℕ) (s : S) :
    IsLeast {y | ∃ p : S → ℝ, 0 ≤ p ∧ l ≤ p ∧ p ≤ h ∧
        y = (bellman (B.quotedModel u row p) β)^[n] z s}
      ((bellman (B.quotedModel u row h) β)^[n] z s) ∧
    IsGreatest {y | ∃ p : S → ℝ, 0 ≤ p ∧ l ≤ p ∧ p ≤ h ∧
        y = (bellman (B.quotedModel u row p) β)^[n] z s}
      ((bellman (B.quotedModel u row l) β)^[n] z s) := by
  constructor
  · refine ⟨⟨h, hl.trans hlh, hlh, le_rfl, rfl⟩, ?_⟩
    rintro y ⟨p, _, _, hph, rfl⟩
    exact B.horizon_price_mono u row β hu hph z n s
  · refine ⟨⟨l, hl, le_rfl, hlh, rfl⟩, ?_⟩
    rintro y ⟨p, _, hlp, _, rfl⟩
    exact B.horizon_price_mono u row β hu hlp z n s

/-- Evaluate a finite sequence of native decision rules backwards. -/
def evaluateRules (M : Model S A) (β : ℝ≥0) (rules : List (S → A)) (z : S → ℝ) : S → ℝ :=
  rules.foldr (policyStep M β) z

private theorem evaluateRules_price_mono (hu : ∀ s, Monotone (u s))
    {l h : S → ℝ} (hlh : l ≤ h) (rules : List (S → A)) (z : S → ℝ) :
    evaluateRules (B.quotedModel u row h) β rules z ≤
      evaluateRules (B.quotedModel u row l) β rules z := by
  induction rules with
  | nil => exact le_rfl
  | cons π rules ih =>
    intro s
    change score (B.quotedModel u row h) β
        (evaluateRules (B.quotedModel u row h) β rules z) s (π s) ≤
      score (B.quotedModel u row l) β
        (evaluateRules (B.quotedModel u row l) β rules z) s (π s)
    exact B.score_price_mono u row β hu hlh ih s (π s)

/-- A high-price optimal finite sequence of decision rules is jointly feasible
at every lower quote and achieves at least its high-price value there. The
high endpoint itself therefore attains the guarantee. -/
theorem exists_robust_rules (hu : ∀ s, Monotone (u s)) (h : S → ℝ)
    (z : S → ℝ) (n : ℕ) :
    ∃ rules : List (S → A), rules.length = n ∧
      evaluateRules (B.quotedModel u row h) β rules z =
        (bellman (B.quotedModel u row h) β)^[n] z ∧
      ∀ p : S → ℝ, p ≤ h →
        (∀ π ∈ rules, ∀ s, π s ∈ B.affordable p s) ∧
        evaluateRules (B.quotedModel u row h) β rules z ≤
          evaluateRules (B.quotedModel u row p) β rules z := by
  classical
  have hex : ∀ m : ℕ, ∃ rules : List (S → A), rules.length = m ∧
      (∀ π ∈ rules, ∀ s, π s ∈ B.affordable h s) ∧
      evaluateRules (B.quotedModel u row h) β rules z =
        (bellman (B.quotedModel u row h) β)^[m] z := by
    intro m
    induction m with
    | zero =>
      refine ⟨[], rfl, by simp, ?_⟩
      simp [evaluateRules]
    | succ m ih =>
      obtain ⟨rules, hlen, hlegal, heval⟩ := ih
      choose π hπ he using fun s ↦ attained (B.quotedModel u row h) β
        ((bellman (B.quotedModel u row h) β)^[m] z) s
      refine ⟨π :: rules, by simp [hlen], ?_, ?_⟩
      · intro τ hτ s
        rcases List.mem_cons.mp hτ with (rfl | hτ)
        · exact hπ s
        · exact hlegal τ hτ s
      · funext s
        rw [Function.iterate_succ_apply']
        change policyStep (B.quotedModel u row h) β π
          (evaluateRules (B.quotedModel u row h) β rules z) s = _
        rw [heval]
        exact (he s).symm
  obtain ⟨rules, hlen, hlegal, heval⟩ := hex n
  refine ⟨rules, hlen, heval, fun p hph ↦ ?_⟩
  exact ⟨fun π hπ s ↦ B.affordable_subset hph s (hlegal π hπ s),
    B.evaluateRules_price_mono u row β hu hph rules z⟩

/-- Scalar accumulated error tariff for one-period error δ. -/
def errorBudget (β : ℝ≥0) (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => δ + (β : ℝ) * errorBudget β δ n

/-- The scalar tariff is exactly a discounted finite geometric sum. -/
theorem errorBudget_eq_sum (β : ℝ≥0) (δ : ℝ) (n : ℕ) :
    errorBudget β δ n = δ * ∑ k ∈ Finset.range n, (β : ℝ)^k := by
  induction n with
  | zero => simp [errorBudget]
  | succ n ih =>
    rw [errorBudget, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ, ← Finset.sum_mul]
    ring

/-- For a stable menu, a bounded quote interval creates only a bounded
consumption reward loss, which propagates through the native Bellman recursion.
Unlike the exact endpoint envelope, this continuous error tariff explicitly
requires that no action crosses its affordability threshold. -/
theorem horizon_stable_price_error
    (l h : S → ℝ) (hlh : l ≤ h) (hstable : B.affordable l = B.affordable h)
    {L Q ε : ℝ} (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (hunits : ∀ s a, a ∈ B.base s → B.units s a ≤ Q)
    (hwidth : ∀ s, h s - l s ≤ ε)
    (hLip : ∀ s x y, |u s x - u s y| ≤ L * |x - y|)
    (z : S → ℝ) (n : ℕ) (s : S) :
    (bellman (B.quotedModel u row l) β)^[n] z s -
      (bellman (B.quotedModel u row h) β)^[n] z s ≤
        L * Q * ε * ∑ k ∈ Finset.range n, (β : ℝ)^k := by
  rw [← errorBudget_eq_sum β (L * Q * ε)]
  induction n generalizing s with
  | zero => simp [errorBudget]
  | succ n ih =>
    let v := (bellman (B.quotedModel u row l) β)^[n] z
    let w := (bellman (B.quotedModel u row h) β)^[n] z
    let D := errorBudget β (L * Q * ε) n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', errorBudget]
    obtain ⟨a, ha, he⟩ := attained (B.quotedModel u row l) β v s
    have hah : a ∈ (B.quotedModel u row h).menu s := by
      change a ∈ B.affordable l s at ha
      change a ∈ B.affordable h s
      rwa [← hstable]
    have hbase := ((B.mem_affordable l s a).mp ha).1
    have hcost : 0 ≤ (h s - l s) * B.units s a :=
      mul_nonneg (sub_nonneg.mpr (hlh s)) (B.units_nonneg s a)
    have hcons : |(B.wealth s - l s * B.units s a) -
        (B.wealth s - h s * B.units s a)| = (h s - l s) * B.units s a := by
      have heq : (B.wealth s - l s * B.units s a) -
        (B.wealth s - h s * B.units s a) = (h s - l s) * B.units s a := by ring
      rw [heq, abs_of_nonneg hcost]
    have hprod : (h s - l s) * B.units s a ≤ ε * Q :=
      (mul_le_mul_of_nonneg_left (hunits s a hbase) (sub_nonneg.mpr (hlh s))).trans
        (mul_le_mul_of_nonneg_right (hwidth s) hQ)
    have hreward : u s (B.wealth s - l s * B.units s a) -
        u s (B.wealth s - h s * B.units s a) ≤ L * Q * ε := by
      calc
        _ ≤ |u s (B.wealth s - l s * B.units s a) -
            u s (B.wealth s - h s * B.units s a)| := le_abs_self _
        _ ≤ L * ((h s - l s) * B.units s a) := by
          rw [← hcons]
          exact hLip s _ _
        _ ≤ L * (ε * Q) := mul_le_mul_of_nonneg_left hprod hL
        _ = L * Q * ε := by ring
    have hcont : (row s a).expect v - (row s a).expect w ≤ D := by
      rw [← FinDist.expect_sub, ← (row s a).expect_const D]
      exact (row s a).expect_mono _ _ (fun t ↦ ih t)
    have hb := score_le_bellman (B.quotedModel u row h) β w s hah
    rw [he]
    change score (B.quotedModel u row l) β v s a -
      bellman (B.quotedModel u row h) β w s ≤ L * Q * ε + (β : ℝ) * D
    change u s (B.wealth s - h s * B.units s a) + (β : ℝ) * (row s a).expect w ≤ _ at hb
    change u s (B.wealth s - l s * B.units s a) + (β : ℝ) * (row s a).expect v -
      bellman (B.quotedModel u row h) β w s ≤ L * Q * ε + (β : ℝ) * D
    linarith only [hb, hreward, mul_le_mul_of_nonneg_left hcont β.coe_nonneg]

end PurchaseBudget

end MathEconLibExamples.InvestmentPrice

end
