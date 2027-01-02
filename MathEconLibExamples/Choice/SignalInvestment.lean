/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.LoanCapital
public import MathEconLib.Probability.FinDist.Expect

/-!
# Investment and borrowing after partial information

A firm observes a signal, chooses a portfolio and draws on its credit line before the
payoff state is known. The signal law and conditional laws specify the joint model.
The finite portfolio type can encode arbitrary compatibility constraints. The cost of
a portfolio is known when it is chosen. Operating surplus is net of principal.

Coarsening the signal forces the firm to make the same choice across several reports.
A lossless coarsening permits ties and imposes no restrictions at null reports.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.SignalInvestment

open MathEconLib.Preferences MathEconLib.Choice MathEconLib.Probability LoanCapital

variable {S Ω A T : Type*} [Fintype S] [Fintype Ω]
  (law : FinDist S) (post : S → FinDist Ω)
  (cost : A → ℝ) (pay : A → Ω → ℝ) (rate cash : ℝ)

/-- Conditional surplus before financing. -/
def mean (s : S) (a : A) := (post s).expect (pay a)

/-- Payoff after optimally funding the selected portfolio at a nonnegative spread. -/
def profit (s : S) := net cost (mean post pay s) rate cash

/-- A policy observes the signal but cannot condition on the later payoff state. -/
def score (x : S → A) := law.expect fun s => profit post cost pay rate cash s (x s)

omit [Fintype S] in
/-- Conditional optimization compares against every other portfolio and feasible draw. -/
theorem financed_iff (hr : 0 ≤ rate) (s : S) (a : A) :
    a ∈ maximizers (Preference.ofUtility (profit post cost pay rate cash s)) Set.univ ↔
    ∀ y : A, ∀ loan : ℝ, 0 ≤ loan → cost y ≤ cash + loan →
      (post s).expect (fun w => pay y w - rate * loan) ≤ profit post cost pay rate cash s a := by
  rw [profit, optimal_iff cost (mean post pay s) rate cash hr]
  simp only [Set.mem_univ, true_and, forall_const, FinDist.expect_sub, FinDist.expect_const, mean]

omit [Fintype S] in
/-- A pointwise optimal policy exists without any convexity assumption. -/
theorem select [Finite A] [Nonempty A] :
    ∃ x : S → A, ∀ s, ∀ a, profit post cost pay rate cash s a ≤
      profit post cost pay rate cash s (x s) := by
  let _ := Fintype.ofFinite A
  have h (s : S) : ∃ a : A, ∀ b, profit post cost pay rate cash s b ≤
      profit post cost pay rate cash s a := by
    obtain ⟨a, _, best⟩ := Finset.univ.exists_max_image
      (profit post cost pay rate cash s) Finset.univ_nonempty
    exact ⟨a, fun b => best b (Finset.mem_univ b)⟩
  exact Classical.axiomOfChoice h

/-- The exact loss from using any other policy, including a coarser one. -/
theorem regret (x y : S → A) :
    score law post cost pay rate cash x - score law post cost pay rate cash y =
      law.expect (fun s => profit post cost pay rate cash s (x s) -
        profit post cost pay rate cash s (y s)) := (law.expect_sub _ _).symm

/-- Equality with a pointwise optimum requires and suffices for optimality at
every positive-mass report. -/
theorem equal_iff {x : S → A}
    (best : ∀ s, ∀ a, profit post cost pay rate cash s a ≤ profit post cost pay rate cash s (x s))
    (y : S → A) :
    score law post cost pay rate cash y = score law post cost pay rate cash x ↔
      ∀ s ∈ law.support, ∀ a,
        profit post cost pay rate cash s a ≤ profit post cost pay rate cash s (y s) := by
  let f := profit post cost pay rate cash
  rw [score, score, FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
  have le (s : S) (_ : s ∈ law.support) :
      law.pmf s • f s (y s) ≤ law.pmf s • f s (x s) :=
    mul_le_mul_of_nonneg_left (best s _) (law.nonneg s)
  rw [Finset.sum_eq_sum_iff_of_le le]
  constructor
  · intro h s hs a
    have pos : 0 < law.pmf s := (Finset.mem_filter.mp hs).2
    have eq : f s (y s) = f s (x s) := mul_left_cancel₀ pos.ne' (h s hs)
    exact (best s a).trans eq.ge
  · intro h s hs
    exact congrArg (fun z : ℝ => law.pmf s • z) (le_antisymm (best s _) (h s hs _))

/-- A best coarse policy exists even when some reports are impossible. -/
theorem coarse_attained [Finite A] [Nonempty A] [Finite T] (report : S → T) :
    ∃ y : T → A, ∀ z : T → A, score law post cost pay rate cash (z ∘ report) ≤
      score law post cost pay rate cash (y ∘ report) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite T
  obtain ⟨y, _, h⟩ := Finset.univ.exists_max_image
    (fun z : T → A => score law post cost pay rate cash (z ∘ report)) Finset.univ_nonempty
  exact ⟨y, fun z => h z (Finset.mem_univ z)⟩

/-- The optimized information premium vanishes exactly when every coarse report
admits a common conditional maximizer across the positive-mass signals it combines. -/
theorem no_loss_iff (report : S → T) {x : S → A} {y : T → A}
    (fine : ∀ s, ∀ a, profit post cost pay rate cash s a ≤ profit post cost pay rate cash s (x s))
    (coarse : ∀ z : T → A, score law post cost pay rate cash (z ∘ report) ≤
      score law post cost pay rate cash (y ∘ report)) :
    score law post cost pay rate cash (y ∘ report) = score law post cost pay rate cash x ↔
    ∀ t : T, ∃ a : A, ∀ s ∈ law.support, report s = t →
      a ∈ maximizers (Preference.ofUtility (profit post cost pay rate cash s)) Set.univ := by
  constructor
  · intro h t
    have hb := (equal_iff law post cost pay rate cash fine _).mp h
    refine ⟨y t, fun s hs he => ?_⟩
    subst t
    exact (mem_maximizers_ofUtility ..).mpr ⟨Set.mem_univ _, fun a _ => hb s hs a⟩
  · intro h
    choose z hz using h
    have eq := (equal_iff law post cost pay rate cash fine (z ∘ report)).mpr
      (fun s hs a => ((mem_maximizers_ofUtility ..).mp
        (hz (report s) s hs rfl)).2 (Set.mem_univ a))
    exact le_antisymm (law.expect_mono _ _ fun s => fine s _) (eq.symm.le.trans (coarse z))

/-- Conditional supporting prices aggregate to a global ex ante supporting price
for internal cash, even if the competing policy changes at the new balance. -/
theorem shadow_bound {x : S → A} {p : S → ℝ}
    (cert : ∀ s ∈ law.support, supports cost (mean post pay s) rate cash Set.univ (x s) (p s))
    (y : S → A) (b : ℝ) :
    score law post cost pay rate b y ≤
      score law post cost pay rate cash x + law.expect p * (b - cash) := by
  let f := fun s => profit post cost pay rate cash s (x s)
  have le := law.expect_mono_of_support
    (fun s => profit post cost pay rate b s (y s)) (f + (b - cash) • p)
    (fun s hs => by
      change _ ≤ f s + (b - cash) * p s
      rw [mul_comm]
      exact (cert s hs).2 (y s) (Set.mem_univ _) b)
  rw [FinDist.expect_add, FinDist.expect_smul, smul_eq_mul, mul_comm] at le
  exact le

/-- A report-contingent policy is jointly optimal against all competing portfolios
and loans exactly when it is conditionally optimal on support. -/
theorem policy_iff [Finite A] [Nonempty A] (hr : 0 ≤ rate) (x : S → A) :
    (∀ y : S → A, ∀ loan : S → ℝ, (∀ s, 0 ≤ loan s ∧ cost (y s) ≤ cash + loan s) →
      law.expect (fun s => (post s).expect (pay (y s)) - rate * loan s) ≤
        score law post cost pay rate cash x) ↔
    ∀ s ∈ law.support,
      x s ∈ maximizers (Preference.ofUtility (profit post cost pay rate cash s)) Set.univ := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := select post cost pay rate cash
    have eq : score law post cost pay rate cash x = score law post cost pay rate cash z :=
      le_antisymm (law.expect_mono _ _ fun s => hz s _)
        (h z (fun s => draw cost cash (z s)) fun s => (draw_le_iff ..).mp le_rfl)
    intro s hs
    exact (mem_maximizers_ofUtility ..).mpr ⟨Set.mem_univ _, fun a _ =>
      (equal_iff law post cost pay rate cash hz x).mp eq s hs a⟩
  · intro h y loan ok
    apply law.expect_mono_of_support
    intro s hs
    exact ((LoanCapital.optimal_iff cost (mean post pay s) rate cash hr Set.univ (x s)).mp
      (h s hs)).2 (y s) (Set.mem_univ _) (loan s) (ok s).1 (ok s).2

/-- An investment requiring two units competes with abstention. With one unit
of cash, the good signal induces a one-unit loan. Without the signal the best
constant policy abstains. The gain from information is two. -/
theorem signal_switch :
    let k := fun a : Bool => if a then (2 : ℝ) else 0
    let v := fun a w : Bool => if a then (if w then (6 : ℝ) else -4) else 0
    let post' := fun s : Bool => FinDist.pure s
    let score' := score FinDist.uniform post' k v 2 1
    (∀ s a, profit post' k v 2 1 s a ≤ profit post' k v 2 1 s s) ∧
    draw k 1 true = 1 ∧ score' id = 2 ∧ score' (fun _ => false) = 0 ∧
    score' (fun _ => true) = -1 := by
  intro k v post' score'
  constructor
  · intro s a
    cases s <;> cases a <;>
      norm_num [profit, net, mean, post', FinDist.expect_pure, draw, k, v, max_def]
  · unfold score' score
    rw [FinDist.expect_eq_sum, FinDist.expect_eq_sum, FinDist.expect_eq_sum]
    norm_num [Fintype.sum_bool, profit, net, mean, post', FinDist.expect_pure, draw, k, v, max_def]

variable {I : Type*} [Fintype I]

/-- Total capital required by the selected projects. -/
def investment (k : I → ℝ) (x : I → Bool) := ∑ i, if x i then k i else 0

/-- Project surpluses add across the selected portfolio in each payoff state. -/
def returns (v : I → Ω → ℝ) (x : I → Bool) (w : Ω) :=
  ∑ i, if x i then v i w else 0

omit [Fintype S] in
/-- All projects face the same realization. No independence is used. -/
theorem mean_returns (v : I → Ω → ℝ) (s : S) (x : I → Bool) :
    mean post (returns v) s x = ∑ i, if x i then (post s).expect (v i) else 0 := by
  unfold mean returns
  rw [FinDist.expect_eq_sum]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> simp [FinDist.expect_eq_sum]

/-- Local accept/reject tests certify the entire signal-dependent portfolio, including
the response to any new cash balance. At the original cash balance the price term
vanishes and the policy is optimal even against a complete portfolio redesign. -/
theorem project_bound (k : I → ℝ) (v : I → Ω → ℝ) (hr : 0 ≤ rate)
    (x : S → I → Bool) (p : S → ℝ)
    (bounds : ∀ s ∈ law.support, 0 ≤ p s ∧ p s ≤ rate)
    (accept : ∀ s ∈ law.support, ∀ i, x s i = true → p s * k i ≤ (post s).expect (v i))
    (reject : ∀ s ∈ law.support, ∀ i, x s i = false → (post s).expect (v i) ≤ p s * k i)
    (balance : ∀ s ∈ law.support, p s * (investment k (x s) - cash) =
      rate * draw (investment k) cash (x s)) (y : S → I → Bool) (b : ℝ) :
    score law post (investment k) (returns v) rate b y ≤
      score law post (investment k) (returns v) rate cash x + law.expect p * (b - cash) := by
  apply shadow_bound
  intro s hs
  rw [supports_iff _ _ _ _ hr]
  refine ⟨(bounds s hs).1, (bounds s hs).2, ?_, balance s hs⟩
  simp only [mean_returns]
  exact portfolio k (fun i => (post s).expect (v i)) (p s) (x s) (accept s hs) (reject s hs)

end MathEconLib.Examples.Choice.SignalInvestment
