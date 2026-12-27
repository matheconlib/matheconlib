/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.InterbankClearing
public import MathEconLib.Choice.Maximizers
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Least capital to contain interbank defaults

Fix external assets after the shock. Choose repayment floors (for example, face value
at essential banks and zero elsewhere). First clear with the floors guaranteed.
Inject precisely the shortfall at each floored bank, evaluated at those payments.
Ordinary clearing then supports the same vector. No alternative placement of funds
can cost less, even if assistance to debtors changes what creditors collect.

This is a single-shock intervention with divisible external capital. It minimizes the
sum of injections, with no bankruptcy costs, haircuts on new capital or later recovery.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.ContagionCapital

open InterbankClearing MathEconLib.Preferences MathEconLib.Choice

variable {I : Type*} [Fintype I] (share : I → I → ℝ) (face cash floor : I → ℝ)

/-- Direct top-up computed at a guaranteed clearing vector. -/
def injection (p : I → ℝ) (i : I) :=
  max 0 (floor i - (cash i + receipts share p i))

/-- Capital is nonnegative and the targets hold at some ordinary clearing. -/
def implements (c : I → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ ∃ q, clears share face (cash + c) 0 q ∧ floor ≤ q

/-- Protection even if the ordinary clearing selection is unknown. -/
def safe (c : I → ℝ) : Prop :=
  (∀ i, 0 ≤ c i) ∧ ∀ q, clears share face (cash + c) 0 q → floor ≤ q

variable {p q c : I → ℝ}

theorem realize (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i)
    (hp : clears share face cash floor p) :
    clears share face (cash + injection share cash floor p) 0 p ∧ floor ≤ p := by
  constructor
  · refine ⟨hp.1, funext fun i => ?_⟩
    have h := congrFun hp.2 i
    have h₀ := (bounds i).1
    simp only [step, Pi.add_apply, Pi.zero_apply, injection] at h ⊢
    grind
  · intro i
    have h := congrFun hp.2 i
    unfold step at h
    exact (le_min (bounds i).2 (le_max_left _ _)).trans h.le

/-- Any extra repayment by an alternative plan has to be financed. This local
inequality charges it against the new injection and the extra incoming payments. -/
theorem local_bound (hs : ∀ j i, 0 ≤ share j i) (he : ∀ i, 0 ≤ cash i)
    (hp : clears share face cash floor p) (hc : ∀ i, 0 ≤ c i)
    (hq : clears share face (cash + c) 0 q) (target : floor ≤ q) (i : I) :
    injection share cash floor p i + excess p q i ≤ c i + receipts share (excess p q) i := by
  have ha := congrFun hp.2 i
  have hb := congrFun hq.2 i
  have diff := receipts_change share hs p q i
  have hz : 0 ≤ receipts share (excess p q) i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hs j i) (le_max_left _ _)
  have hn : 0 ≤ cash i + c i + receipts share q i :=
    add_nonneg (add_nonneg (he i) (hc i))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hs j i) (hq.1 j).1)
  simp only [step, Pi.add_apply, Pi.zero_apply, max_eq_right hn] at ha hb
  have hpay := hb.ge.trans (min_le_right _ _)
  have htarget := target i
  have hface := (hq.1 i).2
  have hci := hc i
  change max 0 (floor i - (cash i + receipts share p i)) + max 0 (q i - p i) ≤ _
  grind

/-- The shortfall plan is optimal against all injections anywhere in the network.
Only weak row bounds are needed for this comparison. -/
theorem lower (hs : ∀ j i, 0 ≤ share j i) (rows : ∀ j, ∑ i, share j i ≤ 1)
    (he : ∀ i, 0 ≤ cash i) (hp : clears share face cash floor p)
    (hc : implements share face cash floor c) :
    ∑ i, injection share cash floor p i ≤ ∑ i, c i := by
  obtain ⟨nn, q, hq, target⟩ := hc
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    local_bound share face cash floor hs he hp nn hq target i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, total_receipts] at le
  have bound : ∑ j, (∑ i, share j i) * excess p q j ≤ ∑ j, excess p q j :=
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (le_max_left _ _) (rows j)
  linarith

/-- An attained minimum, uniform over the choice of guaranteed clearing vector. -/
theorem optimal (hs : ∀ j i, 0 ≤ share j i) (rows : ∀ j, ∑ i, share j i ≤ 1)
    (he : ∀ i, 0 ≤ cash i) (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i)
    (hp : clears share face cash floor p) :
    injection share cash floor p ∈ maximizers
      (Preference.ofUtility fun z : I → ℝ => -(∑ i, z i))
      {z | implements share face cash floor z} := by
  rw [mem_maximizers_ofUtility]
  exact ⟨⟨fun _ => le_max_left _ _, p, realize share face cash floor bounds hp⟩,
    fun _ hz => neg_le_neg (lower share face cash floor hs rows he hp hz)⟩

/-- With outside creditors the minimum buys protection at every clearing outcome.
No fixed point or allocation witness needs to be supplied by the caller. -/
theorem minimum_capital (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    (he : ∀ i, 0 ≤ cash i) (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i) :
    ∃ p, clears share face cash floor p ∧
      safe share face cash floor (injection share cash floor p) ∧
      ∀ B : ℝ, (∑ i, injection share cash floor p i) ≤ B ↔
        ∃ z, safe share face cash floor z ∧ (∑ i, z i) ≤ B := by
  have hf (i : I) := (bounds i).1.trans (bounds i).2
  obtain ⟨p, _, hp, _, _⟩ := extremal share face cash floor hs hf (fun i => (bounds i).1)
  obtain ⟨fix, target⟩ := realize share face cash floor bounds hp
  have ok : safe share face cash floor (injection share cash floor p) := by
    refine ⟨fun _ => le_max_left _ _, fun q hq => ?_⟩
    rw [unique share face _ 0 hs outside hq fix]
    exact target
  refine ⟨p, hp, ok, fun B => ⟨fun h => ⟨_, ok, h⟩, ?_⟩⟩
  rintro ⟨z, hz, cost⟩
  obtain ⟨q, _, hq, _, _⟩ := extremal share face (cash + z) 0 hs hf (fun _ => le_rfl)
  exact (lower share face cash floor hs (fun j => (outside j).le) he hp
    (c := z) ⟨hz.1, q, hq, hz.2 q hq⟩).trans cost

/-- Strict outside shares also force the allocation of every minimum-cost plan.
Routing extra money through a debtor would lose some of it to outside creditors. -/
theorem unique_minimizer (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    (he : ∀ i, 0 ≤ cash i) (hp : clears share face cash floor p)
    (hc : implements share face cash floor c)
    (cost : ∑ i, c i ≤ ∑ i, injection share cash floor p i) :
    c = injection share cash floor p := by
  obtain ⟨nn, q, hq, target⟩ := hc
  have each := local_bound share face cash floor hs he hp nn hq target
  have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at bound
  have zero : excess p q = 0 := funext (no_recycling share outside (excess p q)
    (fun _ => le_max_left _ _) (by linarith))
  have le (i : I) : injection share cash floor p i ≤ c i := by
    simpa [zero, receipts] using each i
  have eq := le_antisymm (Finset.sum_le_sum (s := Finset.univ) fun i _ => le i) cost
  exact funext fun i =>
    ((Finset.sum_eq_sum_iff_of_le fun j _ => le j).mp eq i (Finset.mem_univ i)).symm

/-- Preventing all defaults requires only full-payment balance sheets. -/
theorem all_banks (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    (he : ∀ i, 0 ≤ cash i) (hf : ∀ i, 0 ≤ face i) (B : ℝ) :
    (∃ z, safe share face cash face z ∧ (∑ i, z i) ≤ B) ↔
      (∑ i, max 0 (face i - (cash i + receipts share face i))) ≤ B := by
  obtain ⟨p, hp, _, h⟩ := minimum_capital share face cash face hs outside he
    (fun i => ⟨hf i, le_rfl⟩)
  have eq : p = face := by
    funext i
    exact (congrFun hp.2 i).symm.trans (min_eq_left (le_max_left _ _))
  subst p
  exact (h B).symm

/-- Protect banks solvent under full contractual receipts. Banks already insolvent
at full receipts may default, but the loss must not spread to other banks. -/
def survivorFloor (i : I) :=
  if face i ≤ cash i + receipts share face i then face i else 0

/-- Exact containment budget. A bank directly impaired by the shock has no
payment floor, and never receives an injection under this minimizing plan. -/
theorem containment (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    (he : ∀ i, 0 ≤ cash i) (hf : ∀ i, 0 ≤ face i) :
    let g := survivorFloor share face cash
    ∃ p, clears share face cash g p ∧
      (∀ i, cash i + receipts share face i < face i → injection share cash g p i = 0) ∧
      ∀ B : ℝ, (∑ i, injection share cash g p i) ≤ B ↔
        ∃ z, safe share face cash g z ∧ (∑ i, z i) ≤ B := by
  intro g
  have bounds (i : I) : 0 ≤ g i ∧ g i ≤ face i := by
    unfold g survivorFloor
    split
    · exact ⟨hf i, le_rfl⟩
    · exact ⟨le_rfl, hf i⟩
  obtain ⟨p, hp, _, h⟩ := minimum_capital share face cash g hs outside he bounds
  refine ⟨p, hp, fun i hi => ?_, h⟩
  have hn : 0 ≤ receipts share p i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hs j i) (hp.1 j).1
  have zero : g i = 0 := ite_eq_right hi.not_ge
  rw [injection, zero, max_eq_left (sub_nonpos.mpr (add_nonneg (he i) hn))]

/-- For the shock in the clearing example, containment costs one, while protecting
both banks costs two. The first budget is entirely allocated to the creditor. -/
theorem two_bank_budget (B : ℝ) :
    let w := fun j i : Bool => if j && !i then (1 : ℝ) / 2 else 0
    let d := fun i : Bool => if i then (4 : ℝ) else 2
    let e := fun i : Bool => if i then (2 : ℝ) else 0
    let g := survivorFloor w d e
    ((∃ z, safe w d e g z ∧ (∑ i, z i) ≤ B) ↔ 1 ≤ B) ∧
    ((∃ z, safe w d e d z ∧ (∑ i, z i) ≤ B) ↔ 2 ≤ B) := by
  intro w d e g
  have hs (j i) : 0 ≤ w j i := by cases j <;> cases i <;> norm_num [w]
  have out (j) : ∑ i, w j i < 1 := by cases j <;> norm_num [w, Fintype.sum_bool]
  have he (i) : 0 ≤ e i := by cases i <;> norm_num [e]
  have hd (i) : 0 ≤ d i := by cases i <;> norm_num [d]
  obtain ⟨p, hp, _, h⟩ := containment w d e hs out he hd
  have fix : clears w d e g (fun _ => 2) := by
    refine ⟨fun i => ?_, funext fun i => ?_⟩
    · cases i <;> norm_num [d]
    · cases i <;> norm_num [g, survivorFloor, step, receipts, w, d, e, max_def, min_def]
  have eq := unique w d e g hs out hp fix
  subst p
  unfold g
  rw [← h, all_banks w d e hs out he hd]
  simp only [Fintype.sum_bool, injection, survivorFloor, receipts]
  norm_num [w, d, e, max_def]

/-- Without outside creditors the robust minimum can fail to exist. On the closed
cycle any positive budget suffices to rule out low-payment clearings, but zero fails. -/
theorem cycle_budget (B : ℝ) :
    let w := fun i j : Bool => if i = j then (0 : ℝ) else 1
    let d := fun _ : Bool => (1 : ℝ)
    (∃ z, safe w d 0 d z ∧ (∑ i, z i) ≤ B) ↔ 0 < B := by
  intro w d
  constructor
  · rintro ⟨z, ⟨nn, hz⟩, cost⟩
    by_contra! h
    have eq : ∑ i, z i = 0 := le_antisymm (cost.trans h) (Finset.sum_nonneg fun i _ => nn i)
    have zero : z = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn j).mp eq i (Finset.mem_univ i)
    rw [zero, add_zero] at hz
    have bad : (1 : ℝ) ≤ 0 := hz _ (closed_cycle 0 ⟨le_rfl, zero_le_one⟩) true
    exact one_pos.not_ge bad
  · intro h
    let z := fun i : Bool => if i then B else 0
    refine ⟨z, ⟨fun i => ?_, fun q hq i => ?_⟩, ?_⟩
    · cases i <;> simp [z, h.le]
    · have a := congrFun hq.2 true
      have b := congrFun hq.2 false
      simp [step, w, d, z, receipts] at a b
      change 1 ≤ q i
      cases i <;> grind
    · simp [z]


/-- Three banks in a chain. Each of the first two owes half its payments downstream. -/
def chain (j i : Fin 3) : ℝ := if j.val + 1 = i.val then 1 / 2 else 0

/-- Promised total payments of four, two and one respectively. -/
def debt (i : Fin 3) : ℝ := if i = 0 then 4 else if i = 1 then 2 else 1

/-- The first bank lends out of four cash units. In the stress state the loan is lost. -/
def stressed (L : ℝ) (i : Fin 3) : ℝ := if i = 0 then 4 - L else 0

/-- Without capital the shortfall is halved on each successive link. -/
theorem transmission {L : ℝ} (lo : 0 ≤ L) (hi : L ≤ 4) :
    clears chain debt (stressed L) 0
      (fun i => if i = 0 then 4 - L else if i = 1 then 2 - L / 2 else 1 - L / 4) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [debt] <;> constructor <;> linarith
  · funext i
    fin_cases i <;> norm_num [step, debt, stressed, receipts, Fin.sum_univ_succ, chain] <;>
      grind

/-- Lending L needs exactly L/2 in containment capital, including at zero lending. -/
theorem chain_budget {L : ℝ} (lo : 0 ≤ L) (hi : L ≤ 4) (B : ℝ) :
    (∃ z, safe chain debt (stressed L) (survivorFloor chain debt (stressed L)) z ∧
      (∑ i, z i) ≤ B) ↔ L / 2 ≤ B := by
  have hs (j i) : 0 ≤ chain j i := by unfold chain; split <;> norm_num
  have out (j) : ∑ i, chain j i < 1 := by
    fin_cases j <;> norm_num [Fin.sum_univ_succ, chain]
  have he (i) : 0 ≤ stressed L i := by unfold stressed; split <;> linarith
  have hd (i) : 0 ≤ debt i := by unfold debt; split_ifs <;> norm_num
  obtain ⟨p, hp, _, h⟩ := containment chain debt (stressed L) hs out he hd
  let y := fun i : Fin 3 => if i = 0 then 4 - L else debt i
  have fix : clears chain debt (stressed L) (survivorFloor chain debt (stressed L)) y := by
    constructor
    · intro i
      fin_cases i <;> norm_num [y, debt]
      constructor <;> linarith
    · funext i
      fin_cases i <;>
        norm_num [step, survivorFloor, receipts, Fin.sum_univ_succ, chain, debt, stressed, y]
      grind
  have eq := unique chain debt _ _ hs out hp fix
  subst p
  rw [← h]
  norm_num [Fin.sum_univ_succ, injection, survivorFloor, receipts, chain, debt, stressed, y]
  grind

/-- Largest loan compatible with a fixed emergency budget for the stressed chain. -/
theorem lending_limit {B : ℝ} (hb : 0 ≤ B) :
    IsGreatest {L : ℝ | L ∈ Set.Icc (0 : ℝ) 4 ∧
      ∃ z, safe chain debt (stressed L) (survivorFloor chain debt (stressed L)) z ∧
        (∑ i, z i) ≤ B} (min 4 (2 * B)) := by
  have lo : 0 ≤ min 4 (2 * B) := le_min (by norm_num) (by linarith)
  have hi := min_le_left (4 : ℝ) (2 * B)
  refine ⟨⟨⟨lo, hi⟩, (chain_budget lo hi B).mpr ?_⟩, ?_⟩
  · linarith [min_le_right (4 : ℝ) (2 * B)]
  · rintro L ⟨⟨h₀, h₁⟩, h⟩
    exact le_min h₁ (by linarith [(chain_budget h₀ h₁ B).mp h])

end MathEconLib.Examples.Choice.ContagionCapital
