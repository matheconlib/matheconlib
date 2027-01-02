/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import MathEconLibExamples.Choice.CommitmentCapital
public import MathEconLibExamples.Choice.ConflictRepair
public import MathEconLibExamples.Choice.PaymentLiquidity
public import MathEconLibExamples.Choice.ScenarioRegret
public import MathEconLibExamples.Choice.VerificationExpenditure

/-!
# One reserve for verification, repair, settlement and procurement

A firm selects a design before observing a shock. The design fixes the claims to verify,
the commitments eligible for waiver, the settlement schedule in each state and the bids.
Within a design, checks and waivers can be chosen independently. Both are paid up front.
After the shock the firm allocates the residual budget between account top-ups and purchases.
The schedule and purchases are distinct obligations. The new liquidity remains tied up
during procurement. Existing account cash cannot finance purchases.

All amounts are in whole units. A single state drives all contingent liabilities.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.SharedCapital

open CommitmentCapital VerificationExpenditure ConflictRepair PaymentLiquidity ScenarioRegret

/-- A compatible operating design. The evidence bundle is already available at no charge.
Hard feasibility and verifiability exclude designs which no amount of money can implement. -/
structure Design (R K I X P J S : Type*) where
  claim : R → K
  needs : R → Finset K
  rank : R → ℕ
  catalogue : Finset R
  goals : Finset K
  price : R → ℕ
  cache : Finset R
  available : cache ⊆ catalogue
  backed : supported claim needs rank cache
  verifiable : (plans claim needs rank catalogue goals).Nonempty
  hard : X → Prop
  keep : X → I → Prop
  terms : Finset I
  waiver : I → ℕ
  possible : ∃ x, hard x
  cash : P → ℕ
  batch : S → List (Payment P)
  purchase : J → S → ℕ

variable {R K I X P J S : Type*} [DecidableEq R]
  (d : Design R K I X P J S)

/-- New evidence purchases and waivers made before the state is known. -/
def ready (fresh : Finset R) (r : Finset I) :=
  Disjoint fresh d.cache ∧
  fresh ∪ d.cache ∈ plans d.claim d.needs d.rank d.catalogue d.goals ∧
  repairs d.hard d.keep d.terms r

/-- The up-front bill counts shared checks just once. -/
def fixedBill (fresh : Finset R) (r : Finset I) :=
  (∑ i ∈ fresh, d.price i) + ∑ i ∈ r, d.waiver i

/-- There is a least up-front bill and one pair of purchases attaining it. -/
theorem least_fixed : ∃ v : ℕ, IsLeast
    {b | ∃ f r, ready d f r ∧ fixedBill d f r = b} v := by
  obtain ⟨p, hp⟩ := attained d.claim d.needs d.rank d.price d.cache d.verifiable
  have checks := budget_iff d.claim d.needs d.rank d.price d.cache d.available d.backed hp
  obtain ⟨f, hf, hv, hb⟩ := (checks _).mp le_rfl
  obtain ⟨r, hr, repair⟩ := minimum d.hard d.keep d.terms d.waiver d.possible
  refine ⟨fixedBill d f r, ⟨f, r, ⟨hf, hv, hr⟩, rfl⟩, ?_⟩
  rintro _ ⟨g, t, ⟨hg, hvalid, ht⟩, rfl⟩
  exact Nat.add_le_add (hb.trans ((checks _).mpr ⟨g, hg, hvalid, le_rfl⟩))
    ((repair _).mpr ⟨t, ht, le_rfl⟩)

/-- Minimum up-front expenditure. -/
noncomputable def upfront := (least_fixed d).choose

variable [DecidableEq P] [Fintype P] [Fintype J]

/-- Remaining demands in a common state. -/
def contingent (s : S) := funding d.cash (d.batch s) + ∑ j, d.purchase j s

/-- Capital demand for one design in one state. -/
noncomputable def demand (s : S) := upfront d + contingent d s

/-- The two up-front decisions precede the shock. Only the allocation of top-ups
can respond to it. Procurement must be paid out of the very same budget. -/
def fundable (states : Finset S) (b : ℕ) :=
  ∃ f r, ready d f r ∧ ∀ s ∈ states, ∃ extra : P → ℕ,
    (∀ i, payable i (d.batch s) (d.cash i + extra i)) ∧
    fixedBill d f r + (∑ i, extra i) + (∑ j, d.purchase j s) ≤ b

/-- Pointwise affordability suffices because one minimizing pair works across states. -/
theorem fundable_iff (states : Finset S) (b : ℕ) :
    fundable d states b ↔ ∀ s ∈ states, demand d s ≤ b := by
  have least : IsLeast {c | ∃ f r, ready d f r ∧ fixedBill d f r = c} (upfront d) :=
    (least_fixed d).choose_spec
  constructor
  · rintro ⟨f, r, hr, h⟩ s hs
    obtain ⟨e, he, hcost⟩ := h s hs
    have h₁ : upfront d ≤ fixedBill d f r := least.2 ⟨f, r, hr, rfl⟩
    have h₂ := (funding_le_iff d.cash (d.batch s) (∑ i, e i)).mpr ⟨e, le_rfl, he⟩
    unfold demand contingent
    omega
  · intro h
    obtain ⟨f, r, hr, he⟩ := least.1
    refine ⟨f, r, hr, fun s hs => ?_⟩
    obtain ⟨e, hb, paid⟩ := (funding_le_iff d.cash (d.batch s) _).mp le_rfl
    have hh := h s hs
    unfold demand contingent at hh
    exact ⟨e, paid, by omega⟩

variable {A : Type*} (design : A → Design R K I X P J S)
  {menu : Finset A} {states : Finset S} (hm : menu.Nonempty) (hs : states.Nonempty)

/-- The settlement desk is one additional cost component beside procurement lines. -/
def desk : Option J → S → ℤ
  | none, s => Int.ofNat (funding d.cash (d.batch s))
  | some j, s => Int.ofNat (d.purchase j s)

omit [DecidableEq R] in
theorem desk_sum (s : S) : ∑ j, desk d j s = (contingent d s : ℤ) := by
  rw [Fintype.sum_option]
  change (funding d.cash (d.batch s) : ℤ) + (∑ j, (d.purchase j s : ℤ)) = _
  rw [contingent, Nat.cast_add, Nat.cast_sum]

/-- A common shock is used for the entire reserve. The up-front amount is spent once. -/
theorem pooled (b : ℕ) :
    fundable d states b ↔
      (upfront d : ℤ) + joint hs (fun _ : Unit => desk d) () ≤ b := by
  rw [fundable_iff, joint]
  obtain ⟨s, hs', peak⟩ := Finset.exists_mem_eq_sup' hs (fun t => ∑ j, desk d j t)
  constructor
  · intro h
    have hh := h s hs'
    unfold demand at hh
    rw [peak, desk_sum]
    omega
  · intro h t ht
    have le := Finset.le_sup' (fun u => ∑ j, desk d j u) ht
    rw [desk_sum] at le
    unfold demand
    omega

/-- Separate ring-fenced reserves are exact precisely when settlement and every
procurement line have a common worst state. -/
theorem ring_fence_exact :
    (upfront d : ℤ) + separate hs (fun _ : Unit => desk d) () =
      (upfront d : ℤ) + joint hs (fun _ : Unit => desk d) () ↔
      ∃ s ∈ states, ∀ j, desk d j s = states.sup' hs (desk d j) := by
  rw [add_right_inj]
  exact ScenarioRegret.exact_iff hs (fun _ : Unit => desk d) ()

/-- The exact capital threshold, optimized over compatible designs. -/
theorem shared_budget (b : ℕ) :
    committed hm hs (fun a => demand (design a)) ≤ b ↔
      ∃ a ∈ menu, fundable (design a) states b := by
  simp only [committed_le_iff, fundable_iff]

/-- A perfect forecast can change all decisions, including the design and the
up-front purchases. The break-even fee is paid out of the original capital. -/
theorem forecast_fee :
    let c := committed hm hs (fun a => demand (design a))
    IsGreatest {fee : ℕ | fee ≤ c ∧ ∀ s ∈ states, ∃ a ∈ menu,
      fundable (design a) {s} (c - fee)}
      (c - informed hm hs (fun a => demand (design a))) := by
  intro c
  have h := CommitmentCapital.greatest_fee hm hs (fun a => demand (design a))
  constructor
  · refine ⟨Nat.sub_le _ _, fun s hstate => ?_⟩
    obtain ⟨a, ha, hh⟩ := h.1 s hstate
    refine ⟨a, ha, (fundable_iff ..).mpr ?_⟩
    intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    unfold c
    omega
  · rintro fee ⟨le, hl⟩
    apply h.2
    intro s hstate
    obtain ⟨a, ha, hf⟩ := hl s hstate
    have hh := (fundable_iff ..).mp hf s (Finset.mem_singleton_self _)
    exact ⟨a, ha, by unfold c at *; omega⟩

end MathEconLib.Examples.Choice.SharedCapital
