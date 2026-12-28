/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ReversibleProtection

/-!
# Liquidity for reversible protection

Pay the contract fee upfront. Fund initial investment, then later orders and
release penalties before recoveries settle. Cash is measured in present units
with no interim inflows. A shared transfer facility admits specified origins
and has a limited number of dispatch slots per revision.

The economic benchmark is the unrestricted irreversible optimum. The full
premium refers to the unrestricted reversal right. A restricted facility can
make that premium unattainable at any opening balance.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience.ReversibleProtection

open Finset ProtectionTiming

/-- Each transferred preparation occupies one slot regardless of size. -/
structure Facility (ι Ω : Type*) where
  /-- Origins with physical access to the shared pool. -/
  access : Ω → Finset ι
  /-- Number of preparations that can be dispatched. -/
  slots : Ω → ℕ

/-- Preparations, investment schedule and recovery instructions. -/
abbrev Policy (ι Ω : Type*) := Finset ι × Schedule ι Ω × Route ι Ω

variable {ι Ω R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
  [DecidableEq S] (p : ReversibleProtection ι Ω R) (s : Ω → S) (d : ℕ)
  (c : Facility ι Ω)

/-- Full physical access with one slot per possible source. -/
def unrestricted (ι Ω : Type*) [Fintype ι] : Facility ι Ω :=
  ⟨fun _ => univ, fun _ => Fintype.card ι⟩

/-- Physical constraints must hold even in indistinguishable revisions. -/
def dispatch (c : Facility ι Ω) (r : Route ι Ω) : Prop :=
  ∀ w, (r w).2 ⊆ c.access w ∧ (r w).2.card ≤ c.slots w

/-- Check dispatch eligibility across the finite set of revisions. -/
instance (r : Route ι Ω) : Decidable (dispatch c r) := by unfold dispatch; infer_instance

/-- Compare complete policies while enumerating their finite union. -/
local instance : DecidableEq (Policy ι Ω) := instDecidableEqProd

/-- Implementable policies from the staged model with the dispatch filter. -/
def choices : Finset (Policy ι Ω) :=
  univ.biUnion fun a => ((p.plan.afterPrep a).policies s d).biUnion fun x =>
    ((routes s a x).filter (dispatch c)).image fun r => (a, x, r)

theorem mem_choices (y : Policy ι Ω) :
    y ∈ p.choices s d c ↔ y.2.1 ∈ (p.plan.afterPrep y.1).policies s d ∧
      y.2.2 ∈ routes s y.1 y.2.1 ∧ dispatch c y.2.2 := by
  obtain ⟨a, ⟨b, f⟩, r⟩ := y
  simp [choices, and_assoc, Prod.mk.injEq]

theorem choices_nonempty : (p.choices s d c).Nonempty := by
  obtain ⟨x, hx⟩ := (p.plan.afterPrep ∅).policies_nonempty s d
  exact ⟨(∅, x, fun _ => (∅, ∅)), (p.mem_choices s d c _).mpr
    ⟨hx, writeOff_mem s ∅ x, fun _ => ⟨empty_subset _, Nat.zero_le _⟩⟩⟩

variable [AddCommGroup R] [LinearOrder R] [Mul R] [Nonempty Ω]

/-- Worst settled expenditure excluding the premium. -/
def settled (y : Policy ι Ω) : R :=
  univ.sup' univ_nonempty fun w =>
    p.gross y.1 y.2.1 w - p.credit y.1 y.2.1 y.2.2 w

/-- Peak cumulative expenditure excluding the fee, including the instant
before credits clear. Penalties already enter settled expenditure via credit. -/
def peak (y : Policy ι Ω) : R :=
  let initial := (∑ i ∈ y.1, p.plan.fee i) + ∑ i ∈ y.2.1.1, p.plan.base.initial i
  let pending := univ.sup' univ_nonempty fun w =>
    p.gross y.1 y.2.1 w + (∑ i ∈ (y.2.2 w).1, p.penalty w i) +
      ∑ i ∈ (y.2.2 w).2, p.penalty w i
  max (max 0 initial) (max pending (p.settled y))

/-- Largest signed fee compatible with the fixed economic benchmark and cash.
A negative result means that a subsidy is needed even at a zero quoted price. -/
def cashPremium (cash : R) : R :=
  (p.choices s d c).sup' (p.choices_nonempty s d c) fun y =>
    min (p.sunk s d - p.settled y) (cash - p.peak y)

/-- All unrestricted economic optima surviving the physical constraints. -/
def targets : Finset (Policy ι Ω) :=
  (p.choices s d c).filter fun y => p.settled y = p.reversible s d

/-- Minimum opening balance at the full price. -/
def liquidity (h : (p.targets s d c).Nonempty) : R :=
  (p.targets s d c).inf' h p.peak + p.premium s d

theorem reversible_le_settled {y : Policy ι Ω} (hy : y ∈ p.choices s d c) :
    p.reversible s d ≤ p.settled y := by
  obtain ⟨hx, hr, _⟩ := (p.mem_choices s d c y).mp hy
  exact (p.reversible_le_iff s d _).mpr
    ⟨_, _, hx, _, hr, fun w => le_sup' (fun v => p.gross y.1 y.2.1 v -
      p.credit y.1 y.2.1 y.2.2 v) (mem_univ w)⟩

theorem unrestricted_nonempty : (p.targets s d (unrestricted ι Ω)).Nonempty := by
  obtain ⟨a, x, hx, r, hr, hb⟩ := (p.reversible_le_iff s d _).mp le_rfl
  have hy : (a, x, r) ∈ p.choices s d (unrestricted ι Ω) :=
    (p.mem_choices _ _ _ _).mpr ⟨hx, hr, fun _ => ⟨subset_univ _, card_le_univ _⟩⟩
  exact ⟨_, mem_filter.mpr ⟨hy, le_antisymm (sup'_le _ _ fun w _ => hb w)
    (p.reversible_le_settled _ _ _ hy)⟩⟩

variable [AddLeftMono R]

/-- Economic and interim affordability must hold for the same policy. -/
theorem cashPremium_iff (cash fee : R) :
    fee ≤ p.cashPremium s d c cash ↔ ∃ y ∈ p.choices s d c,
      p.settled y + fee ≤ p.sunk s d ∧ p.peak y + fee ≤ cash := by
  simp only [cashPremium, le_sup'_iff, le_min_iff, le_sub_iff_add_le']

/-- Extra cash can never raise the quoted fee above the unrestricted value. -/
theorem cashPremium_le (cash : R) : p.cashPremium s d c cash ≤ p.premium s d := by
  obtain ⟨y, hy, he, _⟩ := (p.cashPremium_iff s d c cash _).mp le_rfl
  exact le_sub_iff_add_le'.mpr
    ((add_le_add_left (p.reversible_le_settled s d c hy) _).trans he)

/-- Full value is realized exactly when some surviving economic optimum
can be financed at every date, including payment of the full premium. -/
theorem full_iff (cash : R) :
    p.cashPremium s d c cash = p.premium s d ↔
      ∃ y ∈ p.targets s d c, p.peak y + p.premium s d ≤ cash := by
  rw [le_antisymm_iff, and_iff_right (p.cashPremium_le s d c cash), cashPremium_iff]
  constructor
  · rintro ⟨y, hy, he, hb⟩
    have hu : p.settled y ≤ p.reversible s d := by
      rw [← le_sub_iff_add_le, premium, sub_sub_cancel] at he
      exact he
    exact ⟨y, mem_filter.mpr ⟨hy, le_antisymm hu (p.reversible_le_settled s d c hy)⟩, hb⟩
  · rintro ⟨y, hy, hb⟩
    obtain ⟨hm, he⟩ := mem_filter.mp hy
    exact ⟨y, hm, by rw [he, premium, add_comm, sub_add_cancel], hb⟩

/-- Physical impossibility is exactly failure at every opening balance. -/
theorem no_cash_suffices_iff :
    (∀ cash, p.cashPremium s d c cash < p.premium s d) ↔ p.targets s d c = ∅ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hn
    exact (h (p.peak y + p.premium s d)).ne ((p.full_iff s d c _).mpr ⟨y, hy, le_rfl⟩)
  · intro h cash
    apply lt_of_le_of_ne (p.cashPremium_le s d c cash)
    intro he
    obtain ⟨y, hy, _⟩ := (p.full_iff s d c cash).mp he
    exact notMem_empty y (h ▸ hy)

variable (h : (p.targets s d c).Nonempty)

/-- Exact opening balance. If several policies attain the same economic
value, choose the one with the least peak funding requirement. -/
theorem liquidity_iff (cash : R) :
    p.liquidity s d c h ≤ cash ↔ p.cashPremium s d c cash = p.premium s d := by
  rw [full_iff, liquidity, ← le_sub_iff_add_le, inf'_le_iff]
  simp only [le_sub_iff_add_le]

/-- The least nonnegative interest-free bridge given the planner's own cash. -/
def bridge (own : R) (ht : (p.targets s d c).Nonempty) : R :=
  max 0 (p.liquidity s d c ht - own)

theorem bridge_iff (own loan : R) :
    p.bridge s d c own h ≤ loan ↔
      0 ≤ loan ∧ p.cashPremium s d c (own + loan) = p.premium s d := by
  rw [bridge, max_le_iff, sub_le_iff_le_add, add_comm loan, liquidity_iff]

/-- At the full fee, the planner must be able to finance at least the
irreversible benchmark. Recoveries can require additional interim funding. -/
theorem sunk_le_liquidity : p.sunk s d ≤ p.liquidity s d c h := by
  obtain ⟨y, hy, hb⟩ := (p.full_iff s d c _).mp ((p.liquidity_iff s d c h _).mp le_rfl)
  have he := (mem_filter.mp hy).2
  have hle : p.settled y ≤ p.peak y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hu := (add_le_add_left hle _).trans hb
  rwa [he, premium, add_comm, sub_add_cancel] at hu

/-- If the right is already owned, only the least peak among optimal policies
is needed. A separately paid contract fee increases that threshold one for one. -/
theorem optimal_funding_iff (fee cash : R) :
    p.liquidity s d c h - p.premium s d + fee ≤ cash ↔
      ∃ y ∈ p.targets s d c, p.peak y + fee ≤ cash := by
  rw [liquidity, add_sub_cancel_right, ← le_sub_iff_add_le, inf'_le_iff]
  simp only [le_sub_iff_add_le]

/-- Financing above the irreversible benchmark is exactly the smallest
gap between peak and settled spending among the surviving optima. -/
theorem bridge_at_sunk :
    p.bridge s d c (p.sunk s d) h =
      (p.targets s d c).inf' h (fun y => p.peak y - p.settled y) := by
  apply eq_of_forall_ge_iff
  intro b
  rw [bridge, max_eq_right (sub_nonneg.mpr (p.sunk_le_liquidity s d c h)),
    sub_le_iff_le_add, liquidity_iff, full_iff, inf'_le_iff]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [sub_le_iff_le_add, (mem_filter.mp hy).2, premium,
    ← le_sub_iff_add_le, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right]

end MathEconLib.ComparativeStatics.IndustrialResilience.ReversibleProtection
