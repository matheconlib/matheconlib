/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Liquidity for sequential settlement

An operator chooses the order of an indivisible batch of payments in one currency.
External funding arrives once, before execution. There is no overdraft and receipts
are immediately reusable after each debit. Even a self-transfer requires prefunding.
Simultaneous netting is a separate benchmark with no intermediate balance constraints.

Adapted from the clearing model at
https://github.com/Svyable/space-economy/blob/ffc9e5531d5f8bed21edf29f4d583bcb817ee451/verification/capacity/Exposure.lean
with a finite population and an optimality proof across all permutations of a closed walk.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.PaymentLiquidity

open MathEconLib.Preferences MathEconLib.Choice

/-- Payments in one settlement unit, in execution order. -/
abbrev Payment (ι : Type*) := ι × ι × Nat

variable {ι : Type*} [DecidableEq ι]

/-- Amount charged or credited to the indicated party. -/
def atParty (i j : ι) (q : Nat) := if i = j then q else 0

/-- Net debit after simultaneous clearing. -/
def due (i : ι) : List (Payment ι) → Int
  | [] => 0
  | (a, b, q) :: xs => (atParty i a q : Int) - atParty i b q + due i xs

/-- Minimum opening cash if receipts can be reused only after each transfer. -/
def serial (i : ι) : List (Payment ι) → Nat
  | [] => 0
  | (a, b, q) :: xs => atParty i a q + (serial i xs - atParty i b q)

/-- Every debit is covered before its corresponding credit. -/
def payable (i : ι) : List (Payment ι) → Nat → Prop
  | [], _ => True
  | (a, b, q) :: xs, cash => atParty i a q ≤ cash ∧
      payable i xs (cash - atParty i a q + atParty i b q)

/-- External funding threshold at an individual account. -/
theorem serial_iff (i : ι) (xs : List (Payment ι)) (cash extra : Nat) :
    payable i xs (cash + extra) ↔ serial i xs - cash ≤ extra := by
  induction xs generalizing cash extra with
  | nil => simp [payable, serial]
  | cons x xs ih =>
    obtain ⟨a, b, q⟩ := x
    rw [payable, serial, ih]
    omega

/-- Simultaneous settlement only requires the final balance to be nonnegative. -/
theorem simultaneous_iff (i : ι) (xs : List (Payment ι)) (cash extra : Nat) :
    due i xs ≤ (cash : Int) + extra ↔ (due i xs).toNat - cash ≤ extra := by omega

/-- Gross settlement requires at least the net debit. -/
theorem net_le_serial (i : ι) (xs : List (Payment ι)) : (due i xs).toNat ≤ serial i xs := by
  induction xs with
  | nil => simp [due, serial]
  | cons x xs ih =>
    obtain ⟨a, b, q⟩ := x
    rw [due, serial]
    omega

/-- Send q along a path through the intermediate parties, then to the endpoint. -/
def route (q : Nat) (finish : ι) : ι → List ι → List (Payment ι)
  | a, [] => [(a, finish, q)]
  | a, b :: bs => (a, b, q) :: route q finish b bs

/-- Intermediate transfers telescope. -/
theorem route_due (q : Nat) (i finish start : ι) (via : List ι) :
    due i (route q finish start via) =
      (atParty i start q : Int) - atParty i finish q := by
  induction via generalizing start with
  | nil => simp [route, due]
  | cons a via ih =>
    rw [route, due, ih]
    omega

/-- In path order the same cash is reused, even if a party occurs repeatedly. -/
theorem route_serial (q : Nat) (i finish start : ι) (via : List ι) :
    serial i (route q finish start via) = atParty i start q := by
  induction via generalizing start with
  | nil => simp [route, serial]
  | cons a via ih =>
    rw [route, serial, ih]
    omega

/-- A closed walk has zero net debt at every account. -/
theorem cycle_gap (q : Nat) (i start : ι) (via : List ι) :
    due i (route q start start via) = 0 ∧
    serial i (route q start start via) = atParty i start q := by
  simp [route_due, route_serial]

variable [Fintype ι]

/-- Aggregate top-up required under the supplied execution order. -/
def funding (cash : ι → ℕ) (xs : List (Payment ι)) :=
  ∑ i, (serial i xs - cash i)

/-- The account thresholds are jointly attainable under precisely this budget condition. -/
theorem funding_le_iff (cash : ι → ℕ) (xs : List (Payment ι)) (budget : ℕ) :
    funding cash xs ≤ budget ↔
      ∃ extra : ι → ℕ, (∑ i, extra i) ≤ budget ∧ ∀ i, payable i xs (cash i + extra i) := by
  constructor
  · exact fun h => ⟨fun i => serial i xs - cash i, h, fun i => (serial_iff ..).mpr le_rfl⟩
  · rintro ⟨extra, h, ok⟩
    exact le_trans (Finset.sum_le_sum fun i _ => (serial_iff ..).mp (ok i)) h

/-- Traversing the walk funds just its first payer. -/
theorem funding_route (cash : ι → ℕ) (q : ℕ) (start finish : ι) (via : List ι) :
    funding cash (route q finish start via) = q - cash start := by
  unfold funding
  simp only [route_serial]
  rw [Finset.sum_eq_single start]
  · simp [atParty]
  · intro i _ hi
    simp [atParty, hi]
  · simp

/-- With empty accounts no permutation can avoid prefunding its first transfer. -/
theorem first_payment_bound (q : ℕ) (start finish : ι) (via : List ι)
    {xs : List (Payment ι)} (h : xs.Perm (route q finish start via)) :
    q ≤ funding (fun _ => 0) xs := by
  have amount (a : ι) (vs : List ι) (e : Payment ι) (he : e ∈ route q finish a vs) :
      e.2.2 = q := by
    induction vs generalizing a with
    | nil => simp [route] at he; subst e; rfl
    | cons b bs ih =>
      rw [route, List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact ih b he
  cases xs with
  | nil =>
    have := h.symm.eq_nil
    cases via <;> simp [route] at this
  | cons e es =>
    obtain ⟨a, b, v⟩ := e
    have hv : v = q := amount start via _ (h.mem_iff.mp List.mem_cons_self)
    subst v
    unfold funding
    apply le_trans _ (Finset.single_le_sum (f := fun i => serial i ((a, b, q) :: es) - 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    simp [serial, atParty]

/-- A closed walk attains minimum gross funding q despite zero net funding. -/
theorem cycle_optimal (q : ℕ) (start : ι) (via : List ι) :
    let xs := route q start start via
    (∀ i, due i xs = 0) ∧ funding (fun _ => 0) xs = q ∧
      xs ∈ maximizers (Preference.ofUtility fun ys => -(funding (fun _ => 0) ys : ℤ))
        {ys | ys.Perm xs} := by
  intro xs
  refine ⟨fun i => (cycle_gap q i start via).1, funding_route _ _ _ _ _, ?_⟩
  rw [mem_maximizers_ofUtility]
  refine ⟨List.Perm.refl _, fun ys hy => ?_⟩
  change -(funding (fun _ => 0) ys : ℤ) ≤ -(funding (fun _ => 0) xs : ℤ)
  have := first_payment_bound q start start via (xs := ys) hy
  unfold xs
  rw [funding_route]
  omega

end MathEconLib.Examples.Choice.PaymentLiquidity
