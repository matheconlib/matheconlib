/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
# Optimal expenditure on reusable verification

An auditor chooses checks to substantiate a set of claims. Several checks can establish
the same claim. Each selected check is paid for once, including a check shared by multiple
claims. Every prerequisite must have a strictly earlier witness. Reuse is free after
acquiring a bundle of still valid checks that internally supports its own prerequisites.

Adapted from the ranked evidence ledger in Svyable/proofbot at
36a18d5ff305ff1d5eb2e8368eb895921a57be25, verification/proofbot/Slice.lean.
The auditor takes the local implications and the continued validity of evidence as inputs.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.VerificationExpenditure

open MathEconLib.Preferences MathEconLib.Choice

variable {R K : Type*} (claim : R → K) (needs : R → Finset K) (rank : R → ℕ)

/-- A check cannot serve as its own justification. -/
def supported (p : Finset R) : Prop :=
  ∀ r ∈ p, ∀ k ∈ needs r, ∃ u ∈ p, claim u = k ∧ rank u < rank r

/-- The menu restricts checks to the available catalogue and covers all requested claims. -/
def plans (catalogue : Finset R) (goals : Finset K) : Set (Finset R) :=
  {p | p ⊆ catalogue ∧ supported claim needs rank p ∧ ∀ k ∈ goals, ∃ r ∈ p, claim r = k}

variable {catalogue : Finset R} {goals : Finset K}

/-- Only selected checks require a valid local justification. -/
theorem sound {p : Finset R} (hp : p ∈ plans claim needs rank catalogue goals)
    (trueOf : K → Prop) (step : ∀ r ∈ p, (∀ k ∈ needs r, trueOf k) → trueOf (claim r)) :
    ∀ k ∈ goals, trueOf k := by
  have proved (n : ℕ) : ∀ r ∈ p, rank r < n → trueOf (claim r) := by
    induction n with
    | zero => intro r _ h; omega
    | succ n ih =>
      intro r hr h
      apply step r hr
      intro k hk
      obtain ⟨u, hu, rfl, lt⟩ := hp.2.1 r hr k hk
      exact ih u hu (by omega)
  intro k hk
  obtain ⟨r, hr, rfl⟩ := hp.2.2 k hk
  exact proved (rank r + 1) r hr (by omega)

variable [DecidableEq R] (price : R → ℕ) (cache : Finset R)

/-- The bill for new checks after crediting all reused evidence. -/
def bill (p : Finset R) := ∑ r ∈ p \ cache, price r

/-- A plan and a supported bundle can be used together without changing the bill. -/
theorem extend {p : Finset R} (hp : p ∈ plans claim needs rank catalogue goals)
    (sub : cache ⊆ catalogue) (ok : supported claim needs rank cache) :
    p ∪ cache ∈ plans claim needs rank catalogue goals ∧
      bill price cache (p ∪ cache) = bill price cache p := by
  refine ⟨⟨Finset.union_subset hp.1 sub, ?_, ?_⟩, by rw [bill, Finset.union_sdiff_right, bill]⟩
  · intro r hr k hk
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨u, hu, e, lt⟩ := hp.2.1 r h k hk
      exact ⟨u, Finset.mem_union_left _ hu, e, lt⟩
    · obtain ⟨u, hu, e, lt⟩ := ok r h k hk
      exact ⟨u, Finset.mem_union_right _ hu, e, lt⟩
  · intro k hk
    obtain ⟨r, hr, e⟩ := hp.2.2 k hk
    exact ⟨r, Finset.mem_union_left _ hr, e⟩

/-- Choose among all complete plans using the residual expenditure. -/
def optimal (catalogue : Finset R) (goals : Finset K) :=
  maximizers (Preference.ofUtility fun p => -Int.ofNat (bill price cache p))
    (plans claim needs rank catalogue goals)

theorem optimal_iff {p : Finset R} :
    p ∈ optimal claim needs rank price cache catalogue goals ↔
      p ∈ plans claim needs rank catalogue goals ∧
      ∀ t ∈ plans claim needs rank catalogue goals, bill price cache p ≤ bill price cache t := by
  unfold optimal
  rw [mem_maximizers_ofUtility]
  constructor
  · rintro ⟨hp, best⟩
    exact ⟨hp, fun t ht => Int.ofNat_le.mp (Int.neg_le_neg_iff.mp (best ht))⟩
  · rintro ⟨hp, best⟩
    exact ⟨hp, fun t ht => Int.neg_le_neg (Int.ofNat_le.mpr (best t ht))⟩

/-- A feasible catalogue admits an optimal plan including all ties in the choice set. -/
theorem attained (ne : (plans claim needs rank catalogue goals).Nonempty) :
    (optimal claim needs rank price cache catalogue goals).Nonempty := by
  classical
  let menu := catalogue.powerset.filter (· ∈ plans claim needs rank catalogue goals)
  have mem (p) : p ∈ menu ↔ p ∈ plans claim needs rank catalogue goals := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  obtain ⟨t, ht⟩ := ne
  obtain ⟨p, hp, best⟩ := menu.exists_min_image (bill price cache) ⟨t, (mem t).mpr ht⟩
  exact ⟨p, (optimal_iff ..).mpr ⟨(mem p).mp hp, fun q hq => best q ((mem q).mpr hq)⟩⟩

/-- Exact spending threshold for buying only the missing checks. -/
theorem budget_iff (sub : cache ⊆ catalogue) (ok : supported claim needs rank cache)
    {p : Finset R} (hp : p ∈ optimal claim needs rank price cache catalogue goals) (b : ℕ) :
    bill price cache p ≤ b ↔ ∃ fresh : Finset R, Disjoint fresh cache ∧
      fresh ∪ cache ∈ plans claim needs rank catalogue goals ∧ (∑ r ∈ fresh, price r) ≤ b := by
  obtain ⟨valid, best⟩ := (optimal_iff ..).mp hp
  constructor
  · intro h
    refine ⟨p \ cache, Finset.sdiff_disjoint, ?_, h⟩
    rw [Finset.sdiff_union_self_eq_union]
    exact (extend claim needs rank price cache valid sub ok).1
  · rintro ⟨fresh, _, h, hb⟩
    have le := best _ h
    rw [bill, bill, Finset.union_sdiff_right] at le
    exact le.trans ((Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans hb)

/-- The gross cost splits into new spending and the value reused in that particular plan. -/
theorem split_bill (p : Finset R) :
    bill price cache p + (∑ r ∈ p ∩ cache, price r) = bill price ∅ p := by
  have h := Finset.sum_sdiff (f := price) (Finset.inter_subset_left (s₁ := p) (s₂ := cache))
  simpa [bill, Finset.sdiff_inter_self_left] using h

/-- The largest affordable acquisition fee equals the reused value in the new plan
less its gross cost premium over the original optimum. A costly switch consumes savings. -/
theorem fee_iff {p q : Finset R}
    (hp : p ∈ optimal claim needs rank price ∅ catalogue goals)
    (hq : q ∈ optimal claim needs rank price cache catalogue goals) (fee : ℕ) :
    fee + bill price cache q ≤ bill price ∅ p ↔
      fee + (bill price ∅ q - bill price ∅ p) ≤ ∑ r ∈ q ∩ cache, price r := by
  have h := ((optimal_iff ..).mp hp).2 q ((optimal_iff ..).mp hq).1
  have := split_bill price cache q
  omega

/-- A strict gain over retaining the old plan occurs exactly when the extra reuse
covers more than the gross cost premium of switching. -/
theorem switch_iff {p q : Finset R}
    (hp : p ∈ optimal claim needs rank price ∅ catalogue goals)
    (hq : q ∈ optimal claim needs rank price cache catalogue goals) :
    bill price cache q < bill price cache p ↔
      (∑ r ∈ p ∩ cache, price r) + (bill price ∅ q - bill price ∅ p) <
        ∑ r ∈ q ∩ cache, price r := by
  have h := ((optimal_iff ..).mp hp).2 q ((optimal_iff ..).mp hq).1
  have h₁ := split_bill price cache p
  have h₂ := split_bill price cache q
  omega

/-- Break-even acquisition price against all alternative verification plans.
Buying the bundle and then paying for fresh checks must fit the original optimum. -/
theorem greatest_fee (sub : cache ⊆ catalogue) (ok : supported claim needs rank cache)
    {p q : Finset R} (hp : p ∈ optimal claim needs rank price ∅ catalogue goals)
    (hq : q ∈ optimal claim needs rank price cache catalogue goals) :
    IsGreatest {fee : ℕ | ∃ fresh : Finset R, Disjoint fresh cache ∧
      fresh ∪ cache ∈ plans claim needs rank catalogue goals ∧
      fee + (∑ r ∈ fresh, price r) ≤ bill price ∅ p}
      ((∑ r ∈ q ∩ cache, price r) - (bill price ∅ q - bill price ∅ p)) := by
  have le := ((optimal_iff ..).mp hq).2 p ((optimal_iff ..).mp hp).1
  have h₁ := split_bill price cache p
  have h₂ := split_bill price cache q
  have gross := ((optimal_iff ..).mp hp).2 q ((optimal_iff ..).mp hq).1
  have budget := budget_iff claim needs rank price cache sub ok hq (bill price cache q)
  constructor
  · obtain ⟨fresh, hd, hv, hb⟩ := budget.mp le_rfl
    exact ⟨fresh, hd, hv, by omega⟩
  · rintro fee ⟨fresh, hd, hv, hb⟩
    have := (budget_iff claim needs rank price cache sub ok hq (∑ r ∈ fresh, price r)).mpr
      ⟨fresh, hd, hv, le_rfl⟩
    omega

end MathEconLib.Examples.Choice.VerificationExpenditure
