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
# Minimum expenditure on waiving incompatible commitments

A planner pays once per waived requirement. A design must still meet all hard constraints.
For placement, designs are legal layouts and requirements are preferred precedence arcs.
A conflict is a set of arcs no legal layout can retain simultaneously. Even an incomplete
list gives a lower bound when each conflict receives a charge and the charges incident
to any one arc together fit its waiver price.

The conflict interpretation comes from `Center.conflict_spec` in
Svyable/Macro-Placement-2026-Contest
at 6e42b1bbf72d50a105a5711d048b5e23fa93c453, verification/placement/Center.lean.
-/

@[expose] public section

namespace MathEconLib.Examples.Choice.ConflictRepair

open MathEconLib.Preferences MathEconLib.Choice

variable {I X : Type*} (hard : X → Prop) (keep : X → I → Prop) (terms : Finset I)

/-- A waiver permits a violation but does not require one. -/
def repairs (r : Finset I) : Prop :=
  r ⊆ terms ∧ ∃ x, hard x ∧ ∀ i ∈ terms, i ∉ r → keep x i

/-- Every listed conflict must belong to the contract and exclude all hard-feasible designs. -/
def valid (c : Finset I) : Prop :=
  c ⊆ terms ∧ ¬ ∃ x, hard x ∧ ∀ i ∈ c, keep x i

/-- Every feasible repair hits each certified conflict. -/
theorem hits {c r : Finset I} (hc : valid hard keep terms c)
    (hr : repairs hard keep terms r) : ∃ i ∈ r, i ∈ c := by
  obtain ⟨_, x, hx, h⟩ := hr
  by_contra miss
  exact hc.2 ⟨x, hx, fun i hi => h i (hc.1 hi) fun hr' => miss ⟨i, hr', hi⟩⟩

/-- Completeness for the family of all conflicts. The retained set itself witnesses failure. -/
theorem repairs_iff [DecidableEq I] {r : Finset I} (sub : r ⊆ terms) :
    repairs hard keep terms r ↔
      ∀ c, valid hard keep terms c → ∃ i ∈ r, i ∈ c := by
  refine ⟨fun hr _ hc => hits hard keep terms hc hr, fun hit => ⟨sub, ?_⟩⟩
  by_contra fail
  obtain ⟨i, hi, hc⟩ := hit (terms \ r) ⟨Finset.sdiff_subset, fun h => by
    obtain ⟨x, hx, hs⟩ := h
    exact fail ⟨x, hx, fun j hj hn => hs j (Finset.mem_sdiff.mpr ⟨hj, hn⟩)⟩⟩
  exact (Finset.mem_sdiff.mp hc).2 hi

variable (price : I → ℕ)

/-- A feasible hard design ensures an attained minimum, even with zero prices. -/
theorem minimum (ok : ∃ x, hard x) :
    ∃ r, repairs hard keep terms r ∧ ∀ b : ℕ,
      (∑ i ∈ r, price i) ≤ b ↔ ∃ t, repairs hard keep terms t ∧ (∑ i ∈ t, price i) ≤ b := by
  classical
  let menu := terms.powerset.filter (repairs hard keep terms)
  have mem (t) : t ∈ menu ↔ repairs hard keep terms t := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  obtain ⟨x, hx⟩ := ok
  have ne : menu.Nonempty := ⟨terms, (mem _).mpr
    ⟨Finset.Subset.refl _, x, hx, fun _ hi hn => (hn hi).elim⟩⟩
  obtain ⟨r, hr, best⟩ := menu.exists_min_image (fun t => ∑ i ∈ t, price i) ne
  refine ⟨r, (mem _).mp hr, fun b => ⟨fun h => ⟨r, (mem _).mp hr, h⟩, ?_⟩⟩
  rintro ⟨t, ht, hb⟩
  exact le_trans (best t ((mem _).mpr ht)) hb

variable [DecidableEq I] (db : Finset (Finset I)) (charge : Finset I → ℕ)

/-- A charge is counted against every waiver that could resolve its conflict. -/
def load (i : I) := ∑ c ∈ db, if i ∈ c then charge c else 0

/-- Partial conflict information suffices for a lower bound, even with overlaps. -/
theorem lower_bound (sound : ∀ c ∈ db, valid hard keep terms c)
    (cap : ∀ i ∈ terms, load db charge i ≤ price i)
    {r : Finset I} (hr : repairs hard keep terms r) :
    ∑ c ∈ db, charge c ≤ ∑ i ∈ r, price i := by
  calc
    _ ≤ ∑ c ∈ db, ∑ i ∈ r, if i ∈ c then charge c else 0 := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨i, hi, hic⟩ := hits hard keep terms (sound c hc) hr
      have h := Finset.single_le_sum (f := fun j => if j ∈ c then charge c else 0)
        (fun _ _ => Nat.zero_le _) hi
      simpa only [ite_eq_left hic] using h
    _ = ∑ i ∈ r, load db charge i := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i hi => cap i (hr.1 hi)

/-- Matching the lower bound certifies the repair and the exact budget threshold.
No assumption that every instance admits matching charges is needed. -/
theorem certify (sound : ∀ c ∈ db, valid hard keep terms c)
    (cap : ∀ i ∈ terms, load db charge i ≤ price i)
    {r : Finset I} (hr : repairs hard keep terms r)
    (tight : (∑ i ∈ r, price i) = ∑ c ∈ db, charge c) :
    r ∈ maximizers (Preference.ofUtility fun t : Finset I => -Int.ofNat (∑ i ∈ t, price i))
      {t | repairs hard keep terms t} ∧
    ∀ b : ℕ, (∑ c ∈ db, charge c) ≤ b ↔
      ∃ t, repairs hard keep terms t ∧ (∑ i ∈ t, price i) ≤ b := by
  have lb {t} (h : repairs hard keep terms t) :=
    lower_bound hard keep terms price db charge sound cap h
  rw [mem_maximizers_ofUtility]
  refine ⟨⟨hr, fun t ht => ?_⟩, fun b => ⟨fun hb => ⟨r, hr, tight.le.trans hb⟩, ?_⟩⟩
  · change -Int.ofNat (∑ i ∈ t, price i) ≤ -Int.ofNat (∑ i ∈ r, price i)
    have := lb (t := t) ht
    exact Int.neg_le_neg (Int.ofNat_le.mpr (tight.le.trans this))
  · rintro ⟨t, ht, hb⟩
    exact (lb ht).trans hb

/-- In one dimension, opposite precedence commitments on positive-width blocks conflict.
The hard constraint may include boundary and non-overlap checks. -/
theorem opposite {J : Type*} [DecidableEq J] (legal : (J → ℕ) → Prop)
    (width : J → ℕ) (arcs : Finset (J × J)) {a b : J}
    (pos : 0 < width a) (ab : (a, b) ∈ arcs) (ba : (b, a) ∈ arcs) :
    valid legal (fun p e => p e.1 + width e.1 ≤ p e.2) arcs {(a, b), (b, a)} := by
  constructor
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ab
    · exact ba
  · rintro ⟨p, _, h⟩
    have hab : p a + width a ≤ p b := h (a, b) (by simp)
    have hba : p b + width b ≤ p a := h (b, a) (by simp)
    omega

end MathEconLib.Examples.Choice.ConflictRepair
