/-
Copyright (c) 2026 Daniel Lyng, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Yuanhongde Wang
-/

module

public import MathEconLib.Preferences.Representation.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin

/-!
# Natural-Number Representations of Finite Complete Preferences

This file shows that every complete preference on a finite type of alternatives has an ordinal
utility representation valued in `ℕ`. The utility counts the lower contour set,
`u x = #{z | z ≼[R] x}`, so better alternatives receive larger scores and indifferent alternatives
receive equal scores. Differences between these scores carry no economic meaning.

## Main Statements

* `CompletePreference.exists_isRepresentedBy_nat` — every complete preference on a finite type is
  represented by a natural-number utility.
* `CompletePreference.exists_isRepresentedBy_real` — every complete preference on a finite type is
  represented by a real-valued utility.
* `CompletePreference.exists_nat_utility_isMaxOn` — a single natural-number utility identifies, on
  every menu, the alternatives at least as good as all others with the utility maximizers.

## Tags

preference, complete preference, ordinal utility, finite alternatives, maximization
-/

@[expose] public section

namespace MathEconLib

namespace Preferences.CompletePreference

variable {X : Type*}

/-- Every complete preference on a finite type is represented by a natural-number utility. -/
theorem exists_isRepresentedBy_nat [Finite X] (R : CompletePreference X) :
    ∃ u : X → ℕ, R.IsRepresentedBy u := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let u : X → ℕ := fun x => (Finset.univ.filter fun z => z ≼[R] x).card
  refine ⟨u, fun x y => ?_⟩
  constructor
  · intro hxy
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact R.le_trans hz hxy
  · intro huxy
    by_contra hnxy
    have hyx : y ≼[R] x := (R.total x y).resolve_left hnxy
    have hsub : Finset.univ.filter (fun z => z ≼[R] y) ⊆
        Finset.univ.filter (fun z => z ≼[R] x) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact R.le_trans hz hyx
    have hx_in : x ∈ Finset.univ.filter (fun z => z ≼[R] x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact R.le_refl x
    have hx_not : x ∉ Finset.univ.filter (fun z => z ≼[R] y) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnxy
    have hss : Finset.univ.filter (fun z => z ≼[R] y) ⊂
        Finset.univ.filter (fun z => z ≼[R] x) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hx_not (h.symm ▸ hx_in)⟩
    exact (not_lt_of_ge huxy) (Finset.card_lt_card hss)

/-- Every complete preference on a finite type is represented by a real-valued utility. -/
theorem exists_isRepresentedBy_real [Finite X] (R : CompletePreference X) :
    ∃ u : X → ℝ, R.IsRepresentedBy u :=
  let ⟨u, hu⟩ := R.exists_isRepresentedBy_nat
  ⟨Nat.cast ∘ u, hu.comp_strictMono Nat.strictMono_cast⟩

/-- One natural-number utility identifies greatest alternatives with maximizers on every menu. -/
theorem exists_nat_utility_isMaxOn [Finite X] (R : CompletePreference X) :
    ∃ u : X → ℕ, ∀ (S : Set X) (a : X),
      (∀ x ∈ S, x ≼[R] a) ↔ IsMaxOn u S a := by
  obtain ⟨u, hu⟩ := R.exists_isRepresentedBy_nat
  exact ⟨u, fun _ _ => hu.forall_le_iff_isMaxOn⟩

end Preferences.CompletePreference

namespace Preferences.Preference

/-- A natural-number representation respecting allowed scores and pointwise caps exists
exactly when each alternative can meet its own cap on every finite menu containing it.
The local scores must be allowed throughout the menu, but need not meet the other caps
or agree across menus. Take `allowed x = Set.univ` to impose only the caps.

Neither finiteness of the carrier nor completeness is assumed: the local representations
already compare every pair. -/
theorem exists_isRepresentedBy_nat_le_iff_forall_finset {X : Type*} (R : Preference X)
    (allowed : X → Set ℕ) (cap : X → ℕ) :
    (∃ u : X → ℕ, R.IsRepresentedBy u ∧ ∀ x, u x ∈ allowed x ∧ u x ≤ cap x) ↔
      ∀ (x : X) (s : Finset X) (hx : x ∈ s), ∃ v : s → ℕ,
        (R.comap Subtype.val).IsRepresentedBy v ∧
          (∀ z : s, v z ∈ allowed z) ∧ v ⟨x, hx⟩ ≤ cap x := by
  classical
  constructor
  · rintro ⟨u, hu, h⟩ x s hx
    exact ⟨u ∘ Subtype.val, hu.comap _, fun z => (h z).1, (h x).2⟩
  intro h
  let valid (s : Finset X) (v : s → ℕ) :=
    (R.comap Subtype.val).IsRepresentedBy v ∧ ∀ z : s, v z ∈ allowed z
  let feasible (x : X) (n : ℕ) :=
    ∀ (s : Finset X) (hx : x ∈ s), ∃ v : s → ℕ, valid s v ∧ v ⟨x, hx⟩ ≤ n
  have hcap (x : X) : feasible x (cap x) := by
    intro s hx
    obtain ⟨v, hv, ha, hb⟩ := h x s hx
    exact ⟨v, ⟨hv, ha⟩, hb⟩
  have hex (x : X) : ∃ n, feasible x n := ⟨cap x, hcap x⟩
  let u (x : X) := Nat.find (hex x)
  -- One finite menu forces the least uniform cap as a lower bound.
  have forces (x : X) : ∃ (s : Finset X) (hx : x ∈ s),
      ∀ v : s → ℕ, valid s v → u x ≤ v ⟨x, hx⟩ := by
    cases hu : u x with
    | zero => exact ⟨{x}, Finset.mem_singleton_self x, fun _ _ => Nat.zero_le _⟩
    | succ n =>
      have hlt : n < u x := hu.symm ▸ Nat.lt_succ_self n
      have hfail : ¬feasible x n := Nat.find_min (hex x) hlt
      unfold feasible at hfail
      push Not at hfail
      obtain ⟨s, hx, hs⟩ := hfail
      exact ⟨s, hx, fun v hv => hs v hv⟩
  -- Enlarge the forcing menu for x by y, then impose just the least cap for y.
  have pair (x y : X) : ∃ (s : Finset X) (hx : x ∈ s) (hy : y ∈ s) (v : s → ℕ),
      valid s v ∧ u x ≤ v ⟨x, hx⟩ ∧ v ⟨y, hy⟩ ≤ u y := by
    obtain ⟨s, hx, hs⟩ := forces x
    have hy := Finset.mem_insert_self y s
    obtain ⟨v, hv, hb⟩ := Nat.find_spec (hex y) (insert y s) hy
    let f : s → ↥(insert y s : Finset X) := fun z => ⟨z, Finset.mem_insert_of_mem z.2⟩
    exact ⟨insert y s, Finset.mem_insert_of_mem hx, hy, v, hv,
      hs (v ∘ f) ⟨hv.1.comap f, fun z => hv.2 (f z)⟩, hb⟩
  refine ⟨u, fun x y => ?_, fun x => ?_⟩
  · constructor
    · intro hxy
      obtain ⟨s, hx, hy, v, hv, ha, hb⟩ := pair x y
      exact ha.trans (((hv.1 ⟨x, hx⟩ ⟨y, hy⟩).mp hxy).trans hb)
    · intro hxy
      obtain ⟨s, hy, hx, v, hv, ha, hb⟩ := pair y x
      exact (hv.1 ⟨x, hx⟩ ⟨y, hy⟩).mpr (hb.trans (hxy.trans ha))
  · obtain ⟨s, hx, _, v, hv, ha, hb⟩ := pair x x
    exact ⟨(le_antisymm ha hb).symm ▸ hv.2 ⟨x, hx⟩, Nat.find_min' (hex x) (hcap x)⟩

end Preferences.Preference

end MathEconLib

end
