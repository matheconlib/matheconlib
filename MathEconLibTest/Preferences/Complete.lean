/-
Copyright (c) 2026 Daniel Lyng, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Yuanhongde Wang
-/

module

import MathEconLib.Preferences
import Mathlib.Basic.Real.Basic

/-!
# Complete Preferences with Ties

These compile-time checks exercise complete preferences whose weak comparison is not antisymmetric,
so that distinct alternatives can be indifferent.

## Checks

* Coercion — a `CompletePreference` is total and inherits reflexivity from `Preference`.
* Utility scales — `CompletePreference.ofUtility` accepts natural-number and real-valued utilities.
* Constant maps — `CompletePreference.comap` along a constant map makes the two alternatives of
  `Fin 2` indifferent, so it does not preserve antisymmetry.
* Total preorders — scores compared by their integer halves form a total preorder that is not
  antisymmetric, and the preference they determine makes the distinct scores `0` and `1`
  indifferent.

## Tags

complete preference, total preorder, utility, indifference
-/

set_option linter.privateModule false

namespace MathEconLib.Preferences.Tests

open scoped MathEconLib.Preferences

example {X : Type*} (R : CompletePreference X) (x y : X) :
    x ≼[R] y ∨ y ≼[R] x := R.total x y

example {X : Type*} (R : CompletePreference X) (x : X) : x ≼[R] x :=
  Preference.le_refl R x

example {X : Type*} (u : X → ℕ) : CompletePreference X := CompletePreference.ofUtility u

example {X : Type*} (u : X → ℝ) : CompletePreference X := CompletePreference.ofUtility u

example :
    ¬Std.Antisymm
      ((CompletePreference.ofLinearOrder (inferInstance : LinearOrder (Fin 2))).comap
        (fun _ : Fin 2 => (0 : Fin 2))).le := by
  intro h
  have h01 : (0 : Fin 2) = 1 := h.antisymm 0 1 (by change (0 : Fin 2) ≤ 0; exact le_rfl)
    (by change (0 : Fin 2) ≤ 0; exact le_rfl)
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- Scores whose preference compares the integer half of the stored natural number. -/
private structure HalfScore where
  n : ℕ

private instance : Preorder HalfScore := Preorder.lift (fun x => x.n / 2)

private instance : Std.Total (α := HalfScore) (· ≤ ·) :=
  ⟨fun x y => le_total (x.n / 2) (y.n / 2)⟩

example : ¬Std.Antisymm (α := HalfScore) (· ≤ ·) := by
  intro h
  have heq : (⟨0⟩ : HalfScore) = ⟨1⟩ := h.antisymm ⟨0⟩ ⟨1⟩ (by decide) (by decide)
  have h01 : (0 : ℕ) = 1 := congrArg HalfScore.n heq
  exact (by decide : (0 : ℕ) ≠ 1) h01

example : CompletePreference HalfScore := CompletePreference.ofUtility id

example : (⟨0⟩ : HalfScore) ~[CompletePreference.ofUtility (id : HalfScore → HalfScore)] ⟨1⟩ :=
  ⟨by change (0 : ℕ) / 2 ≤ 1 / 2; decide, by change (1 : ℕ) / 2 ≤ 0 / 2; decide⟩

/-- Individual minima over all permitted scales can be attained simultaneously,
even when different scales witness those minima and the allowed sets have gaps. -/
example {X : Type*} (R : CompletePreference X) (allowed : X → Set ℕ)
    (h : ∃ v : X → ℕ, R.IsRepresentedBy v ∧ ∀ x, v x ∈ allowed x) :
    ∃ u, IsLeast {v : X → ℕ | R.IsRepresentedBy v ∧ ∀ x, v x ∈ allowed x} u := by
  classical
  have hex (x : X) : ∃ n : ℕ, ∃ v : X → ℕ,
      R.IsRepresentedBy v ∧ (∀ z, v z ∈ allowed z) ∧ v x = n := by
    obtain ⟨v, hv, ha⟩ := h
    exact ⟨v x, v, hv, ha, rfl⟩
  let cap (x : X) := Nat.find (hex x)
  have hlocal (x : X) (s : Finset X) (hx : x ∈ s) : ∃ v : s → ℕ,
      (R.toPreference.comap Subtype.val).IsRepresentedBy v ∧
        (∀ z : s, v z ∈ allowed z) ∧ v ⟨x, hx⟩ ≤ cap x := by
    obtain ⟨v, hv, ha, he⟩ := Nat.find_spec (hex x)
    exact ⟨v ∘ Subtype.val, hv.comap _, fun z => ha z, he.le⟩
  obtain ⟨u, hu, hb⟩ :=
    (R.toPreference.exists_isRepresentedBy_nat_le_iff_forall_finset allowed cap).mpr hlocal
  refine ⟨u, ⟨hu, fun x => (hb x).1⟩, ?_⟩
  rintro v ⟨hv, ha⟩ x
  exact (hb x).2.trans (Nat.find_min' (hex x) ⟨v, hv, ha, rfl⟩)

/-- Rank successive pairs in descending order. Every finite menu admits natural scores,
but no fixed cap at the top can accommodate arbitrarily many worse indifference classes. -/
example :
    let R := CompletePreference.ofUtility (fun n : ℕ => OrderDual.toDual (n / 2))
    (∀ s : Finset ℕ, ∃ v : s → ℕ, (R.comap Subtype.val).IsRepresentedBy v) ∧
      ¬∃ u : ℕ → ℕ, R.IsRepresentedBy u := by
  intro R
  refine ⟨fun s => (R.comap (Subtype.val : s → ℕ)).exists_isRepresentedBy_nat, ?_⟩
  rintro ⟨u, hu⟩
  let s := Finset.range (2 * u 0 + 3)
  have mem (i : ℕ) (hi : i ≤ u 0 + 1) : 2 * i ∈ s :=
    Finset.mem_range.mpr (by omega)
  have h0 : 0 ∈ s := mem 0 (by omega)
  obtain ⟨v, hv, _, hb⟩ :=
    (R.toPreference.exists_isRepresentedBy_nat_le_iff_forall_finset (fun _ => Set.univ) u).mp
      ⟨u, hu, fun _ => ⟨Set.mem_univ _, le_rfl⟩⟩ 0 s h0
  have drop (i : ℕ) (hi : i ≤ u 0 + 1) : v ⟨2 * i, mem i hi⟩ + i ≤ u 0 := by
    induction i with
    | zero => exact hb
    | succ i ih =>
      have hi' : i ≤ u 0 + 1 := by omega
      have hlt : v ⟨2 * (i + 1), mem _ hi⟩ < v ⟨2 * i, mem _ hi'⟩ := by
        apply hv.lt_iff_lt.mp
        change (2 * (i + 1)) ≺[R] (2 * i)
        simp only [R, CompletePreference.toPreference_ofUtility, Preference.ofUtility_lt_iff]
        change (2 * i) / 2 < (2 * (i + 1)) / 2
        omega
      have := ih hi'
      omega
  have := drop (u 0 + 1) le_rfl
  omega

-- The first two alternatives are tied. Their individual minima disagree,
-- but the common score 2 permits the strictly better class to take 3.
private def scanExample (top : ℕ) : Except ℕ (ℕ × ℕ × ℕ) :=
  let v (i : Fin 3) := i.val / 2
  let R := CompletePreference.ofUtility v
  letI : DecidableRel (fun x y : Fin 3 => x ≼[R] y) :=
    fun x y => inferInstanceAs (Decidable (v x ≤ v y))
  let allowed (i : Fin 3) : Finset ℕ :=
    if i = 0 then {0, 2} else if i = 1 then {1, 2} else {1, 3}
  let cap (i : Fin 3) := if i = 2 then top else 2
  match R.greedyNatUtility allowed cap with
  | .ok u => .ok (u 0, u 1, u 2)
  | .error j => .error j

example : scanExample 3 = .ok (2, 2, 3) := by rfl

-- Lowering just the better class's cap rules out any strictly higher score.
example : scanExample 2 = .error 3 := by rfl

end MathEconLib.Preferences.Tests
