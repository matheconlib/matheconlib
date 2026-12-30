/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak, Yuanhongde Wang,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Yuanhongde Wang, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ComparativeStatics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary examples for the Milgrom–Shannon characterization

Each condition in Milgrom and Shannon (1994, Theorem 4) has a weak clause and a strict clause.
Each example below keeps every hypothesis except one clause, and its maximizers fail to rise in
the strong set order.

* `weakOnly` keeps the weak clause of single crossing and fails the strict clause.
* `strictOnly` keeps the strict clause of single crossing and fails the weak clause.
* `diamond` keeps the weak clause of quasisupermodularity and fails the strict clause. Its
  maximizers on the whole domain never move, so only a varying feasible set exposes the failure.
* `strictOnlyComplementarity` keeps the strict clause of quasisupermodularity and fails the weak
  clause.

`incompleteLowerChain` shows that necessity needs complete preferences: its maximizers rise with
every strongly ordered pair of feasible sets, yet it is not quasisupermodular. The identity on `ℝ`
has no maximizer on the whole line, and sufficiency still applies to it.

The first four examples are ported from
[milgrom-shannon-monotonicity-lean](https://github.com/Arthur742Ramos/milgrom-shannon-monotonicity-lean/tree/50a69ed78003a84ea849ed72dd24e0146829c4a6)
by the same authors.
-/

@[expose] public section

namespace MathEconLibTest.ComparativeStatics.Counterexamples

open MathEconLib.ComparativeStatics MathEconLib.Choice MathEconLib.Preferences

/-! ## Single crossing: the weak clause alone -/

/-- At the low parameter the larger action is strictly better; at the high parameter the two
actions tie. -/
def weakOnly (x t : Bool) : ℝ := if t then 0 else if x then 1 else 0

theorem quasisupermodular_weakOnly (t : Bool) :
    Quasisupermodular (Preference.ofUtility (weakOnly · t)) :=
  quasisupermodular_of_linearOrder _

theorem weakOnly_weak : ∀ ⦃x y t t' : Bool⦄, x ≤ y → t ≤ t' →
    weakOnly x t ≤ weakOnly y t → weakOnly x t' ≤ weakOnly y t' := by
  intro x y t t' hxy ht h
  cases x <;> cases y <;> cases t <;> cases t' <;> simp_all [weakOnly, Bool.le_iff_imp]

theorem weakOnly_not_singleCrossing :
    ¬SingleCrossing fun t ↦ Preference.ofUtility (weakOnly · t) := by
  rw [singleCrossing_ofUtility_iff]
  rintro ⟨-, hs⟩
  have h := hs (x := false) (y := true) (t := false) (t' := true) (by decide) (by decide)
    (by norm_num [weakOnly])
  norm_num [weakOnly] at h

/-- The larger action is the only maximizer at the low parameter, but both actions maximize at
the high parameter, so the maximizers do not rise. -/
theorem weakOnly_not_strongSetLE :
    ¬StrongSetLE (ChoiceFunction.ofValue (weakOnly · false) Set.univ)
      (ChoiceFunction.ofValue (weakOnly · true) Set.univ) := by
  intro h
  have hinf := h.inf_mem (a := true) (b := false)
    (by norm_num [isMaxOn_iff, Bool.forall_bool, weakOnly])
    (by norm_num [isMaxOn_iff, Bool.forall_bool, weakOnly])
  rw [show (true ⊓ false : Bool) = false from rfl] at hinf
  norm_num [isMaxOn_iff, Bool.forall_bool, weakOnly] at hinf

/-- Necessity of single crossing, applied: the maximizers of `weakOnly` do not rise with the
parameter on every sublattice. -/
theorem weakOnly_not_monotone : ¬∀ ⦃t t' : Bool⦄, t ≤ t' → ∀ ⦃S : Set Bool⦄, IsSublattice S →
    StrongSetLE (ChoiceFunction.ofValue (weakOnly · t) S)
      (ChoiceFunction.ofValue (weakOnly · t') S) :=
  fun h ↦ weakOnly_not_singleCrossing <| singleCrossing_of_strongSetLE_maximizers
    (R := fun t ↦ CompletePreference.ofUtility (weakOnly · t)) h

/-! ## Single crossing: the strict clause alone -/

/-- At the low parameter the two actions tie; at the high parameter the smaller action is
strictly better. -/
def strictOnly (x t : Bool) : ℝ := if t then if x then 0 else 1 else 0

theorem quasisupermodular_strictOnly (t : Bool) :
    Quasisupermodular (Preference.ofUtility (strictOnly · t)) :=
  quasisupermodular_of_linearOrder _

theorem strictOnly_strict : ∀ ⦃x y t t' : Bool⦄, x ≤ y → t ≤ t' →
    strictOnly x t < strictOnly y t → strictOnly x t' < strictOnly y t' := by
  intro x y t t' hxy ht h
  cases x <;> cases y <;> cases t <;> cases t' <;> simp_all [strictOnly, Bool.le_iff_imp]

theorem strictOnly_not_singleCrossing :
    ¬SingleCrossing fun t ↦ Preference.ofUtility (strictOnly · t) := by
  rw [singleCrossing_ofUtility_iff]
  rintro ⟨hw, -⟩
  have h := hw (x := false) (y := true) (t := false) (t' := true) (by decide) (by decide)
    (by norm_num [strictOnly])
  norm_num [strictOnly] at h

/-- Both actions maximize at the low parameter, but only the smaller action maximizes at the
high parameter, so the maximizers do not rise. -/
theorem strictOnly_not_strongSetLE :
    ¬StrongSetLE (ChoiceFunction.ofValue (strictOnly · false) Set.univ)
      (ChoiceFunction.ofValue (strictOnly · true) Set.univ) := by
  intro h
  have hsup := h.sup_mem (a := true) (b := false)
    (by norm_num [isMaxOn_iff, Bool.forall_bool, strictOnly])
    (by norm_num [isMaxOn_iff, Bool.forall_bool, strictOnly])
  rw [show (true ⊔ false : Bool) = true from rfl] at hsup
  norm_num [isMaxOn_iff, Bool.forall_bool, strictOnly] at hsup

/-! ## Quasisupermodularity: the weak clause alone -/

/-- The two-point sets `{x ⊓ y, x}` and `{y, x ⊔ y}` for `x = (true, false)` and
`y = (false, true)`. They are strongly ordered, and they expose both failures of
quasisupermodularity below. -/
theorem atomPairs_strongSetLE :
    StrongSetLE ({(false, false), (true, false)} : Set (Bool × Bool))
      {(false, true), (true, true)} :=
  strongSetLE_pair_inf_sup (true, false) (false, true)

/-- On `Bool × Bool`, `(false, true)` and `(true, true)` score `2`, `(true, false)` scores `1`,
and `(false, false)` scores `0`. The payoff does not depend on the parameter. -/
def diamond (p : Bool × Bool) : ℝ := if p.2 then 2 else if p.1 then 1 else 0

theorem diamond_weak : ∀ x y, diamond (x ⊓ y) ≤ diamond x → diamond y ≤ diamond (x ⊔ y) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [diamond] at *

theorem diamond_not_quasisupermodular : ¬Quasisupermodular (Preference.ofUtility diamond) := by
  rw [quasisupermodular_ofUtility_iff]
  rintro ⟨-, hs⟩
  have h := hs (true, false) (false, true) (by norm_num [diamond])
  norm_num [diamond] at h

/-- On the whole domain, the maximizers are `(false, true)` and `(true, true)`. -/
theorem ofValue_diamond_univ :
    ChoiceFunction.ofValue diamond Set.univ = {p | p.2 = true} := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> norm_num [isMaxOn_iff, Prod.forall, Bool.forall_bool, diamond]

/-- The maximizers on the whole domain lie below themselves, and they do not depend on the
parameter. So the whole domain does not expose the failure of quasisupermodularity. -/
theorem diamond_strongSetLE_univ :
    StrongSetLE (ChoiceFunction.ofValue diamond Set.univ)
      (ChoiceFunction.ofValue diamond Set.univ) := by
  rw [ofValue_diamond_univ]
  rintro ⟨a, b⟩ hb ⟨c, d⟩ hd
  simp only [Set.mem_ofPred_eq] at hb hd
  subst hb hd
  exact ⟨rfl, rfl⟩

/-- The strongly ordered pairs in `atomPairs_strongSetLE` expose the failure through the meet. -/
theorem diamond_not_strongSetLE :
    ¬StrongSetLE (ChoiceFunction.ofValue diamond {(false, false), (true, false)})
      (ChoiceFunction.ofValue diamond {(false, true), (true, true)}) := by
  intro h
  have hinf := h.inf_mem (a := (true, false)) (b := (false, true))
    (by norm_num [isMaxOn_iff, diamond]) (by norm_num [isMaxOn_iff, diamond])
  rw [show ((true, false) ⊓ (false, true) : Bool × Bool) = (false, false) from rfl] at hinf
  norm_num [isMaxOn_iff, diamond] at hinf

/-- Necessity of quasisupermodularity, applied: the maximizers of `diamond` do not rise on every
strongly ordered pair of sublattices. -/
theorem diamond_not_monotone : ¬∀ ⦃S S' : Set (Bool × Bool)⦄, IsSublattice S →
    IsSublattice S' → StrongSetLE S S' →
      StrongSetLE (ChoiceFunction.ofValue diamond S) (ChoiceFunction.ofValue diamond S') :=
  fun h ↦ diamond_not_quasisupermodular <|
    quasisupermodular_of_strongSetLE_maximizers (R := CompletePreference.ofUtility diamond) h

/-! ## Quasisupermodularity: the strict clause alone -/

/-- On `Bool × Bool`, `(true, true)` scores `-1` and the other three actions score `0`. The
payoff does not depend on the parameter. -/
def strictOnlyComplementarity (p : Bool × Bool) : ℝ := if p.1 then if p.2 then -1 else 0 else 0

theorem strictOnlyComplementarity_strict : ∀ x y,
    strictOnlyComplementarity (x ⊓ y) < strictOnlyComplementarity x →
      strictOnlyComplementarity y < strictOnlyComplementarity (x ⊔ y) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [strictOnlyComplementarity] at *

theorem strictOnlyComplementarity_not_quasisupermodular :
    ¬Quasisupermodular (Preference.ofUtility strictOnlyComplementarity) := by
  rw [quasisupermodular_ofUtility_iff]
  rintro ⟨hw, -⟩
  have h := hw (true, false) (false, true) (by norm_num [strictOnlyComplementarity])
  norm_num [strictOnlyComplementarity] at h

/-- The strongly ordered pairs in `atomPairs_strongSetLE` expose the failure through the join. -/
theorem strictOnlyComplementarity_not_strongSetLE :
    ¬StrongSetLE
      (ChoiceFunction.ofValue strictOnlyComplementarity {(false, false), (true, false)})
      (ChoiceFunction.ofValue strictOnlyComplementarity {(false, true), (true, true)}) := by
  intro h
  have hsup := h.sup_mem (a := (true, false)) (b := (false, true))
    (by norm_num [isMaxOn_iff, strictOnlyComplementarity])
    (by norm_num [isMaxOn_iff, strictOnlyComplementarity])
  rw [show ((true, false) ⊔ (false, true) : Bool × Bool) = (true, true) from rfl] at hsup
  norm_num [isMaxOn_iff, strictOnlyComplementarity] at hsup

/-! ## Necessity needs complete preferences -/

/-- An incomplete preference on `Bool × Bool`: `(true, false)` is preferred to `(false, false)`,
and no other two distinct actions are compared. -/
def incompleteLowerChain : Preference (Bool × Bool) where
  le x y := x = y ∨ x = (false, false) ∧ y = (true, false)
  isPreorder := { refl := fun _ ↦ Or.inl rfl, trans := by decide }

/-- The maximizers of `incompleteLowerChain` rise with every strongly ordered pair of feasible
sets: any maximizer on the lower set lies below any maximizer on the upper set. -/
theorem incompleteLowerChain_strongSetLE_maximizers {S S' : Set (Bool × Bool)}
    (hS : StrongSetLE S S') :
    StrongSetLE (maximizers incompleteLowerChain S) (maximizers incompleteLowerChain S') := by
  intro a ha b hb
  rw [mem_maximizers] at ha hb
  have hab : a ≤ b := by
    rcases ha.2 _ (hS.inf_mem ha.1 hb.1) with h | ⟨-, rfl⟩
    · exact inf_eq_left.mp h
    · rcases hb.2 _ (hS.sup_mem ha.1 hb.1) with h | ⟨h, -⟩
      · exact sup_eq_right.mp h
      · rcases b with ⟨_ | _, _ | _⟩ <;> exact absurd h (by decide)
  rw [inf_eq_left.mpr hab, sup_eq_right.mpr hab]
  exact ⟨(mem_maximizers _).mpr ha, (mem_maximizers _).mpr hb⟩

/-- Yet `incompleteLowerChain` is not quasisupermodular: `(false, false)` is weakly below
`(true, false)`, but `(false, true)` is not weakly below `(true, true)`. -/
theorem not_quasisupermodular_incompleteLowerChain :
    ¬Quasisupermodular incompleteLowerChain := by
  intro h
  rcases h.weak (true, false) (false, true) (Or.inr ⟨rfl, rfl⟩) with h | ⟨h, -⟩ <;>
    exact absurd h (by decide)

/-- After `incompleteLowerChain`, an upper preference works on all rising menus exactly
when turning off the first coordinate is never a weak improvement. Incomparability on
either horizontal edge is allowed, but a tie on even one edge breaks the comparison. -/
example (R : Preference (Bool × Bool)) :
    (∀ ⦃S S' : Set (Bool × Bool)⦄, StrongSetLE S S' →
        StrongSetLE (maximizers incompleteLowerChain S) (maximizers R S')) ↔
      ∀ b : Bool, ¬(true, b) ≼[R] (false, b) := by
  rw [strongSetLE_maximizers_iff_inf_sup]
  constructor
  · intro h b hb
    have hi : (true, false) ⊓ (false, b) ≼[incompleteLowerChain] (true, false) :=
      Or.inr ⟨by simp, rfl⟩
    have hdown := (h (true, false) (false, b) hi (by simpa using hb)).1
    simp [incompleteLowerChain] at hdown
  · intro h x y hx hy
    rcases hx with heq | ⟨_, rfl⟩
    · rw [heq, sup_eq_right.mpr (inf_eq_left.mp heq)]
      exact ⟨incompleteLowerChain.le_rfl, R.le_rfl⟩
    · rcases y with ⟨_ | _, b⟩
      · exact (h b (by simpa using hy)).elim
      · simp

/-- Both atoms are preferred to the bottom and the top, but are incomparable with each
other. The weak gain to the first atom is reversed on the opposite edge, so some rising
menus fail the maximizer comparison even without a complete preference. -/
example :
    let R := Preference.ofUtility (fun p : Bool × Bool ↦ if p.1 = p.2 then (false, false) else p)
    ¬(true, false) ≼[R] (false, true) ∧ ¬(false, true) ≼[R] (true, false) ∧
      ¬∀ ⦃S S' : Set (Bool × Bool)⦄, StrongSetLE S S' →
        StrongSetLE (maximizers R S) (maximizers R S') := by
  intro R
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · simp [R]
  · simp [R]
  · have htotal : ∀ ⦃x y : Bool × Bool⦄, x ≤ y → x ≼[R] y ∨ y ≼[R] x := by
      simp only [R, Preference.ofUtility_le_iff]
      decide
    have hq := ((strongSetLE_maximizers_iff_of_total_on_chains (R := fun _ : Unit ↦ R)
      (fun _ ↦ htotal)).mp (fun _ _ _ ↦ h)).1 ()
    have hbad := hq.weak (true, false) (false, true) (by simp [R])
    simp [R, Bool.le_iff_imp] at hbad

/-! ## An objective with no maximizer -/

/-- The identity on `ℝ` has no maximizer on the whole line. -/
theorem ofValue_id_univ : ChoiceFunction.ofValue (fun x : ℝ ↦ x) Set.univ = ∅ := by
  ext x
  simp only [ChoiceFunction.mem_ofValue, isMaxOn_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro _ h
  linarith [h (x + 1) (Set.mem_univ _)]

/-- Sufficiency still applies to the identity on `ℝ`, whose maximizers may be empty. -/
theorem strongSetLE_ofValue_id {S S' : Set ℝ} (hS : StrongSetLE S S') :
    StrongSetLE (ChoiceFunction.ofValue (fun x : ℝ ↦ x) S)
      (ChoiceFunction.ofValue (fun x : ℝ ↦ x) S') :=
  (quasisupermodular_of_linearOrder _).strongSetLE_maximizers (fun _ _ _ h ↦ h)
    (fun _ _ _ h ↦ h) hS

end MathEconLibTest.ComparativeStatics.Counterexamples
