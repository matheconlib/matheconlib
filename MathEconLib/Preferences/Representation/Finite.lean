/-
Copyright (c) 2026 Daniel Lyng, Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng, Yuanhongde Wang
-/

module

public import MathEconLib.Preferences.Representation.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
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
* `CompletePreference.greedyNatUtility_spec` — for finite allowed score sets and pointwise caps,
  compute the least representation or certify the first infeasible class.

## Tags

preference, complete preference, ordinal utility, finite alternatives, maximization
-/

@[expose] public section

namespace MathEconLib

namespace Preferences.CompletePreference

variable {X : Type*}

/-- The size of an alternative's weak lower contour. This computable rank indexes
indifference classes; gaps in the ranks are harmless. -/
def contourRank [Fintype X] (R : CompletePreference X)
    [DecidableRel (fun x y : X => x ≼[R] y)] (x : X) : ℕ :=
  (Finset.univ.filter fun z => z ≼[R] x).card

/-- The weak lower contour rank represents the complete preference. -/
theorem isRepresentedBy_contourRank [Fintype X] (R : CompletePreference X)
    [DecidableRel (fun x y : X => x ≼[R] y)] : R.IsRepresentedBy R.contourRank := by
  intro x y
  unfold contourRank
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

/-- Every complete preference on a finite type is represented by a natural-number utility. -/
theorem exists_isRepresentedBy_nat [Finite X] (R : CompletePreference X) :
    ∃ u : X → ℕ, R.IsRepresentedBy u := by
  classical
  let : Fintype X := Fintype.ofFinite X
  exact ⟨R.contourRank, R.isRepresentedBy_contourRank⟩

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

section Greedy

variable [Fintype X] (r : X → ℕ) (allowed : X → Finset ℕ) (cap : X → ℕ)

/-- Feasibility restricted to the classes of rank strictly below `k`.
Alternatives outside that initial segment impose no constraints. -/
def FitsBelow (k : ℕ) (u : X → ℕ) : Prop :=
  ∀ x, r x < k → u x ∈ allowed x ∧ u x ≤ cap x ∧
    (∀ y, r y < r x → u y < u x) ∧ (∀ y, r y = r x → u y = u x)

/-- Scores permitted by every member of a class and strictly above the scores
already assigned to worse classes. Search only recorded scores, plus zero for absent ranks. -/
def classCandidates (k : ℕ) (u : X → ℕ) : Finset ℕ :=
  let xs := Finset.univ.filter fun x => r x = k
  (insert 0 (xs.biUnion allowed)).filter fun s =>
    ∀ x, r x = k → s ∈ allowed x ∧ s ≤ cap x ∧ ∀ y, r y < k → u y < s

/-- Scan ranks below the given bound, beginning with the worst class. An absent
rank imposes no tests, selects zero and changes no scores. -/
def scanCappedClasses : ℕ → Except ℕ (X → ℕ)
  | 0 => .ok (fun _ => 0)
  | k + 1 =>
    match scanCappedClasses k with
    | .error j => .error j
    | .ok u =>
      let s := classCandidates r allowed cap k u
      if h : s.Nonempty then .ok (fun x => if r x = k then s.min' h else u x)
      else .error k

private theorem scan_spec (k : ℕ) :
    match scanCappedClasses r allowed cap k with
    | .ok u => FitsBelow r allowed cap k u ∧
        ∀ v, FitsBelow r allowed cap k v → ∀ x, r x < k → u x ≤ v x
    | .error j => j < k ∧ (∃ u, FitsBelow r allowed cap j u) ∧
        ¬∃ v, FitsBelow r allowed cap (j + 1) v := by
  induction k with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    rw [scanCappedClasses]
    cases e : scanCappedClasses r allowed cap k with
    | error j =>
      rw [e] at ih
      exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
    | ok u =>
      rw [e] at ih
      obtain ⟨hu, least⟩ := ih
      let s := classCandidates r allowed cap k u
      -- A feasible score at this rank clears all earlier greedy scores.
      have mem {v : X → ℕ} (hv : FitsBelow r allowed cap (k + 1) v)
          (x : X) (hx : r x = k) : v x ∈ s := by
        obtain ⟨ha, _, lt, eq⟩ := hv x (by omega)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, ha⟩), ?_⟩
        intro z hz
        obtain ⟨a, b, _⟩ := hv z (by omega)
        rw [eq z (hz.trans hx.symm)] at a b
        exact ⟨a, b, fun y hy => lt_of_le_of_lt
          (least v (fun i hi => hv i (by omega)) y hy) (lt y (by omega))⟩
      by_cases hs : s.Nonempty
      · simp only [s] at hs
        simp only [dite_eq_left hs]
        constructor
        · intro x hx
          dsimp only
          split_ifs with h
          · obtain ⟨ha, hb, lt⟩ := (Finset.mem_filter.mp (s.min'_mem hs)).2 x h
            refine ⟨ha, hb, ?_, ?_⟩
            · intro y hy
              rw [ite_eq_right (show r y ≠ k by omega)]
              exact lt y (by omega)
            · intro y hy
              rw [ite_eq_left (hy.trans h)]
          · obtain ⟨ha, hb, lt, eq⟩ := hu x (by omega)
            refine ⟨ha, hb, ?_, ?_⟩
            · intro y hy
              rw [ite_eq_right (show r y ≠ k by omega)]
              exact lt y hy
            · intro y hy
              rw [ite_eq_right (show r y ≠ k by omega)]
              exact eq y hy
        · intro v hv x hx
          split
          · exact Finset.min'_le s _ (mem hv x ‹_›)
          · exact least v (fun i hi => hv i (by omega)) x (by omega)
      · simp only [s] at hs
        simp only [dite_eq_right hs]
        refine ⟨Nat.lt_succ_self _, ⟨u, hu⟩, ?_⟩
        rintro ⟨v, hv⟩
        by_cases he : ∃ x, r x = k
        · obtain ⟨x, hx⟩ := he
          exact hs ⟨v x, mem hv x hx⟩
        · exact hs ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
            fun x hx => (he ⟨x, hx⟩).elim⟩⟩

end Greedy

section Certificate

variable [Fintype X] (R : CompletePreference X) [DecidableRel (fun x y : X => x ≼[R] y)]
  (allowed : X → Finset ℕ) (cap : X → ℕ)

/-- Greedily assign the smallest common permitted score to each successive class,
strictly above all earlier scores. Return the first infeasible contour rank on failure.
For arbitrary decidable allowed sets one can first filter the range through each cap. -/
def greedyNatUtility : Except ℕ (X → ℕ) :=
  scanCappedClasses R.contourRank allowed cap (Fintype.card X + 1)

private theorem rank_lt (x : X) : R.contourRank x < Fintype.card X + 1 :=
  Nat.lt_succ_of_le (Finset.card_le_univ _)

private theorem fits_all (u : X → ℕ) :
    FitsBelow R.contourRank allowed cap (Fintype.card X + 1) u ↔
      R.IsRepresentedBy u ∧ ∀ x, u x ∈ allowed x ∧ u x ≤ cap x := by
  have hr := R.isRepresentedBy_contourRank
  constructor
  · intro h
    have fit (x : X) := h x (R.rank_lt x)
    refine ⟨fun x y => (hr x y).trans ?_, fun x => ⟨(fit x).1, (fit x).2.1⟩⟩
    constructor
    · intro e
      rcases e.eq_or_lt with same | lt
      · exact ((fit y).2.2.2 x same).le
      · exact ((fit y).2.2.1 x lt).le
    · intro le
      exact le_of_not_gt fun lt => (not_lt_of_ge le) ((fit x).2.2.1 y lt)
  · rintro ⟨hu, h⟩ x _
    refine ⟨(h x).1, (h x).2, fun y lt => ?_, fun y eq => ?_⟩
    · exact hu.lt_iff_lt.mp (hr.lt_iff_lt.mpr lt)
    · exact le_antisymm ((hu y x).mp ((hr y x).mpr eq.le))
        ((hu x y).mp ((hr x y).mpr eq.ge))

/-- Success certifies pointwise leastness among all permitted representations.
Failure at rank `j` certifies that the preceding classes are feasible but adding
this class is impossible, so no permitted representation exists. -/
theorem greedyNatUtility_spec :
    match R.greedyNatUtility allowed cap with
    | .ok u => IsLeast {v : X → ℕ | R.IsRepresentedBy v ∧
        ∀ x, v x ∈ allowed x ∧ v x ≤ cap x} u
    | .error j => j ≤ Fintype.card X ∧ (∃ u, FitsBelow R.contourRank allowed cap j u) ∧
        (¬∃ v, FitsBelow R.contourRank allowed cap (j + 1) v) ∧
        ¬∃ v, R.IsRepresentedBy v ∧ ∀ x, v x ∈ allowed x ∧ v x ≤ cap x := by
  have h := scan_spec R.contourRank allowed cap (Fintype.card X + 1)
  unfold greedyNatUtility
  cases e : scanCappedClasses R.contourRank allowed cap (Fintype.card X + 1) with
  | ok u =>
    rw [e] at h
    exact ⟨(R.fits_all allowed cap u).mp h.1, fun v hv x =>
      h.2 v ((R.fits_all allowed cap v).mpr hv) x (R.rank_lt x)⟩
  | error j =>
    rw [e] at h
    obtain ⟨hj, prev, bad⟩ := h
    refine ⟨Nat.le_of_lt_succ hj, prev, bad, ?_⟩
    rintro ⟨v, hv⟩
    exact bad ⟨v, fun x hx => (R.fits_all allowed cap v).mpr hv x (by omega)⟩

end Certificate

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
