/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.ScientificDiversity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous scientific portfolios

Each indivisible candidate slot belongs to one field. Fields have independent
viability shocks and conditional lab failures are independent. Funded slots
consume a public resource and incur real costs. Set these equal for a cash
budget. Existing labs are sunk. The objective values a first discovery once.

Compare Letina, *The Road Not Taken*, on duplication and variety. The posted
rewards use a pivot comparison with reoptimization. Costs are public, awards
are transfers outside the resource budget and each lab controls one slot.
-/

@[expose] public section

namespace MathEconLibExamples.FieldPortfolio

open ScientificDiversity

variable {L F : Type*} [DecidableEq F] [Fintype F]

/-- Inputs to the one-period funding problem. Interpret v and q in [0,1],
with q conditional failure, and H as the value of discovery. The algebraic
identities also hold outside these ranges. -/
structure Market (L F : Type*) where
  fieldOf : L → F
  v : F → ℝ
  q : F → ℝ
  existing : F → ℕ
  cost : L → ℝ
  resource : L → ℝ
  H : ℝ
  budget : ℝ

namespace Market

variable (M : Market L F)

/-- Total research effort including incumbents. -/
def count (s : Finset L) (j : F) :=
  M.existing j + (s.filter fun i ↦ M.fieldOf i = j).card

/-- Probability the field fails to deliver. -/
noncomputable def failure (s : Finset L) (j : F) :=
  miss (M.v j) (M.q j) (M.count s j)

/-- Expected net surplus. -/
noncomputable def surplus (s : Finset L) :=
  M.H * (1 - ∏ j, M.failure s j) - ∑ i ∈ s, M.cost i

variable [DecidableEq L]

/-- Net gain without displacement. The product captures failures outside the
candidate's field. For a new field with zero effort the power is one. -/
theorem increment (s : Finset L) (i : L) (hi : i ∉ s) :
    M.surplus (insert i s) - M.surplus s =
      M.H * (∏ j ∈ Finset.univ.erase (M.fieldOf i), M.failure s j) *
        (M.v (M.fieldOf i) * (1 - M.q (M.fieldOf i)) *
          M.q (M.fieldOf i) ^ M.count s (M.fieldOf i)) - M.cost i := by
  have other : (∏ j ∈ Finset.univ.erase (M.fieldOf i), M.failure (insert i s) j) =
      ∏ j ∈ Finset.univ.erase (M.fieldOf i), M.failure s j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have h := (Finset.mem_erase.mp hj).1.symm
    simp [failure, count, Finset.filter_insert, h]
  have own : M.count (insert i s) (M.fieldOf i) = M.count s (M.fieldOf i) + 1 := by
    simp [count, Finset.filter_insert, hi, Nat.add_assoc]
  unfold surplus
  rw [Finset.sum_insert hi,
    ← Finset.prod_erase_mul _ (M.failure (insert i s)) (Finset.mem_univ (M.fieldOf i)),
    ← Finset.prod_erase_mul _ (M.failure s) (Finset.mem_univ (M.fieldOf i)), other,
    ← replicate]
  unfold failure
  rw [own]
  ring

omit [DecidableEq F] [Fintype F] [DecidableEq L] in
/-- The resource constraint applies to new labs only. -/
def Fits (s : Finset L) := ∑ i ∈ s, M.resource i ≤ M.budget

/-- Global efficiency among all affordable subsets. -/
def Optimal (s : Finset L) :=
  M.Fits s ∧ ∀ t, M.Fits t → M.surplus t ≤ M.surplus s

variable [Fintype L]

/-- Maximize over a specified event, for instance opening a previously
unfunded field. Values are used only on nonempty branches. -/
noncomputable def best (P : Finset L → Prop) : ℝ := by
  classical
  let a := Finset.univ.filter fun s ↦ M.Fits s ∧ P s
  exact if h : a.Nonempty then M.surplus (a.exists_max_image M.surplus h).choose else 0

omit [DecidableEq L] in
theorem attained {P : Finset L → Prop} (h : ∃ s, M.Fits s ∧ P s) :
    ∃ s, M.Fits s ∧ P s ∧ M.surplus s = M.best P ∧
      ∀ t, M.Fits t → P t → M.surplus t ≤ M.surplus s := by
  classical
  let a := Finset.univ.filter fun s ↦ M.Fits s ∧ P s
  have ha : a.Nonempty := by simpa [a, Finset.Nonempty] using h
  let e := a.exists_max_image M.surplus ha
  have hs := (Finset.mem_filter.mp e.choose_spec.1).2
  refine ⟨e.choose, hs.1, hs.2, ?_, fun t ht hp ↦ e.choose_spec.2 t ?_⟩
  · unfold best
    rw [dite_eq_left ha]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hp⟩

omit [Fintype L] [DecidableEq L] in
theorem exists_optimal [Finite L] (hb : 0 ≤ M.budget) : ∃ s, M.Optimal s := by
  let _ := Fintype.ofFinite L
  obtain ⟨s, hs, _, _, hm⟩ := M.attained (P := fun _ ↦ True)
    ⟨∅, by simpa [Fits] using hb, trivial⟩
  exact ⟨s, hs, fun t ht ↦ hm t ht trivial⟩

omit [DecidableEq L] in
/-- Exact funding test, allowing all other labs to adjust on either branch. -/
theorem fund_iff {P : Finset L → Prop} (yes : ∃ s, M.Fits s ∧ P s)
    (no : ∃ s, M.Fits s ∧ ¬ P s) :
    (∃ s, M.Optimal s ∧ P s) ↔ M.best (fun s ↦ ¬ P s) ≤ M.best P := by
  obtain ⟨s, hs, ps, es, ms⟩ := M.attained yes
  obtain ⟨t, ht, _, et, mt⟩ := M.attained (P := fun s ↦ ¬ P s) no
  rw [← es, ← et]
  constructor
  · rintro ⟨u, hu, pu⟩
    exact (hu.2 t ht).trans (ms u hu.1 pu)
  · intro h
    refine ⟨s, ⟨hs, fun u hu ↦ ?_⟩, ps⟩
    by_cases p : P u
    · exact ms u hu p
    · exact (mt u hu p).trans h
omit [DecidableEq L] in
/-- A strict advantage forces the event in every optimum. With zero
incumbents use the event that the field count is positive. -/
theorem required_iff {P : Finset L → Prop} (yes : ∃ s, M.Fits s ∧ P s)
    (no : ∃ s, M.Fits s ∧ ¬ P s) :
    (∀ s, M.Optimal s → P s) ↔ M.best (fun s ↦ ¬ P s) < M.best P := by
  have e := M.fund_iff (P := fun s ↦ ¬ P s) no
    (by simpa only [not_not] using yes)
  simp only [not_not] at e
  rw [← not_le, ← e]
  simp


/-- Standalone success chance for one lab. -/
noncomputable def chance (i : L) := M.v (M.fieldOf i) * (1 - M.q (M.fieldOf i))

/-- Welfare gap after optimizing all other decisions. -/
noncomputable def gap (i : L) :=
  M.best (fun s ↦ i ∈ s) - M.best (fun s ↦ i ∉ s)

/-- Posted amount paid upon this lab's own success. A negative gross
contribution is truncated at zero. -/
noncomputable def prize (i : L) := max 0 (M.cost i + M.gap i) / M.chance i

/-- Each lab compares expected profit with its zero outside option. No
feasibility condition is imposed on the resulting set of acceptances. -/
def Accepts (award : L → ℝ) (s : Finset L) :=
  ∀ i, (i ∈ s → M.cost i ≤ award i * M.chance i) ∧
    (i ∉ s → award i * M.chance i ≤ M.cost i)

/-- Independent decisions at the proposed prizes. -/
def Response := M.Accepts M.prize

/-- Conditions for meaningful independent participation comparisons. -/
structure Regular : Prop where
  budget : 0 ≤ M.budget
  fits : ∀ i, M.resource i ≤ M.budget
  positive : ∀ i, 0 < M.cost i
  possible : ∀ i, 0 < M.chance i

omit [DecidableEq L] in
theorem prize_nonneg (h : M.Regular) (i : L) : 0 ≤ M.prize i :=
  div_nonneg (le_max_left _ _) (h.possible i).le

omit [DecidableEq L] in
/-- Expected private profit preserves both signs and all exact ties. -/
theorem profit (h : M.Regular) (i : L) :
    M.prize i * M.chance i - M.cost i = max (-M.cost i) (M.gap i) := by
  unfold prize
  rw [div_mul_cancel₀ _ (h.possible i).ne', ← max_sub_sub_right, zero_sub, add_sub_cancel_left]

omit [DecidableEq L] in
/-- Each lab can independently choose exactly the actions supported by
some global optimum. The witnessing optimum may differ across labs. -/
theorem response_iff (h : M.Regular) (s : Finset L) :
    M.Response s ↔ ∀ i, ∃ t, M.Optimal t ∧ (i ∈ s ↔ i ∈ t) := by
  unfold Response Accepts
  refine forall_congr' fun i ↦ ?_
  have incl : ∃ s, M.Fits s ∧ i ∈ s :=
    ⟨{i}, by simpa [Fits] using h.fits i, by simp⟩
  have excl : ∃ s, M.Fits s ∧ i ∉ s :=
    ⟨∅, by simpa [Fits] using h.budget, by simp⟩
  have plus := M.fund_iff (P := fun t ↦ i ∈ t) incl excl
  have minus := M.fund_iff (P := fun t ↦ i ∉ t) excl
    (by simpa only [not_not] using incl)
  simp only [not_not] at minus
  have pos := h.positive i
  have eq := M.profit h i
  unfold gap at eq
  by_cases hi : i ∈ s
  · simp only [hi, true_implies, not_true_eq_false, false_implies, and_true,
      true_iff, plus]
    rw [← sub_nonneg, eq, le_max_iff]
    constructor
    · rintro (a | a) <;> linarith
    · exact fun a ↦ Or.inr (sub_nonneg.mpr a)
  · simp only [hi, false_implies, not_false_eq_true, true_implies, true_and,
      false_iff, minus]
    rw [← sub_nonpos, eq, max_le_iff]
    exact ⟨fun a ↦ sub_nonpos.mp a.2, fun a ↦ ⟨by linarith, sub_nonpos.mpr a⟩⟩

omit [DecidableEq L] in
/-- Every efficient portfolio is supportable, even under ties. -/
theorem supports (h : M.Regular) {s : Finset L} (hs : M.Optimal s) : M.Response s :=
  (M.response_iff h s).mpr fun _ ↦ ⟨s, hs, Iff.rfl⟩

omit [DecidableEq L] in
/-- Exact full implementation criterion. Every independent combination
of individually optimal decisions must itself be optimal. -/
theorem implements_iff (h : M.Regular) :
    (∀ s, M.Response s → M.Optimal s) ↔
      ∀ s, (∀ i, ∃ t, M.Optimal t ∧ (i ∈ s ↔ i ∈ t)) → M.Optimal s := by
  simp_rw [M.response_iff h]

omit [DecidableEq L] in
/-- Under uniqueness the posted prizes select precisely the efficient set. -/
theorem unique_response (h : M.Regular) {s : Finset L} (hs : M.Optimal s)
    (hu : ∀ t, M.Optimal t → t = s) (u : Finset L) :
    M.Response u ↔ u = s := by
  constructor
  · intro r
    ext i
    obtain ⟨t, ht, e⟩ := (M.response_iff h u).mp r i
    rwa [hu t ht] at e
  · rintro rfl
    exact M.supports h hs

omit [DecidableEq L] in
/-- If any fixed per-lab awards can reproduce exactly the efficient
correspondence, the pivot schedule does so. The converse uses that schedule.
This concerns all optima, without a coordinator selecting a tie-break. -/
theorem prizes_iff (h : M.Regular) :
    (∃ award : L → ℝ, ∀ s, M.Accepts award s ↔ M.Optimal s) ↔
      ∀ s, M.Response s → M.Optimal s := by
  constructor
  · rintro ⟨award, exactness⟩ s r
    apply (exactness s).mp
    intro i
    obtain ⟨t, ht, same⟩ := (M.response_iff h s).mp r i
    have a := (exactness t).mpr ht i
    rw [same]
    exact a
  · exact fun full ↦ ⟨M.prize, fun s ↦ ⟨full s, M.supports h⟩⟩

omit [Fintype L] in
/-- Two efficient plans that cannot be combined rule out exact implementation
by any fixed independent prizes. -/
theorem conflict {s t : Finset L} (hs : M.Optimal s) (ht : M.Optimal t)
    (bad : ¬ M.Fits (s ∪ t)) :
    ¬ ∃ award : L → ℝ, ∀ u, M.Accepts award u ↔ M.Optimal u := by
  rintro ⟨award, e⟩
  apply bad
  suffices M.Accepts award (s ∪ t) from ((e _).mp this).1
  intro i
  have a := (e s).mpr hs i
  have b := (e t).mpr ht i
  rw [Finset.mem_union]
  exact ⟨fun h ↦ h.elim a.1 b.1, fun h ↦ a.2 fun hi ↦ h (.inl hi)⟩

end Market

end MathEconLibExamples.FieldPortfolio
