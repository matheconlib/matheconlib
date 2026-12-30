/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Cut and choose from bundle rankings

Two agents divide a finite set of indivisible items. A cut is a bundle and its complement,
so every item is assigned once and either side may be empty. The cutter maximizes over bundles
ranked weakly below their complements. This menu contains a worse side of every cut, including
both sides of a tie. The chooser takes a best side and the cutter keeps the rest.

* `exists_ordinal_rules` selects both moves from weak rankings, without cardinal weights.
* `maximin_of_cut_and_choose` certifies every such selection for all compatible utilities.
  Each benchmark is the maximum, over cuts, of the utility of the worse side. The chooser
  also gets at least half of total utility.

## Source and scope

For the maximin-share benchmark, see Eric Budish (2011), *The Combinatorial Assignment
Problem: Approximate Competitive Equilibrium from Equal Incomes*, Journal of Political
Economy 119(6), 1061–1103, [DOI](https://doi.org/10.1086/664613).

Yuanhongde Wang (2026), *Exact Distortion and Query Complexity Bounds for Comparison-Based
Fair Division*, §2, Proposition 2 (Two agents), [DOI](https://doi.org/10.5281/zenodo.24963154).
The [companion Lean development](https://github.com/zianyan233/comparison-based-mms-distortion)
already proves distortion one for goods and chores. This ports the allocation argument from
`CompMMS.TwoAgents` in `lean/EndToEnd.lean` (revision `7824d3e16f98`).

Use additive values for goods and negated additive costs for chores. In the latter case the
worse utility is the negative of the larger cost. Only the chooser's half-share argument
needs additivity; the cutter's bound uses just representation. The inequalities do not require
a sign restriction or division by a share. This example does not formalize the paper's loss
ratios, query complexity or results for more agents. Existence is not an executable algorithm.
-/

public section

namespace MathEconLib.Choice.Examples.OrdinalCutAndChoose

open MathEconLib.Preferences

/-- The cut uses only the cutter's ranking. The reply uses the chooser's ranking and the cut.
Both selection rules are fixed before considering any cardinal representations. -/
theorem exists_ordinal_rules (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ (cut : CompletePreference (Finset I) → Finset I)
      (pick : CompletePreference (Finset I) → Finset I → Finset I),
      (∀ P : CompletePreference (Finset I), cut P ∈ maximizers P {S | P.le S Sᶜ}) ∧
      (∀ (Q : CompletePreference (Finset I)) S, pick Q S ∈ maximizers Q {S, Sᶜ}) := by
  have cuts (P : CompletePreference (Finset I)) :
      (maximizers P {S | P.le S Sᶜ}).Nonempty := by
    apply maximizers_nonempty_of_finite P (Set.toFinite _)
    rcases P.total ∅ ∅ᶜ with h | h
    · exact ⟨∅, h⟩
    · exact ⟨∅ᶜ, by simpa only [Set.mem_ofPred_eq, compl_compl] using h⟩
  have picks (Q : CompletePreference (Finset I)) (S : Finset I) :
      (maximizers Q {S, Sᶜ}).Nonempty :=
    maximizers_nonempty_of_finite Q (Set.toFinite _) ⟨S, Set.mem_insert _ _⟩
  exact ⟨fun P ↦ (cuts P).choose, fun Q S ↦ (picks Q S).choose,
    fun P ↦ (cuts P).choose_spec, fun Q S ↦ (picks Q S).choose_spec⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For every optimal cut and every best response, the remaining side meets the cutter's
maximin share. The chooser's additive utility is at least half the total, which in turn
dominates the chooser's maximin share. The same choices work across representations. -/
theorem maximin_of_cut_and_choose {P Q : CompletePreference (Finset I)} {S B : Finset I}
    (hcut : S ∈ maximizers P {T | P.le T Tᶜ}) (hpick : B ∈ maximizers Q {S, Sᶜ})
    {u : Finset I → ℝ} (hu : P.IsRepresentedBy u)
    {w : I → ℝ} (hw : Q.IsRepresentedBy (fun T ↦ ∑ i ∈ T, w i)) :
    (⨆ T, min (u T) (u Tᶜ)) ≤ u Bᶜ ∧
    (⨆ T : Finset I, min (∑ i ∈ T, w i) (∑ i ∈ Tᶜ, w i)) ≤ (∑ i, w i) / 2 ∧
    (∑ i, w i) / 2 ≤ ∑ i ∈ B, w i := by
  obtain ⟨hS, hbest⟩ := hu.mem_maximizers_iff.mp hcut
  obtain ⟨hB, hchoose⟩ := hw.mem_maximizers_iff.mp hpick
  refine ⟨?_, ?_, ?_⟩
  · have hkeep : u S ≤ u Bᶜ := by
      rcases Set.mem_insert_iff.mp hB with rfl | h
      · exact (hu _ _).mp hS
      · rw [Set.mem_singleton_iff.mp h, compl_compl]
    refine le_trans (ciSup_le fun T ↦ ?_) hkeep
    rcases P.total T Tᶜ with h | h
    · exact (min_le_left _ _).trans (hbest h)
    · have hmem : Tᶜ ∈ {X | P.le X Xᶜ} := by
        simpa only [Set.mem_ofPred_eq, compl_compl] using h
      exact (min_le_right _ _).trans (hbest hmem)
  · refine ciSup_le fun T ↦ ?_
    rw [le_div_iff₀ zero_lt_two, mul_two, ← Finset.sum_add_sum_compl T w]
    exact add_le_add (min_le_left _ _) (min_le_right _ _)
  · have hother : Bᶜ ∈ ({S, Sᶜ} : Set (Finset I)) := by
      rcases Set.mem_insert_iff.mp hB with rfl | h
      · simp
      · simp [Set.mem_singleton_iff.mp h]
    have hle : (∑ i ∈ Bᶜ, w i) ≤ ∑ i ∈ B, w i := hchoose hother
    rw [div_le_iff₀ zero_lt_two, mul_two, ← Finset.sum_add_sum_compl B w]
    exact add_le_add le_rfl hle

-- One allocation meets both maximin shares, even when item values have mixed signs.
example (I : Type*) [Fintype I] [DecidableEq I] (v w : I → ℝ) :
    ∃ B : Finset I,
      (⨆ T : Finset I, min (∑ i ∈ T, v i) (∑ i ∈ Tᶜ, v i)) ≤ ∑ i ∈ Bᶜ, v i ∧
      (⨆ T : Finset I, min (∑ i ∈ T, w i) (∑ i ∈ Tᶜ, w i)) ≤ ∑ i ∈ B, w i := by
  obtain ⟨cut, pick, hcut, hpick⟩ := exists_ordinal_rules I
  let P := CompletePreference.ofUtility fun T : Finset I ↦ ∑ i ∈ T, v i
  let Q := CompletePreference.ofUtility fun T : Finset I ↦ ∑ i ∈ T, w i
  have h := maximin_of_cut_and_choose (hcut P) (hpick Q (cut P))
    (u := fun T ↦ ∑ i ∈ T, v i) (Preference.isRepresentedBy_ofUtility _)
    (w := w) (Preference.isRepresentedBy_ofUtility _)
  exact ⟨pick Q (cut P), h.1, h.2.1.trans h.2.2⟩

end MathEconLib.Choice.Examples.OrdinalCutAndChoose
