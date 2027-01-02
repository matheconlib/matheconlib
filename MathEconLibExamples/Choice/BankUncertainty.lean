/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.RobustBankCapital
public import Mathlib.Data.Finset.Max

/-!
# The price of committing bank capital before observing the shock

A reserve can either be placed irrevocably at individual banks or held centrally
and allocated after observing cash. Both policies must meet every stress test.
The premium vanishes exactly when a single state realizes every bank's peak.
The multiplicative bounds below also apply when the adaptive budget is zero.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.BankUncertainty

open InterbankClearing ContagionCapital RobustBankCapital

variable {S I : Type*} [Fintype S] [Nonempty S] [Fintype I]

/-- Peak funding relative to the worst state total. Count only banks with
positive peak demand for the second bound. -/
theorem peak_cost (x : S → I → ℝ) (nn : ∀ s i, 0 ≤ x s i) (w : S)
    (worst : ∀ s, ∑ i, x s i ≤ ∑ i, x w i) :
    let A := ∑ i, x w i
    let R := ∑ i, peak x i
    A ≤ R ∧ R - A = (∑ i, (peak x i - x w i)) ∧
      (R = A ↔ ∃ s, ∀ i, x s i = peak x i) ∧
      R ≤ Fintype.card S * A ∧
      R ≤ (Finset.univ.filter fun i => 0 < peak x i).card * A := by
  intro A R
  have le (s) : ∑ i, x s i ≤ R := Finset.sum_le_sum fun i _ => le_peak x s i
  refine ⟨le w, (Finset.sum_sub_distrib (peak x) (x w)).symm, ⟨fun h => ⟨w, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun i =>
      (Finset.sum_eq_sum_iff_of_le fun j _ => le_peak x w j).mp h.symm i (Finset.mem_univ i)
  · rintro ⟨s, hs⟩
    exact le_antisymm (by simpa only [hs] using worst s) (le w)
  · calc
      R ≤ ∑ i, ∑ s, x s i := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨s, h⟩ := peak_eq x i
        exact h.le.trans (Finset.single_le_sum (fun t _ => nn t i) (Finset.mem_univ s))
      _ = ∑ s, ∑ i, x s i := Finset.sum_comm
      _ ≤ ∑ _s : S, A := Finset.sum_le_sum fun s _ => worst s
      _ = _ := by simp
  · let active := Finset.univ.filter fun i => 0 < peak x i
    calc
      R = ∑ i ∈ active, peak x i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i hi hn
        exact le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩))
          ((nn w i).trans (le_peak x w i))
      _ ≤ ∑ _i ∈ active, A := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨s, h⟩ := peak_eq x i
        exact h.le.trans ((Finset.single_le_sum (fun j _ => nn s j)
          (Finset.mem_univ i)).trans (worst s))
      _ = _ := by simp [active]

/-- The budget can be allocated after learning the state. -/
def adaptive (share : I → I → ℝ) (face floor : I → ℝ) (cash : S → I → ℝ) (B : ℝ) : Prop :=
  ∀ s, ∃ c, safe share face (cash s) floor c ∧ (∑ i, c i) ≤ B

/-- Both capital thresholds, their exact difference, the common-peak test for
zero premium, and two upper bounds. No distribution on the stress menu is needed. -/
theorem price (share : I → I → ℝ) (face floor : I → ℝ) (cash : S → I → ℝ)
    (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    (he : ∀ s i, 0 ≤ cash s i) (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i)
    (binary : ∀ i, floor i = 0 ∨ floor i = face i) :
    ∃ (p : S → I → ℝ) (w : S), (∀ s, clears share face (cash s) floor (p s)) ∧
      let x := fun s => injection share (cash s) floor (p s)
      let A := ∑ i, x w i
      let R := ∑ i, peak x i
      (∀ B, A ≤ B ↔ adaptive share face floor cash B) ∧
      (∀ B, R ≤ B ↔ ∃ c, protects share face floor cash c ∧ (∑ i, c i) ≤ B) ∧
      A ≤ R ∧ R - A = (∑ i, (peak x i - x w i)) ∧
      (R = A ↔ ∃ s, ∀ i, x s i = peak x i) ∧
      R ≤ Fintype.card S * A ∧
      R ≤ (Finset.univ.filter fun i => 0 < peak x i).card * A := by
  choose p hp _ threshold using fun s =>
    minimum_capital share face (cash s) floor hs outside (he s) bounds
  let x := fun s => injection share (cash s) floor (p s)
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun s => ∑ i, x s i)
    Finset.univ_nonempty
  have worst (s) := hw s (Finset.mem_univ s)
  refine ⟨p, w, hp, fun B => ?_,
    (minimum_reserve share face floor cash hs outside he bounds binary hp).2.1,
    peak_cost x (fun _ _ => le_max_left _ _) w worst⟩
  exact ⟨fun h s => (threshold s B).mp ((worst s).trans h),
    fun h => (threshold w B).mpr (h w)⟩

/-- One different bank loses its unit of cash in each state. One mobile unit
suffices, whereas placing capital in advance requires one unit per bank. -/
theorem rotating_loss (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] (B : ℝ) :
    let cash := fun s i : I => if i = s then (0 : ℝ) else 1
    (adaptive 0 1 1 cash B ↔ 1 ≤ B) ∧
      ((∃ c, protects 0 1 1 cash c ∧ (∑ i, c i) ≤ B) ↔ (Fintype.card I : ℝ) ≤ B) := by
  intro cash
  have hs (j i : I) : 0 ≤ (0 : I → I → ℝ) j i := le_rfl
  have out (j : I) : ∑ i, (0 : I → I → ℝ) j i < 1 := by simp
  have he (s i) : 0 ≤ cash s i := by unfold cash; split <;> simp
  have hp (s : I) : clears 0 1 (cash s) 1 1 := by
    refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, funext fun i => ?_⟩
    exact min_eq_left (le_max_left _ _)
  let x := fun s => injection 0 (cash s) 1 1
  have entry (s i : I) : x s i = if i = s then 1 else 0 := by
    by_cases h : i = s <;> simp [x, injection, receipts, cash, h]
  have high (i) : peak x i = 1 := by
    obtain ⟨s, h⟩ := peak_eq x i
    refine le_antisymm (by rw [h, entry]; split <;> simp) ?_
    simpa [entry] using le_peak x i i
  have one (s) : (∃ c, safe 0 1 (cash s) 1 c ∧ (∑ i, c i) ≤ B) ↔ 1 ≤ B := by
    rw [all_banks 0 1 (cash s) hs out (he s) (fun _ => zero_le_one)]
    change (∑ i, x s i) ≤ B ↔ _
    simp [entry]
  constructor
  · exact ⟨fun h => (one (Classical.arbitrary I)).mp (h _), fun h s => (one s).mpr h⟩
  · rw [← (minimum_reserve 0 1 1 cash hs out he (fun _ => ⟨zero_le_one, le_rfl⟩)
      (fun _ => Or.inr rfl) hp).2.1 B]
    change (∑ i, peak x i) ≤ B ↔ _
    simp [high]

end MathEconLib.Examples.Choice.BankUncertainty
