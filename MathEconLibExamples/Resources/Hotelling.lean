/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.Extraction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The discrete Hotelling rule

In the competitive benchmark of [Hotelling (1931)](https://doi.org/10.1086/254195),
compare selling one unit now with selling later. Here net receipts and positive
accumulation factors are supplied on finite dates. No equilibrium price path is assumed.
Capacity limits would invalidate the unrestricted transfer between active dates.
-/

@[expose] public section

namespace MathEconLibExamples.Extraction

open MathEconLib MathEconLib.Preferences

variable {T : Type*} [Fintype T] {a n q : T → ℝ} {stock : ℝ} {i j : T}

/-- Present value of net receipts, using the accumulation factor from the base date. -/
noncomputable def discounted {ι : Type*} (a n : ι → ℝ) (t : ι) : ℝ := n t / a t

/-- A sale at i rules out a strictly better discounted sale at j. -/
theorem active_le (ha : ∀ t, 0 < a t)
    (h : q ∈ Choice.maximizers (Preference.ofUtility (profit (discounted a n))) (feasible stock))
    (hi : 0 < q i) (j : T) : n j * a i ≤ n i * a j := by
  obtain ⟨r, hr, hu, he⟩ := exists_rent (discounted a n)
  have hm := ((mem_maximizers_iff hr hu he).mp h).2.2 i hi
  exact (div_le_div_iff₀ (ha j) (ha i)).mp ((hu j).trans_eq hm.symm)

/-- Between two active dates the net receipt grows by the gross return R.
For consecutive dates with interest rate b, take R = 1 + b. -/
theorem hotelling (ha : ∀ t, 0 < a t)
    (h : q ∈ Choice.maximizers (Preference.ofUtility (profit (discounted a n))) (feasible stock))
    (hi : 0 < q i) (hj : 0 < q j) {R : ℝ} (hR : a j = R * a i) : n j = R * n i := by
  apply mul_right_cancel₀ (ha i).ne'
  calc
    n j * a i = n i * a j := le_antisymm (active_le ha h hi j) (active_le ha h hj i)
    _ = R * n i * a i := by rw [hR]; ring

/-- The converse for an everywhere-active plan includes the outside option.
Constant discounted receipts alone would allow loss-making extraction. -/
theorem all_active_iff (ha : ∀ t, 0 < a t) (hq : q ∈ feasible stock) (hp : ∀ t, 0 < q t) :
    q ∈ Choice.maximizers (Preference.ofUtility (profit (discounted a n))) (feasible stock) ↔
      ∃ r : ℝ, 0 ≤ r ∧ (0 < r → ∑ t, q t = stock) ∧ ∀ t, n t = r * a t := by
  obtain ⟨s, hs, hu, he⟩ := exists_rent (discounted a n)
  rw [mem_maximizers_iff hs hu he]
  constructor
  · rintro ⟨_, hd, hm⟩
    exact ⟨s, hs, hd, fun t ↦ (div_eq_iff (ha t).ne').mp (hm t (hp t))⟩
  · rintro ⟨r, hr, hd, hm⟩
    have hv (t : T) : discounted a n t = r := (div_eq_iff (ha t).ne').mpr (hm t)
    rcases he with h | ⟨i, hi⟩
    · subst s
      exact ⟨hq, fun h ↦ (lt_irrefl _ h).elim,
        fun t _ ↦ le_antisymm (hu t) (hr.trans_eq (hv t).symm)⟩
    · have hrs := (hv i).symm.trans hi
      rw [← hrs]
      exact ⟨hq, hd, fun t _ ↦ hv t⟩

/-- Selling a unit each period is optimal at 10 percent with net receipts 10 and 11. -/
example : (fun _ : Bool ↦ (1 : ℝ)) ∈ Choice.maximizers (Preference.ofUtility
    (profit (discounted (fun t ↦ if t then 1.1 else 1) (fun t ↦ if t then 11 else 10))))
    (feasible 2) := by
  apply (all_active_iff (by intro t; cases t <;> norm_num)
    (by norm_num [feasible]) (by intro t; norm_num)).mpr
  exact ⟨10, by norm_num, by norm_num, by intro t; cases t <;> norm_num⟩

/-- Raising only the late net receipt to 12 rules out this split. -/
example : (fun _ : Bool ↦ (1 : ℝ)) ∉ Choice.maximizers (Preference.ofUtility
    (profit (discounted (fun t ↦ if t then 1.1 else 1) (fun t ↦ if t then 12 else 10))))
    (feasible 2) := by
  intro h
  have he := active_le (i := false) (by intro t; cases t <;> norm_num) h (by norm_num) true
  norm_num at he

end MathEconLibExamples.Extraction
