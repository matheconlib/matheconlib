/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.DevelopmentFinance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Welfare from additional development capital

A budget change affects feasibility only. Welfare includes operating and project
costs as appropriate, before any separate charge for raising additional capital.
A new portfolio may replace the entire incumbent. See #1755.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.CapitalWelfare

open Finset DevelopmentFinance

variable {A : Type*} {S : Finset A} {c : A → ℝ} (w : A → ℝ) {B : ℝ}

/-- A feasible baseline avoids assigning a welfare value to an empty menu. -/
def Feasible (S : Finset A) (c : A → ℝ) (B : ℝ) : Prop :=
  (S.filter fun i => c i ≤ B).Nonempty

variable (h : Feasible S c B)

/-- Maximum welfare at a feasible appropriation. -/
def value (h : Feasible S c B) : ℝ := (S.filter fun i => c i ≤ B).sup' h w

/-- The maximum has an affordable witness, even for negative welfare. -/
theorem attained : IsGreatest {v | ∃ i ∈ S, c i ≤ B ∧ w i = v} (value w h) := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' (s := S.filter fun i => c i ≤ B) h w
  obtain ⟨hs, hb⟩ := mem_filter.mp hi
  refine ⟨⟨i, hs, hb, he.symm⟩, ?_⟩
  rintro _ ⟨j, hj, hc, rfl⟩
  exact le_sup' w (mem_filter.mpr ⟨hj, hc⟩)

/-- Nonnegative expansion preserves feasibility. -/
theorem expand (h : Feasible S c B) {d : ℝ} (hd : 0 ≤ d) : Feasible S c (B + d) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨hs, hb⟩ := mem_filter.mp hi
  exact ⟨i, mem_filter.mpr ⟨hs, by linarith⟩⟩

variable {d : ℝ}

/-- Exact welfare gain. Zero is available even if no portfolio enters.
Only bills in the half-open interval (B, B+d] can give a positive gain. -/
theorem gain (hd : 0 ≤ d) :
    IsGreatest {v | v = 0 ∨ ∃ i ∈ S, B < c i ∧ c i ≤ B + d ∧ w i - value w h = v}
      (value w (expand h hd) - value w h) := by
  obtain ⟨i, hi, hc, he⟩ := (attained w (expand h hd)).1
  obtain ⟨j, hj, hjc, hje⟩ := (attained w h).1
  have hn := (attained w (expand h hd)).2 ⟨j, hj, by linarith, hje⟩
  constructor
  · rcases le_or_gt (c i) B with hb | hb
    · exact Or.inl (sub_eq_zero.mpr (le_antisymm ((attained w h).2 ⟨i, hi, hb, he⟩) hn))
    · exact Or.inr ⟨i, hi, hb, hc, by rw [he]⟩
  · rintro v (rfl | ⟨k, hk, _, hkc, rfl⟩)
    · exact sub_nonneg.mpr hn
    · have hu : w k ≤ value w (expand h hd) :=
        (attained w (expand h hd)).2 ⟨k, hk, hkc, rfl⟩
      linarith

/-- Invert any upward closed welfare goal missed at baseline. The cheapest
qualifying portfolio gives a strictly positive, attained capital threshold. -/
theorem crossing (P : ℝ → Prop) (up : ∀ x y, x ≤ y → P x → P y)
    (miss : ¬ P (value w h)) (possible : ∃ i ∈ S, P (w i)) :
    ∃ i ∈ S, P (w i) ∧ B < c i ∧ ∀ e : ℝ, ∀ he : 0 ≤ e,
      P (value w (expand h he)) ↔ c i - B ≤ e := by
  classical
  obtain ⟨j, hj, hp⟩ := possible
  obtain ⟨i, hi, hm⟩ := (S.filter fun k => P (w k)).exists_min_image c
    ⟨j, mem_filter.mpr ⟨hj, hp⟩⟩
  obtain ⟨hs, hv⟩ := mem_filter.mp hi
  refine ⟨i, hs, hv, lt_of_not_ge fun hb =>
    miss (up _ _ ((attained w h).2 ⟨i, hs, hb, rfl⟩) hv), fun e he => ?_⟩
  constructor
  · intro hx
    obtain ⟨k, hk, hc, hw⟩ := (attained w (expand h he)).1
    have hu := hm k (mem_filter.mpr ⟨hk, hw.symm ▸ hx⟩)
    linarith
  · intro hx
    exact up _ _ ((attained w (expand h he)).2 ⟨i, hs, by linarith, rfl⟩) hv

/-- The first strictly productive increase can be purchased exactly. -/
theorem first_gain (possible : ∃ i ∈ S, value w h < w i) :
    ∃ i ∈ S, value w h < w i ∧ B < c i ∧ ∀ e : ℝ, ∀ he : 0 ≤ e,
      value w h < value w (expand h he) ↔ c i - B ≤ e :=
  crossing w h (value w h < ·) (fun _ _ hu hx => hx.trans_le hu)
    (lt_irrefl _) possible

/-- Minimum capital to achieve a specified positive gain. -/
theorem target {t : ℝ} (ht : 0 < t) (possible : ∃ i ∈ S, value w h + t ≤ w i) :
    ∃ i ∈ S, value w h + t ≤ w i ∧ B < c i ∧ ∀ e : ℝ, ∀ he : 0 ≤ e,
      value w h + t ≤ value w (expand h he) ↔ c i - B ≤ e :=
  crossing w h (value w h + t ≤ ·) (fun _ _ hu hx => hx.trans hu)
    (by linarith) possible

/-- With any nondecreasing financing charge, an optimal expansion equals
a portfolio shortfall. The selected portfolio remains optimal after expanding. -/
theorem optimal_expansion (charge : ℝ → ℝ) (mono : Monotone charge) :
    ∃ i ∈ S, ∃ e : ℝ, ∃ he : 0 ≤ e, e = max 0 (c i - B) ∧
      w i = value w (expand h he) ∧
      ∀ x : ℝ, ∀ hx : 0 ≤ x, value w (expand h hx) - charge x ≤ w i - charge e := by
  obtain ⟨j, hj, _, _⟩ := (attained w h).1
  obtain ⟨i, hi, hm⟩ := S.exists_max_image
    (fun k => w k - charge (max 0 (c k - B))) ⟨j, hj⟩
  let e := max 0 (c i - B)
  have he : 0 ≤ e := le_max_left _ _
  have bound (x : ℝ) (hx : 0 ≤ x) : value w (expand h hx) - charge x ≤ w i - charge e := by
    obtain ⟨k, hk, hc, hw⟩ := (attained w (expand h hx)).1
    have hu := mono (max_le hx (show c k - B ≤ x by linarith))
    rw [← hw]
    exact (sub_le_sub le_rfl hu).trans (hm k hk)
  refine ⟨i, hi, e, he, rfl, le_antisymm ?_ ?_, bound⟩
  · have hu : c i - B ≤ e := le_max_right _ _
    exact (attained w (expand h he)).2 ⟨i, hi, by linarith, rfl⟩
  · linarith [bound e he]

/-- Exact donor gains for independent programs. A new portfolio must
be financeable at the expanded appropriation and impossible at baseline. -/
theorem donor_gain {K : Type*} [Finite K] {P : K → ℝ → Prop} {m : K → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i x, P i x ↔ m i ≤ x)
    (u : Finset K → ℝ) (hb : 0 ≤ B) (hd : 0 ≤ d) :
    ∃ v₀ v₁ : ℝ,
      IsGreatest {v | ∃ R, Financed P R B ∧ u R = v} v₀ ∧
      IsGreatest {v | ∃ R, Financed P R (B + d) ∧ u R = v} v₁ ∧
      IsGreatest {v | v = 0 ∨ ∃ R, ¬Financed P R B ∧ Financed P R (B + d) ∧
        u R - v₀ = v} (v₁ - v₀) := by
  classical
  let := Fintype.ofFinite K
  let C := fun R : Finset K => ∑ i ∈ R, m i
  have h₀ : Feasible univ.powerset C B :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [C] using hb⟩⟩
  refine ⟨value u h₀, value u (expand h₀ hd), ?_, ?_, ?_⟩
  · simpa only [financed_iff hm hp, mem_powerset, subset_univ, true_and, C] using attained u h₀
  · simpa only [financed_iff hm hp, mem_powerset, subset_univ, true_and, C] using
      attained u (expand h₀ hd)
  · simpa only [financed_iff hm hp, mem_powerset, subset_univ, true_and, C, not_le] using
      gain u h₀ hd

/-! ## A binding budget with a flat interval and a jump -/

private def need (i : Bool) : ℝ := if i then 10 else 8
private def benefit (i : Bool) : ℝ := if i then 12 else 5

private theorem base : Feasible univ need 8 :=
  ⟨false, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩

private theorem initial : value benefit base = 5 := by
  obtain ⟨i, _, hc, he⟩ := (attained benefit base).1
  cases i
  · exact he.symm
  · norm_num [need] at hc

/-- The incumbent uses all eight units. Even a positive increase has zero
value below two. Equality at two releases seven units of welfare. -/
private theorem jump (hd : 0 ≤ d) :
    value benefit (expand base hd) - value benefit base = if 2 ≤ d then 7 else 0 := by
  have hg := gain benefit base hd
  split
  · rename_i h₂
    apply le_antisymm
    · rcases hg.1 with hz | ⟨i, _, hc, _, he⟩
      · linarith
      · rw [← he, initial]
        cases i <;> norm_num [benefit]
    · exact hg.2 (Or.inr ⟨true, mem_univ _, by norm_num [need],
        by norm_num [need]; linarith, by rw [initial]; norm_num [benefit]⟩)
  · rename_i h₂
    rcases hg.1 with hz | ⟨i, _, hc, hu, _⟩
    · exact hz
    · cases i
      · norm_num [need] at hc
      · norm_num [need] at hu
        linarith

end MathEconLib.Examples.CapitalWelfare
