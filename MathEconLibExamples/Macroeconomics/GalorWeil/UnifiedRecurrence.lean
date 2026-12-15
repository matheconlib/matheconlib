/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBook
public import MathEconLibExamples.Macroeconomics.GalorWeil.Modern

/-!
# After schooling begins, what can a slowdown mean?

Take a viable path with an onset from uneducated parents. Under joint weak
monotonicity of innovation, every zero investment requires population below
its onset level. If the subsistence corner has become impossible, permanent
zero investment would instead imply geometric population expansion.
Thus innovation exceeds the cutoff arbitrarily late. This leaves room for
long slowdowns and does not imply a positive lower bound at every date.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBook
open Filter Topology

variable {P : Model} {b : ℝ} {r : ℕ → State} {i : ℕ}

/-- Eventual zero investment would force a joint corner arbitrarily late.
The clock T need not be the onset date. -/
theorem recurring_corner (h : BookAssumptions P) (hc : SchoolCutoff P b)
    (ho : InnovationOrder P) (hv : ∀ t, viable P (r t))
    (hs : ∀ t, r (t + 1) = step P (r t))
    (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e)
    (hz : ∀ᶠ t in atTop, school P (r t) = 0) (T : ℕ) :
    ∃ t ≥ T, AtMalthusianCorner P (r t) := by
  by_contra hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz
  have hi' : 0 < school P (r i) := by simpa only [hs i, step] using hi
  have hq := h.regular.2.2.2.2.2.1
  have grow : 1 < P.γ / P.q := (one_lt_div hq).mpr h.cheap
  have hL : Tendsto (fun t => (r t).L) atTop atTop := by
    refine tendsto_of_eventual_expand_or_reset (fun t => (hv t).2.2.2.1) grow ?_
    intro B _
    refine ⟨max (N + 1) T, ?_⟩
    intro t ht
    obtain ⟨htn, htt⟩ := max_le_iff.mp ht
    have hadult : (r t).e = 0 := by
      cases t with
      | zero => exact (Nat.not_succ_le_zero N htn).elim
      | succ j =>
        rw [hs j]
        exact hN j (Nat.le_of_succ_le_succ htn)
    have hchild := hN t (Nat.le_trans (Nat.le_succ N) htn)
    have hhigh : frontier P ≤ z P (r t) := by
      by_contra! hlow
      exact hn ⟨t, htt, hv t, hadult, consumption_at_floor h.regular (hv t) hlow.le, hchild⟩
    have hborn := fertility_high h (hv t) hhigh
    rw [hchild, add_zero] at hborn
    apply (min_le_left _ _).trans
    rw [hs t]
    change _ ≤ births P (r t) * (r t).L
    rw [hborn]
  obtain ⟨t, ht, ht'⟩ := ((hL.eventually (eventually_ge_atTop (r i).L)).and hz).exists
  exact (school_relapse_requires_scale_loss h.regular ho hc (hv i) (hv t) he hi' ht').not_ge ht

/-- A sufficient technology stock rules out terminal stagnation as well as
the joint corner, given the scale channel and below-share cost of a child. -/
theorem repeated_innovation (h : BookAssumptions P) {T : ℕ} {X : ℝ} {A : ℕ → ℝ}
    (hb : 0 ≤ b) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hh : ∀ g : ℝ, 0 ≤ g → g ≤ b → P.h 0 b ≤ P.h 0 g)
    (hv : ∀ t, viable P (r t)) (hs : ∀ t, r (t + 1) = step P (r t))
    (ha : ∀ t, A (t + 1) = nextTechnology P (r t) (A t))
    (h0 : (r 0).x = resources (A 0) X (r 0).L)
    (hit : i < T) (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e)
    (hA : lowResourceCeiling P b * (r i).L ≤ A T * X) :
    ∀ J : ℕ, ∃ t ≥ J, b < rate P (r t) := by
  have hex := permanent_escape h hb hc ho hh hv hs ha h0 hit he hi hA
  intro J
  by_contra hn
  have hz : ∀ᶠ t in atTop, school P (r t) = 0 := by
    refine eventually_atTop.2 ⟨J, fun t ht => ?_⟩
    have hg : 0 ≤ rate P (r t) := h.regular.2.2.2.2.2.2.2.2.2 _ _ (hv t).1 (hv t).2.2.2.1
    exact (hc _ hg).mpr (le_of_not_gt fun hgt => hn ⟨t, ht, hgt⟩)
  obtain ⟨t, ht, hcorner⟩ := recurring_corner h hc ho hv hs he hi hz T
  exact hex t ht hcorner

theorem cannot_vanish (hb : 0 < b) (h : ∀ J : ℕ, ∃ t ≥ J, b < rate P (r t)) :
    ¬ Tendsto (fun t => rate P (r t)) atTop (𝓝 0) := by
  intro ht
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ht.eventually_lt_const hb)
  obtain ⟨t, ht', hhigh⟩ := h J
  exact hhigh.not_ge (hJ t ht').le

end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBook
