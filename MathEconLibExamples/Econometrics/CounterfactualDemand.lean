/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum

/-!
# Sharp counterfactual demand identification

An observed price grid determines a class of nonnegative, nonincreasing demand
schedules with a common slope bound. The two directed finite envelopes are
admissible, and clamping a constant between them realizes every intermediate
counterfactual value. This is a deterministic identification example, not an
estimator, causal inference result, or demand rationalization theorem.

The construction is an order-constrained variant of the classical
McShane–Whitney Lipschitz extension method. No cardinal-invariant theorem is
used. This AI-assisted research prototype is for fork-local review only.
-/

namespace MathEconLib.HiddenGrowth

@[expose] public section

noncomputable section

/-- Directed price distance: moving to a higher price can decrease demand. -/
def posGap (x y : ℝ) : ℝ := max (y - x) 0

theorem posGap_nonneg (x y : ℝ) : 0 ≤ posGap x y := le_max_right _ _

theorem posGap_of_le {x y : ℝ} (h : x ≤ y) : posGap x y = y - x :=
  max_eq_left (sub_nonneg.mpr h)

theorem posGap_of_ge {x y : ℝ} (h : y ≤ x) : posGap x y = 0 :=
  max_eq_right (sub_nonpos.mpr h)

theorem posGap_triangle (x y z : ℝ) :
    posGap x z ≤ posGap x y + posGap y z := by
  unfold posGap
  apply max_le_iff.mpr
  constructor
  · linarith [le_max_left (y - x) (0 : ℝ), le_max_left (z - y) (0 : ℝ)]
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem scaled_triangle (L : ℝ) (hL : 0 ≤ L) (x y z : ℝ) :
    L * posGap x z ≤ L * posGap x y + L * posGap y z := by
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (posGap_triangle x y z) hL

/-- Equivalent to nonincreasing demand and a Lipschitz bound when L is nonnegative. -/
def BoundedSlope (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, f x ≤ f y + L * posGap x y

theorem BoundedSlope.antitone {L : ℝ} {f : ℝ → ℝ} (hf : BoundedSlope L f) :
    Antitone f := by
  intro x y hxy
  simpa only [posGap_of_ge hxy, mul_zero, add_zero] using hf y x

theorem BoundedSlope.ordered_drop {L : ℝ} {f : ℝ → ℝ} (hf : BoundedSlope L f)
    {x y : ℝ} (hxy : x ≤ y) : f x - f y ≤ L * (y - x) := by
  have h := hf x y
  rw [posGap_of_le hxy] at h
  linarith

theorem BoundedSlope.max {L : ℝ} {f g : ℝ → ℝ} (hf : BoundedSlope L f)
    (hg : BoundedSlope L g) : BoundedSlope L (fun x => max (f x) (g x)) := by
  intro x y
  apply max_le_iff.mpr
  constructor
  · exact (hf x y).trans (add_le_add_right (le_max_left _ _) _)
  · exact (hg x y).trans (add_le_add_right (le_max_right _ _) _)

theorem BoundedSlope.min {L : ℝ} {f g : ℝ → ℝ} (hf : BoundedSlope L f)
    (hg : BoundedSlope L g) : BoundedSlope L (fun x => min (f x) (g x)) := by
  intro x y
  change min (f x) (g x) ≤ min (f y) (g y) + L * posGap x y
  rcases le_total (f y) (g y) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (hf x y)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (hg x y)

/-- Exact observations and directed pairwise consistency. -/
def Consistent (S : Finset ℝ) (q : ℝ → ℝ) (L : ℝ) : Prop :=
  (∀ s ∈ S, 0 ≤ q s) ∧
  (∀ s ∈ S, ∀ t ∈ S, q s ≤ q t + L * posGap s t)

/-- A demand schedule compatible with the observed quantities. -/
def Admissible (S : Finset ℝ) (q : ℝ → ℝ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ BoundedSlope L f ∧ (∀ s ∈ S, f s = q s)

/-- Pointwise least compatible schedule, given consistent nonempty data. -/
def lowerEnvelope (S : Finset ℝ) (hs : S.Nonempty) (q : ℝ → ℝ) (L x : ℝ) : ℝ :=
  max 0 (S.sup' hs (fun s => q s - L * posGap s x))

/-- Pointwise greatest compatible schedule, given consistent nonempty data. -/
def upperEnvelope (S : Finset ℝ) (hs : S.Nonempty) (q : ℝ → ℝ) (L x : ℝ) : ℝ :=
  S.inf' hs (fun s => q s + L * posGap x s)

theorem lowerEnvelope_admissible (S : Finset ℝ) (hs : S.Nonempty)
    (q : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hc : Consistent S q L) :
    Admissible S q L (lowerEnvelope S hs q L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact le_max_left _ _
  · intro x y
    unfold lowerEnvelope
    apply max_le_iff.mpr
    constructor
    · exact add_nonneg (le_max_left _ _) (mul_nonneg hL (posGap_nonneg x y))
    · apply Finset.sup'_le hs _
      intro s hm
      have ht : q s - L * posGap s y ≤ lowerEnvelope S hs q L y :=
        (Finset.le_sup' (fun t => q t - L * posGap t y) hm).trans (le_max_right _ _)
      change q s - L * posGap s x ≤ lowerEnvelope S hs q L y + L * posGap x y
      linarith [scaled_triangle L hL s x y]
  · intro s hm
    unfold lowerEnvelope
    apply le_antisymm
    · apply max_le_iff.mpr
      refine ⟨hc.1 s hm, ?_⟩
      apply Finset.sup'_le hs _
      intro t ht
      linarith [hc.2 t ht s hm]
    · have h := Finset.le_sup' (fun t => q t - L * posGap t s) hm
      simp only [posGap_of_le (le_refl s), sub_self, mul_zero, sub_zero] at h
      exact h.trans (le_max_right _ _)

theorem upperEnvelope_admissible (S : Finset ℝ) (hs : S.Nonempty)
    (q : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hc : Consistent S q L) :
    Admissible S q L (upperEnvelope S hs q L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold upperEnvelope
    apply Finset.le_inf' hs _
    intro s hm
    exact add_nonneg (hc.1 s hm) (mul_nonneg hL (posGap_nonneg x s))
  · intro x y
    change upperEnvelope S hs q L x ≤
      S.inf' hs (fun s => q s + L * posGap y s) + L * posGap x y
    have hh : upperEnvelope S hs q L x - L * posGap x y ≤
        S.inf' hs (fun s => q s + L * posGap y s) := by
      apply Finset.le_inf' hs _
      intro s hm
      have ht : upperEnvelope S hs q L x ≤ q s + L * posGap x s :=
        Finset.inf'_le (fun t => q t + L * posGap x t) hm
      linarith [scaled_triangle L hL x y s]
    linarith
  · intro s hm
    unfold upperEnvelope
    apply le_antisymm
    · have h := Finset.inf'_le (fun t => q t + L * posGap s t) hm
      simpa only [posGap_of_le (le_refl s), sub_self, mul_zero, add_zero] using h
    · apply Finset.le_inf' hs _
      intro t ht
      exact hc.2 s hm t ht

/-- Necessity holds for every admissible schedule, not merely an interpolator. -/
theorem envelope_bounds {S : Finset ℝ} (hs : S.Nonempty) {q : ℝ → ℝ} {L : ℝ}
    {f : ℝ → ℝ} (hf : Admissible S q L f) (p : ℝ) :
    lowerEnvelope S hs q L p ≤ f p ∧ f p ≤ upperEnvelope S hs q L p := by
  constructor
  · unfold lowerEnvelope
    apply max_le_iff.mpr
    refine ⟨hf.1 p, ?_⟩
    apply Finset.sup'_le hs _
    intro s hm
    have h := hf.2.1 s p
    rw [hf.2.2 s hm] at h
    linarith
  · unfold upperEnvelope
    apply Finset.le_inf' hs _
    intro s hm
    have h := hf.2.1 p s
    rw [hf.2.2 s hm] at h
    exact h

/-- Finite pairwise consistency is both necessary and sufficient for interpolation. -/
theorem consistent_iff_exists {S : Finset ℝ} (hs : S.Nonempty) {q : ℝ → ℝ}
    {L : ℝ} (hL : 0 ≤ L) : Consistent S q L ↔ ∃ f, Admissible S q L f := by
  constructor
  · intro hc
    exact ⟨lowerEnvelope S hs q L, lowerEnvelope_admissible S hs q L hL hc⟩
  · rintro ⟨f, hf⟩
    constructor
    · intro s hm
      simpa only [hf.2.2 s hm] using hf.1 s
    · intro s hm t ht
      simpa only [hf.2.2 s hm, hf.2.2 t ht] using hf.2.1 s t

/-- Clamp a constant between the two admissible schedules to attain any
counterfactual quantity in the interval, without division or a strict gap assumption. -/
theorem identifiedSet_eq_Icc {S : Finset ℝ} (hs : S.Nonempty) {q : ℝ → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hc : Consistent S q L) (p : ℝ) :
    {v : ℝ | ∃ f, Admissible S q L f ∧ f p = v} =
      Set.Icc (lowerEnvelope S hs q L p) (upperEnvelope S hs q L p) := by
  have hlo := lowerEnvelope_admissible S hs q L hL hc
  have hhi := upperEnvelope_admissible S hs q L hL hc
  ext v
  change (∃ f, Admissible S q L f ∧ f p = v) ↔
    lowerEnvelope S hs q L p ≤ v ∧ v ≤ upperEnvelope S hs q L p
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact envelope_bounds hs hf p
  · intro hv
    let f : ℝ → ℝ := fun x => max (lowerEnvelope S hs q L x)
      (min (upperEnvelope S hs q L x) v)
    have hconst : BoundedSlope L (fun _ => v) := by
      intro x y
      exact le_add_of_nonneg_right (mul_nonneg hL (posGap_nonneg x y))
    refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x
      exact (hlo.1 x).trans (le_max_left _ _)
    · exact hlo.2.1.max (hhi.2.1.min hconst)
    · intro s hm
      change max (lowerEnvelope S hs q L s) (min (upperEnvelope S hs q L s) v) = q s
      rw [hlo.2.2 s hm, hhi.2.2 s hm]
      exact max_eq_left (min_le_left _ _)
    · change max (lowerEnvelope S hs q L p) (min (upperEnvelope S hs q L p) v) = v
      rw [min_eq_right hv.2, max_eq_right hv.1]

/-- Exact two-observation width in quantity units. The identity is algebraic
and holds even for inconsistent inputs (in which case it is not an identified width). -/
theorem twoPoint_width (qa qb t u : ℝ) :
    min qa (qb + u) - max qb (qa - t) =
      min (min (qa - qb) (t + u - (qa - qb))) (min t u) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Every two compatible models are within half of the price-gap slope budget.
No claim is made about sampling noise, causality, or the optimum of a pricing problem. -/
theorem bracket_disagreement {L : ℝ} {f g : ℝ → ℝ}
    (hf : BoundedSlope L f) (hg : BoundedSlope L g)
    {a p b : ℝ} (hap : a ≤ p) (hpb : p ≤ b)
    (ha : f a = g a) (hb : f b = g b) :
    |f p - g p| ≤ L * (b - a) / 2 := by
  have h₁ : f p - g p ≤ L * (p - a) := by
    have h := hg.ordered_drop hap
    have h' := hf.antitone hap
    linarith
  have h₂ : f p - g p ≤ L * (b - p) := by
    have h := hf.ordered_drop hpb
    have h' := hg.antitone hpb
    linarith
  have h₃ : g p - f p ≤ L * (p - a) := by
    have h := hf.ordered_drop hap
    have h' := hg.antitone hap
    linarith
  have h₄ : g p - f p ≤ L * (b - p) := by
    have h := hg.ordered_drop hpb
    have h' := hf.antitone hpb
    linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- For a bracketed grid with maximal gap H, the same uniform guarantee holds. -/
theorem grid_disagreement {S : Finset ℝ} {q : ℝ → ℝ} {L H : ℝ} (hL : 0 ≤ L)
    {f g : ℝ → ℝ} (hf : Admissible S q L f) (hg : Admissible S q L g)
    (p : ℝ) (hbracket : ∃ a ∈ S, ∃ b ∈ S, a ≤ p ∧ p ≤ b ∧ b - a ≤ H) :
    |f p - g p| ≤ L * H / 2 := by
  obtain ⟨a, ha, b, hb, hap, hpb, hgap⟩ := hbracket
  have h := bracket_disagreement hf.2.1 hg.2.1 hap hpb
    ((hf.2.2 a ha).trans (hg.2.2 a ha).symm)
    ((hf.2.2 b hb).trans (hg.2.2 b hb).symm)
  exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hL) (by norm_num))

end

end

end MathEconLib.HiddenGrowth
