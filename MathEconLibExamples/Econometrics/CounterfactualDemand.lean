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
import Mathlib.Tactic.Ring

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
  · exact (hf x y).trans (add_le_add (le_max_left _ _) le_rfl)
  · exact (hg x y).trans (add_le_add (le_max_right _ _) le_rfl)

theorem BoundedSlope.min {L : ℝ} {f g : ℝ → ℝ} (hf : BoundedSlope L f)
    (hg : BoundedSlope L g) : BoundedSlope L (fun x => min (f x) (g x)) := by
  intro x y
  change Min.min (f x) (g x) ≤ Min.min (f y) (g y) + L * posGap x y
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


/-- Adjacent observations alone determine the lower envelope in their gap.
Other observations are redundant by the directed pairwise consistency conditions. -/
theorem adjacent_lowerEnvelope {S : Finset ℝ} (hs : S.Nonempty) {q : ℝ → ℝ}
    {L a b p : ℝ} (hc : Consistent S q L) (ha : a ∈ S) (hb : b ∈ S)
    (hap : a ≤ p) (hpb : p ≤ b) (hadj : ∀ s ∈ S, s ≤ a ∨ b ≤ s) :
    lowerEnvelope S hs q L p = max (q b) (q a - L * (p - a)) := by
  unfold lowerEnvelope
  apply le_antisymm
  · apply max_le_iff.mpr
    refine ⟨(hc.1 b hb).trans (le_max_left _ _), ?_⟩
    apply Finset.sup'_le hs _
    intro s hm
    rcases hadj s hm with hsa | hbs
    · have h := hc.2 s hm a ha
      rw [posGap_of_le hsa] at h
      rw [posGap_of_le (hsa.trans hap)]
      have h' : q s - L * (p - s) ≤ q a - L * (p - a) := by
        nlinarith only [h]
      exact h'.trans (le_max_right _ _)
    · have h := hc.2 s hm b hb
      rw [posGap_of_ge hbs, mul_zero, add_zero] at h
      rw [posGap_of_ge (hpb.trans hbs), mul_zero, sub_zero]
      exact h.trans (le_max_left _ _)
  · apply max_le_iff.mpr
    constructor
    · have h := Finset.le_sup' (fun t => q t - L * posGap t p) hb
      simp only [posGap_of_ge hpb, mul_zero, sub_zero] at h
      exact h.trans (le_max_right _ _)
    · have h := Finset.le_sup' (fun t => q t - L * posGap t p) ha
      simp only [posGap_of_le hap] at h
      exact h.trans (le_max_right _ _)

/-- Adjacent observations alone determine the upper envelope in their gap. -/
theorem adjacent_upperEnvelope {S : Finset ℝ} (hs : S.Nonempty) {q : ℝ → ℝ}
    {L a b p : ℝ} (hc : Consistent S q L) (ha : a ∈ S) (hb : b ∈ S)
    (hap : a ≤ p) (hpb : p ≤ b) (hadj : ∀ s ∈ S, s ≤ a ∨ b ≤ s) :
    upperEnvelope S hs q L p = min (q a) (q b + L * (b - p)) := by
  unfold upperEnvelope
  apply le_antisymm
  · apply le_min_iff.mpr
    constructor
    · have h := Finset.inf'_le (fun t => q t + L * posGap p t) ha
      simpa only [posGap_of_ge hap, mul_zero, add_zero] using h
    · have h := Finset.inf'_le (fun t => q t + L * posGap p t) hb
      simpa only [posGap_of_le hpb] using h
  · apply Finset.le_inf' hs _
    intro s hm
    rcases hadj s hm with hsa | hbs
    · have h := hc.2 a ha s hm
      rw [posGap_of_ge hsa, mul_zero, add_zero] at h
      rw [posGap_of_ge (hsa.trans hap), mul_zero, add_zero]
      exact (min_le_left _ _).trans h
    · have h := hc.2 b hb s hm
      rw [posGap_of_le hbs] at h
      rw [posGap_of_le (hpb.trans hbs)]
      have h' : q b + L * (b - p) ≤ q s + L * (s - p) := by
        nlinarith only [h]
      exact (min_le_right _ _).trans h'

/-- Sharp data-dependent ambiguity in a gap of a finite validation grid. -/
theorem adjacent_width {S : Finset ℝ} (hs : S.Nonempty) {q : ℝ → ℝ}
    {L a b p : ℝ} (hc : Consistent S q L) (ha : a ∈ S) (hb : b ∈ S)
    (hap : a ≤ p) (hpb : p ≤ b) (hadj : ∀ s ∈ S, s ≤ a ∨ b ≤ s) :
    upperEnvelope S hs q L p - lowerEnvelope S hs q L p =
      min (min (q a - q b) (L * (p - a) + L * (b - p) - (q a - q b)))
        (min (L * (p - a)) (L * (b - p))) := by
  rw [adjacent_upperEnvelope hs hc ha hb hap hpb hadj,
    adjacent_lowerEnvelope hs hc ha hb hap hpb hadj]
  exact twoPoint_width _ _ _ _

theorem BoundedSlope.const (L c : ℝ) (hL : 0 ≤ L) :
    BoundedSlope L (fun _ => c) := by
  intro x y
  exact le_add_of_nonneg_right (mul_nonneg hL (posGap_nonneg x y))

/-- Two admissible schedules can hide the full half-gap slope budget while
agreeing at every price outside the open gap. This supplies sharpness, not
only an upper bound, for a fixed validation grid. -/
theorem exists_hidden_gap_pair {L a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b) :
    ∃ f g : ℝ → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      BoundedSlope L f ∧ BoundedSlope L g ∧
      (∀ x, x ≤ a ∨ b ≤ x → f x = g x) ∧
      |f ((a + b) / 2) - g ((a + b) / 2)| = L * (b - a) / 2 := by
  let δ : ℝ := L * (b - a) / 2
  have hfull : 0 ≤ L * (b - a) := mul_nonneg hL (sub_nonneg.mpr hab)
  have hδ : 0 ≤ δ := div_nonneg hfull (by norm_num)
  let f : ℝ → ℝ := fun x => max 0 (δ - L * posGap a x)
  let g : ℝ → ℝ := fun x => min δ (L * posGap x b)
  have hf0 : BoundedSlope L (fun x => δ - L * posGap a x) := by
    intro x y
    dsimp
    linarith only [scaled_triangle L hL a x y]
  have hg0 : BoundedSlope L (fun x => L * posGap x b) := by
    intro x y
    dsimp
    linarith only [scaled_triangle L hL x y b]
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact le_max_left _ _
  · intro x
    exact le_min_iff.mpr ⟨hδ, mul_nonneg hL (posGap_nonneg x b)⟩
  · exact (BoundedSlope.const L 0 hL).max hf0
  · exact (BoundedSlope.const L δ hL).min hg0
  · intro x hx
    change max 0 (δ - L * posGap a x) = min δ (L * posGap x b)
    rcases hx with h | h
    · rw [posGap_of_ge h, mul_zero, sub_zero, max_eq_right hδ,
        posGap_of_le (h.trans hab)]
      have hm := mul_le_mul_of_nonneg_left (show b - a ≤ b - x by linarith) hL
      have hle : δ ≤ L * (b - x) := by
        dsimp [δ]
        linarith only [hm, hfull]
      exact (min_eq_left hle).symm
    · rw [posGap_of_le (hab.trans h), posGap_of_ge h, mul_zero, min_eq_right hδ]
      apply max_eq_left
      have hm := mul_le_mul_of_nonneg_left (show b - a ≤ x - a by linarith) hL
      dsimp [δ]
      linarith only [hm, hfull]
  · let m : ℝ := (a + b) / 2
    have hm1 : a ≤ m := by dsimp [m]; linarith
    have hm2 : m ≤ b := by dsimp [m]; linarith
    change |max 0 (δ - L * posGap a m) - min δ (L * posGap m b)| = δ
    rw [posGap_of_le hm1, posGap_of_le hm2]
    have he1 : L * (m - a) = δ := by dsimp [m, δ]; ring
    have he2 : L * (b - m) = δ := by dsimp [m, δ]; ring
    rw [he1, he2, sub_self, max_self, min_self, zero_sub, abs_neg, abs_of_nonneg hδ]

/-- Sharpness for any finite grid with an empty open gap: choose the observations
from the first witness, and the second witness reproduces every observation. -/
theorem grid_gap_sharp (S : Finset ℝ) {L a b : ℝ} (hL : 0 ≤ L) (hab : a ≤ b)
    (havoid : ∀ s ∈ S, s ≤ a ∨ b ≤ s) :
    ∃ q f g : ℝ → ℝ, Admissible S q L f ∧ Admissible S q L g ∧
      |f ((a + b) / 2) - g ((a + b) / 2)| = L * (b - a) / 2 := by
  obtain ⟨f, g, hf, hg, hfs, hgs, hagree, hmid⟩ := exists_hidden_gap_pair hL hab
  exact ⟨f, f, g, ⟨hf, hfs, fun _ _ => rfl⟩,
    ⟨hg, hgs, fun s hs => (hagree s (havoid s hs)).symm⟩, hmid⟩

/-- Robust revenue bounds at a nonnegative price are attained at the same
two extremal schedules. No optimizer existence or financial claim is needed. -/
theorem revenue_bounds {S : Finset ℝ} (hs : S.Nonempty) {q : ℝ → ℝ} {L : ℝ}
    {f : ℝ → ℝ} (hf : Admissible S q L f) {p : ℝ} (hp : 0 ≤ p) :
    p * lowerEnvelope S hs q L p ≤ p * f p ∧
      p * f p ≤ p * upperEnvelope S hs q L p :=
  ⟨mul_le_mul_of_nonneg_left (envelope_bounds hs hf p).1 hp,
    mul_le_mul_of_nonneg_left (envelope_bounds hs hf p).2 hp⟩


/-- Two schedules with the same observations at prices 1 and 3 imply
strictly opposite revenue rankings of prices 2 and 3 (zero marginal cost). -/
theorem two_price_ranking_reversal :
    ∃ f g : ℝ → ℝ, BoundedSlope 4 f ∧ BoundedSlope 4 g ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
      f 1 = 8 ∧ g 1 = 8 ∧ f 3 = 4 ∧ g 3 = 4 ∧
      2 * f 2 < 3 * f 3 ∧ 3 * g 3 < 2 * g 2 := by
  let f : ℝ → ℝ := fun x => max 4 (8 - 4 * posGap 1 x)
  let g : ℝ → ℝ := fun x => min 8 (4 + 4 * posGap x 3)
  have hL : (0 : ℝ) ≤ 4 := by norm_num
  have hf : BoundedSlope 4 (fun x => 8 - 4 * posGap 1 x) := by
    intro x y
    dsimp
    linarith only [scaled_triangle 4 hL 1 x y]
  have hg : BoundedSlope 4 (fun x => 4 + 4 * posGap x 3) := by
    intro x y
    dsimp
    linarith only [scaled_triangle 4 hL x y 3]
  refine ⟨f, g, (BoundedSlope.const 4 4 hL).max hf,
    (BoundedSlope.const 4 8 hL).min hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (show (0 : ℝ) ≤ 4 by norm_num).trans (le_max_left _ _)
  · intro x
    apply le_min_iff.mpr
    exact ⟨by norm_num, add_nonneg hL (mul_nonneg hL (posGap_nonneg x 3))⟩
  all_goals norm_num [f, g, posGap, max_def, min_def]

#print axioms two_price_ranking_reversal

#print axioms identifiedSet_eq_Icc
#print axioms adjacent_width
#print axioms grid_disagreement
#print axioms grid_gap_sharp

end

end

end MathEconLib.HiddenGrowth
