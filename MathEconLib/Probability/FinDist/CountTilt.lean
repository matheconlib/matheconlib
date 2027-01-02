/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Sharp expectations under positive decreasing count weights

Every decreasing positive count weight is a baseline weight plus a nonnegative
sum of lower-count prefix weights. Hence the normalized expectation is bounded
by the largest positive-mass prefix conditional expectation. Strict positivity
can prevent attainment, but one baseline-plus-prefix weight approaches the
bound with an explicit finite parameter.

Inspired by Tyler B. Hughes, *What one price history can guarantee*, Palomar
PALOMAR-2027-01-01-000118 v1,
<https://github.com/mathdiscoveries/what-one-price-history-can-guarantee>,
exact source revision `49f7fda402b7919db14903b6b2c98fa6ff6057f6`.
The finite companion here is independently derived on the existing FinDist API.
It assumes arbitrary finite baselines, not a stationary ergodic model or an iid law.
It neither ports nor claims the registered asymptotic theorem.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset MathEconLib.Probability

namespace MathEconLib.Probability.FinDist.CountTilt

variable {α : Type*} [Fintype α]

/-- Baseline probability of a lower-count prefix. -/
def prefixMass (p : FinDist α) (c : α → ℕ) (j : ℕ) : ℝ :=
  p.probEvent {a | c a ≤ j}

/-- Conditional expectation on a lower-count prefix, with native null-event fallback.
Zero-mass prefixes do not contribute to a layer decomposition. -/
def prefixMean (p : FinDist α) (c : α → ℕ) (f : α → ℝ) (j : ℕ) : ℝ :=
  (p.conditionalOnOrSelf {a | c a ≤ j}).expect f

/-- The expectation normalized by the count weights.
Positive weights give a positive denominator. -/
def tiltedExpectation (p : FinDist α) (c : α → ℕ) (f : α → ℝ) (w : ℕ → ℝ) : ℝ :=
  p.expect (fun a ↦ w (c a) * f a) / p.expect (fun a ↦ w (c a))

/-- A positive baseline plus a nonnegative lower-prefix weight. -/
def prefixTilt (j : ℕ) (b : ℝ) (i : ℕ) : ℝ :=
  1 + if i ≤ j then b else 0

omit [Fintype α] in
/-- Discrete layer-cake identity for counts bounded by n. -/
theorem layer_sum (w : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    w k = w n + ∑ j ∈ Finset.range n, if k ≤ j then w j - w (j + 1) else 0 := by
  induction n generalizing k with
  | zero =>
    have he : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [he]
  | succ n ih =>
    by_cases hkn : k ≤ n
    · rw [Finset.sum_range_succ, ite_eq_left hkn]
      linarith only [ih hkn]
    · have he : k = n + 1 :=
        le_antisymm hk (Nat.succ_le_of_lt (lt_of_not_ge hkn))
      subst k
      have hz :
          (∑ j ∈ Finset.range (n + 1),
            if n + 1 ≤ j then w j - w (j + 1) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [ite_eq_right (not_le_of_gt (Finset.mem_range.mp hj))]
      rw [hz, add_zero]

private theorem expect_mul (p : FinDist α) (b : ℝ) (f : α → ℝ) :
    p.expect (fun a ↦ b * f a) = b * p.expect f := by
  change p.expect (b • f) = b • p.expect f
  exact p.expect_smul b f

private theorem expect_sum (p : FinDist α) {J : Type*}
    (s : Finset J) (f : J → α → ℝ) :
    p.expect (fun a ↦ ∑ j ∈ s, f j a) = ∑ j ∈ s, p.expect (f j) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- The native conditional expectation times event mass is the restricted expectation,
including on null prefixes. -/
theorem expect_restricted_eq_prefix (p : FinDist α) (c : α → ℕ)
    (f : α → ℝ) (j : ℕ) :
    p.expect (fun a ↦ if c a ≤ j then f a else 0) =
      prefixMass p c j * prefixMean p c f j := by
  classical
  simp only [prefixMass, prefixMean, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h := p.probEvent_mul_conditionalOnOrSelf_apply {a | c a ≤ j} a
  change p.probEvent {a | c a ≤ j} * (p.conditionalOnOrSelf {a | c a ≤ j}).pmf a =
    (if c a ≤ j then p.pmf a else 0) at h
  calc
    _ = (if c a ≤ j then p.pmf a else 0) * f a := by
      by_cases ha : c a ≤ j <;> simp [ha]
    _ = _ := by rw [← h]; ring

/-- The full prefix has mass one. -/
theorem prefixMass_full (p : FinDist α) (c : α → ℕ) {n : ℕ} (hc : ∀ a, c a ≤ n) :
    prefixMass p c n = 1 := by
  simp only [prefixMass, p.probEvent_eq_sum_ite, Set.mem_ofPred_eq, hc, ite_true]
  exact p.sum_one

/-- The full prefix has the baseline mean. -/
theorem prefixMean_full (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    {n : ℕ} (hc : ∀ a, c a ≤ n) : prefixMean p c f n = p.expect f := by
  have h := expect_restricted_eq_prefix p c f n
  rw [prefixMass_full p c hc, one_mul] at h
  simpa only [hc, ite_true] using h.symm

private theorem prefixMean_sub (p : FinDist α) (c : α → ℕ) (f : α → ℝ) (M : ℝ) (j : ℕ) :
    prefixMean p c (fun a ↦ f a - M) j = prefixMean p c f j - M := by
  unfold prefixMean
  rw [FinDist.expect_sub, FinDist.expect_const]

/-- Weighted expectations decompose into baseline weight and lower-count layers. -/
theorem weighted_layer (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    (w : ℕ → ℝ) {n : ℕ} (hc : ∀ a, c a ≤ n) :
    p.expect (fun a ↦ w (c a) * f a) =
      w n * p.expect f + ∑ j ∈ Finset.range n,
        (w j - w (j + 1)) * (prefixMass p c j * prefixMean p c f j) := by
  have he : (fun a ↦ w (c a) * f a) =
      (fun a ↦ w n * f a) +
        (fun a ↦ ∑ j ∈ Finset.range n,
          (w j - w (j + 1)) * (if c a ≤ j then f a else 0)) := by
    funext a
    change w (c a) * f a = w n * f a + ∑ j ∈ Finset.range n,
      (w j - w (j + 1)) * (if c a ≤ j then f a else 0)
    rw [layer_sum w (hc a), add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases ha : c a ≤ j <;> simp [ha]
  rw [he, FinDist.expect_add, expect_mul, expect_sum]
  apply congrArg (w n * p.expect f + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [expect_mul, expect_restricted_eq_prefix]

/-- Strictly positive antitone weights yield a positive normalizing constant. -/
theorem tilt_denom_pos (p : FinDist α) (c : α → ℕ) (w : ℕ → ℝ) {n : ℕ}
    (hc : ∀ a, c a ≤ n) (hw : Antitone w) (hp : ∀ j, 0 < w j) :
    0 < p.expect (fun a ↦ w (c a)) := by
  have h : w n ≤ p.expect (fun a ↦ w (c a)) := by
    rw [← p.expect_const (w n)]
    exact p.expect_mono _ _ fun a ↦ hw (hc a)
  exact (hp n).trans_le h

private theorem weighted_gap (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    (w : ℕ → ℝ) {n : ℕ} (hc : ∀ a, c a ≤ n) (M : ℝ) :
    p.expect (fun a ↦ w (c a) * f a) - M * p.expect (fun a ↦ w (c a)) =
      w n * (p.expect f - M) + ∑ j ∈ Finset.range n,
        (w j - w (j + 1)) * (prefixMass p c j * (prefixMean p c f j - M)) := by
  have h := weighted_layer p c (fun a ↦ f a - M) w hc
  have he : (fun a ↦ w (c a) * (f a - M)) =
      fun a ↦ w (c a) * f a - M * w (c a) := by
    funext a
    ring
  simp only [he, FinDist.expect_sub, expect_mul, FinDist.expect_const, prefixMean_sub] at h
  exact h

/-- Every admissible count tilt is bounded by every common prefix upper bound.
A null prefix's native fallback is harmless because the full prefix is present. -/
theorem tiltedExpectation_le (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    (w : ℕ → ℝ) {n : ℕ} (hc : ∀ a, c a ≤ n)
    (hw : Antitone w) (hp : ∀ j, 0 < w j) {M : ℝ}
    (hM : ∀ j ≤ n, prefixMean p c f j ≤ M) :
    tiltedExpectation p c f w ≤ M := by
  have hb : p.expect f ≤ M := by
    rw [← prefixMean_full p c f hc]
    exact hM n le_rfl
  have hs : (∑ j ∈ Finset.range n,
      (w j - w (j + 1)) * (prefixMass p c j * (prefixMean p c f j - M))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hjn : j ≤ n := (Finset.mem_range.mp hj).le
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw (Nat.le_succ j)))
      (mul_nonpos_of_nonneg_of_nonpos (p.probEvent_nonneg _)
        (sub_nonpos.mpr (hM j hjn)))
  have h0 := mul_nonpos_of_nonneg_of_nonpos (hp n).le (sub_nonpos.mpr hb)
  have he := weighted_gap p c f w hc M
  unfold tiltedExpectation
  exact (div_le_iff₀ (tilt_denom_pos p c w hc hw hp)).2 (by linarith only [hs, h0, he])

/-- If the best prefix exceeds the baseline, no strictly positive tilt attains it. -/
theorem tiltedExpectation_lt (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    (w : ℕ → ℝ) {n : ℕ} (hc : ∀ a, c a ≤ n)
    (hw : Antitone w) (hp : ∀ j, 0 < w j) {M : ℝ}
    (hM : ∀ j ≤ n, prefixMean p c f j ≤ M) (hb : p.expect f < M) :
    tiltedExpectation p c f w < M := by
  have hs : (∑ j ∈ Finset.range n,
      (w j - w (j + 1)) * (prefixMass p c j * (prefixMean p c f j - M))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw (Nat.le_succ j)))
      (mul_nonpos_of_nonneg_of_nonpos (p.probEvent_nonneg _)
        (sub_nonpos.mpr (hM j (Finset.mem_range.mp hj).le)))
  have h0 := mul_neg_of_pos_of_neg (hp n) (sub_neg.mpr hb)
  have he := weighted_gap p c f w hc M
  unfold tiltedExpectation
  exact (div_lt_iff₀ (tilt_denom_pos p c w hc hw hp)).2 (by linarith only [hs, h0, he])

omit [Fintype α] in
theorem prefixTilt_antitone (j : ℕ) {b : ℝ} (hb : 0 ≤ b) : Antitone (prefixTilt j b) := by
  intro i k hik
  by_cases hk : k ≤ j
  · simp [prefixTilt, hk, hik.trans hk]
  · by_cases hi : i ≤ j
    · simp [prefixTilt, hk, hi, hb]
    · simp [prefixTilt, hk, hi]

omit [Fintype α] in
theorem prefixTilt_pos (j : ℕ) {b : ℝ} (hb : 0 ≤ b) (i : ℕ) : 0 < prefixTilt j b i := by
  by_cases hi : i ≤ j
  · simp only [prefixTilt, ite_eq_left hi]
    linarith
  · simp [prefixTilt, hi]

private theorem prefixTilt_numerator (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    (j : ℕ) (b : ℝ) :
    p.expect (fun a ↦ prefixTilt j b (c a) * f a) =
      p.expect f + b * (prefixMass p c j * prefixMean p c f j) := by
  have he : (fun a ↦ prefixTilt j b (c a) * f a) =
      f + (fun a ↦ b * (if c a ≤ j then f a else 0)) := by
    funext a
    by_cases h : c a ≤ j <;> simp [prefixTilt, h, Pi.add_apply, add_mul]
  rw [he, FinDist.expect_add, expect_mul, expect_restricted_eq_prefix]

/-- The exact finite-prefix extremizing family, including null prefixes. -/
theorem prefixTilt_value (p : FinDist α) (c : α → ℕ) (f : α → ℝ) (j : ℕ) (b : ℝ) :
    tiltedExpectation p c f (prefixTilt j b) =
      (p.expect f + b * (prefixMass p c j * prefixMean p c f j)) /
        (1 + b * prefixMass p c j) := by
  have hd := prefixTilt_numerator p c (fun _ ↦ 1) j b
  simp only [mul_one, FinDist.expect_const, prefixMean] at hd
  unfold tiltedExpectation
  rw [prefixTilt_numerator, hd]

/-- Explicit approximation: a positive prefix mass and maximum at least the full mean
allow strictly positive decreasing weights within every positive error of the prefix. -/
theorem exists_tilt_above_prefix_sub (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    (j : ℕ) (hm : 0 < prefixMass p c j)
    (hb : p.expect f ≤ prefixMean p c f j) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → ℝ, Antitone w ∧ (∀ i, 0 < w i) ∧
      prefixMean p c f j - ε < tiltedExpectation p c f w := by
  let b : ℝ := (prefixMean p c f j - p.expect f) / (prefixMass p c j * ε)
  have hbn : 0 ≤ b := div_nonneg (sub_nonneg.mpr hb) (mul_nonneg hm.le hε.le)
  refine ⟨prefixTilt j b, prefixTilt_antitone j hbn, prefixTilt_pos j hbn, ?_⟩
  rw [prefixTilt_value]
  have hden : 0 < 1 + b * prefixMass p c j := by
    have h := mul_nonneg hbn hm.le
    linarith only [h]
  apply (lt_div_iff₀ hden).2
  have hmul : b * (prefixMass p c j * ε) = prefixMean p c f j - p.expect f := by
    dsimp only [b]
    exact div_mul_cancel₀ _ (mul_ne_zero hm.ne' hε.ne')
  nlinarith only [hε, hmul]

/-- The exact gap of the finite-prefix family for nonnegative extra weight. -/
theorem prefixTilt_gap (p : FinDist α) (c : α → ℕ) (f : α → ℝ) (j : ℕ)
    {b : ℝ} (hb : 0 ≤ b) :
    prefixMean p c f j - tiltedExpectation p c f (prefixTilt j b) =
      (prefixMean p c f j - p.expect f) / (1 + b * prefixMass p c j) := by
  rw [prefixTilt_value]
  have hm : 0 ≤ prefixMass p c j := p.probEvent_nonneg _
  have hden : 0 < 1 + b * prefixMass p c j := by
    have h := mul_nonneg hb hm
    linarith only [h]
  field_simp [hden.ne']; ring

/-- Attainable normalized means for strictly positive antitone count weights. -/
def tiltValues (p : FinDist α) (c : α → ℕ) (f : α → ℝ) : Set ℝ :=
  {v | ∃ w : ℕ → ℝ, Antitone w ∧ (∀ j, 0 < w j) ∧ v = tiltedExpectation p c f w}

/-- A maximizing positive-mass prefix is the exact least upper bound of tilted means. -/
theorem isLUB_of_prefix_max (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    {n j : ℕ} (hc : ∀ a, c a ≤ n) (hm : 0 < prefixMass p c j)
    (hM : ∀ i ≤ n, prefixMean p c f i ≤ prefixMean p c f j) :
    IsLUB (tiltValues p c f) (prefixMean p c f j) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, hp, rfl⟩ := hv
    exact tiltedExpectation_le p c f w hc hw hp hM
  · intro B hB
    by_contra! hn
    have hb : p.expect f ≤ prefixMean p c f j := by
      rw [← prefixMean_full p c f hc]
      exact hM n le_rfl
    obtain ⟨w, hw, hp, he⟩ :=
      exists_tilt_above_prefix_sub p c f j hm hb (sub_pos.mpr hn)
    have hu : tiltedExpectation p c f w ≤ B := hB ⟨w, hw, hp, rfl⟩
    linarith only [he, hu]

/-- The maximum over count prefixes is attained by a positive-mass prefix, and
equals the supremum over all positive decreasing count tilts.
The full prefix ensures a positive-mass candidate, even with null strata. -/
theorem exists_prefix_max_isLUB (p : FinDist α) (c : α → ℕ) (f : α → ℝ)
    {n : ℕ} (hc : ∀ a, c a ≤ n) :
    ∃ j ≤ n, 0 < prefixMass p c j ∧
      (∀ i ≤ n, prefixMean p c f i ≤ prefixMean p c f j) ∧
      IsLUB (tiltValues p c f) (prefixMean p c f j) := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (prefixMean p c f) ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hM : ∀ i ≤ n, prefixMean p c f i ≤ prefixMean p c f j :=
    fun i hi ↦ hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  by_cases hm : 0 < prefixMass p c j
  · exact ⟨j, hjn, hm, hM, isLUB_of_prefix_max p c f hc hm hM⟩
  · have hz : prefixMass p c j = 0 :=
      le_antisymm (le_of_not_gt hm) (p.probEvent_nonneg _)
    have he : prefixMean p c f j = p.expect f := by
      unfold prefixMean
      rw [p.conditionalOnOrSelf_eq_self_of_zero _ hz]
    have hn : 0 < prefixMass p c n := by rw [prefixMass_full p c hc]; norm_num
    have hN : ∀ i ≤ n, prefixMean p c f i ≤ prefixMean p c f n := by
      intro i hi
      rw [prefixMean_full p c f hc, ← he]
      exact hM i hi
    exact ⟨n, le_rfl, hn, hN, isLUB_of_prefix_max p c f hc hn hN⟩

end MathEconLib.Probability.FinDist.CountTilt
