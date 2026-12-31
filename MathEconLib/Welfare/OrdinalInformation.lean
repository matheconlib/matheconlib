/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Preferences.Representation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Ordinal limits of public information value

A fixed cardinal score allows comparison of coherent posterior experiments.
A state-dependent ordinal representation need not determine the same pooled
decision. Robustness to every positive statewise rescaling is exactly common
optimality on the positive-mass support. This is not an interpersonal
cardinal welfare theorem or a statement of Arrow's impossibility theorem.

The first result uses the native finite-mixture expectation identity;
the ordinal boundary uses the existing preference representation API.
-/

@[expose] public noncomputable section

namespace MathEconLib.Welfare.OrdinalInformation

open MathEconLib.Probability MathEconLib.Preferences Finset

variable {Ω A : Type*} [Fintype Ω]

private theorem expect_bump [DecidableEq Ω] (p : FinDist Ω) (f : Ω → ℝ) (t : Ω) (k : ℝ) :
    p.expect (fun s => (1 + if s = t then k else 0) * f s) =
      p.expect f + k * (p.pmf t * f t) := by
  classical
  have h :
      (fun s => (1 + if s = t then k else 0) * f s) =
        f + fun s => if s = t then k * f s else 0 := by
    funext s
    by_cases hs : s = t <;> simp [hs, add_mul]
  rw [h, p.expect_add]
  congr 1
  simp only [FinDist.expect_eq_sum, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- With a fixed score, an optimal decision on each finer posterior weakly
dominates any single action on the mixture. Apply this within each coarse
report to obtain information monotonicity. -/
theorem fixed_score_refinement {R : Type*} [Fintype R] (weights : FinDist R)
    (post : R → FinDist Ω) (u : Ω → A → ℝ) (menu : Set A)
    (a : A) (policy : R → menu) (ha : a ∈ menu)
    (hopt : ∀ r, ∀ b ∈ menu, (post r).expect (fun s => u s b) ≤
      (post r).expect (fun s => u s (policy r : A))) :
    (FinDist.finMixture weights post).expect (fun s => u s a) ≤
      weights.expect (fun r => (post r).expect (fun s => u s (policy r : A))) := by
  rw [FinDist.expect_finMixture]
  exact weights.expect_mono _ _ fun r => hopt r a ha

/-- An incumbent weakly beats every menu action under all positive state-dependent
score scales exactly when it weakly beats each menu action in every positive-probability
state. If the incumbent is in the menu, this characterizes robust optimality. No
condition is imposed on null states. -/
theorem rescaling_robust_iff (p : FinDist Ω) (u : Ω → A → ℝ) (menu : Set A)
    (a : A) :
    (∀ w : Ω → ℝ, (∀ s, 0 < w s) → ∀ b ∈ menu,
      p.expect (fun s => w s * u s b) ≤ p.expect (fun s => w s * u s a)) ↔
    ∀ s, 0 < p.pmf s → ∀ b ∈ menu, u s b ≤ u s a := by
  classical
  constructor
  · intro h s hs b hb
    by_contra! hbad
    let f : Ω → ℝ := fun t => u t b - u t a
    have hf : 0 < f s := sub_pos.mpr hbad
    have hden : 0 < p.pmf s * f s := mul_pos hs hf
    let k := (|p.expect f| + 1) / (p.pmf s * f s)
    have hk : 0 < k := div_pos (by positivity) hden
    let w : Ω → ℝ := fun t => 1 + if t = s then k else 0
    have hw (t : Ω) : 0 < w t := by
      by_cases ht : t = s
      · simp only [w, ht, ite_true]
        linarith
      · simp [w, ht]
    have hd : p.expect (fun t => w t * f t) ≤ 0 := by
      rw [show (fun t => w t * f t) =
          (fun t => w t * u t b - w t * u t a) by
        funext t
        exact mul_sub _ _ _]
      rw [FinDist.expect_sub]
      exact sub_nonpos.mpr (h w hw b hb)
    change p.expect (fun t => (1 + if t = s then k else 0) * f t) ≤ 0 at hd
    rw [expect_bump] at hd
    have hmul : k * (p.pmf s * f s) = |p.expect f| + 1 :=
      div_mul_cancel₀ _ hden.ne'
    rw [hmul] at hd
    linarith [neg_abs_le (p.expect f)]
  · intro h w hw b hb
    exact p.expect_mono_of_support _ _ fun s hs =>
      mul_le_mul_of_nonneg_left (h s (Finset.mem_filter.mp hs).2 b hb) (hw s).le

/-- An incumbent weakly beats every menu action under all alternative statewise ordinal
representations exactly when it weakly beats them on the support. For an incumbent in
the menu this is common optimality. The quantifier ranges over representations of the
same preference, not different preference profiles. -/
theorem ordinal_robust_iff (p : FinDist Ω) (u : Ω → A → ℝ) (menu : Set A)
    (a : A) :
    (∀ v : Ω → A → ℝ, (∀ s, (Preference.ofUtility (u s)).IsRepresentedBy (v s)) →
      ∀ b ∈ menu, p.expect (fun s => v s b) ≤ p.expect (fun s => v s a)) ↔
    ∀ s, 0 < p.pmf s → ∀ b ∈ menu, u s b ≤ u s a := by
  constructor
  · intro h
    apply (rescaling_robust_iff p u menu a).mp
    intro w hw b hb
    apply h (fun s x => w s * u s x) _ b hb
    intro s x y
    change u s x ≤ u s y ↔ w s * u s x ≤ w s * u s y
    constructor
    · exact fun hxy => mul_le_mul_of_nonneg_left hxy (hw s).le
    · intro hxy
      by_contra! hbad
      exact (not_lt_of_ge hxy) (mul_lt_mul_of_pos_left hbad (hw s))
  · intro h v hv b hb
    exact p.expect_mono_of_support _ _ fun s hs =>
      (hv s b a).mp (h s (Finset.mem_filter.mp hs).2 b hb)

end MathEconLib.Welfare.OrdinalInformation
