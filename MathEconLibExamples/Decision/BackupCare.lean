/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing backup care with unknown dependence

The two coordinates indicate primary and backup failure, respectively. A household
pays a fixed fee before either outcome is known. The four-cell construction realizes
the entire Fréchet–Hoeffding interval (Nelsen, An Introduction to Copulas, Thm 2.2.3).
For labor-supply context see Heckman (1974), Effects of Child-Care Programs on
Women's Work Effort. All numerical inputs here are illustrative.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.Decision.BackupCare

/-- A law of the two failure indicators with prescribed failure probabilities. -/
def Marginals (d : FinDist (Bool × Bool)) (p q : ℝ) : Prop :=
  d (true, true) + d (true, false) = p ∧ d (true, true) + d (false, true) = q

/-- Probability of saving a shift. -/
def rescue (d : FinDist (Bool × Bool)) : ℝ :=
  d.probEvent {x | x = (true, false)}

theorem rescue_eq (d : FinDist (Bool × Bool)) : rescue d = d (true, false) := by
  rw [rescue, FinDist.probEvent_eq_sum_ite]
  simp

/-- Compare expected costs, including the fee even when the primary provider works. -/
theorem buy_iff_fee_le (d : FinDist (Bool × Bool)) (L f : ℝ) :
    f + d.expect (fun x ↦ if x.1 = true ∧ x.2 = true then L else 0) ≤
      d.expect (fun x ↦ if x.1 = true then L else 0) ↔ f ≤ L * rescue d := by
  rw [rescue_eq]
  suffices f + d (true, true) * L ≤ d (true, true) * L + d (true, false) * L ↔
      f ≤ L * d (true, false) by
    simpa [FinDist.expect, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul] using this
  constructor <;> intro h <;> linarith

/-- Sharp bounds on the rescue probability, with an explicit joint law for every point. -/
theorem exists_rescue_prob_iff {p q : ℝ} (r : ℝ) :
    (∃ d, Marginals d p q ∧ rescue d = r) ↔
      r ∈ Set.Icc (max 0 (p - q)) (min p (1 - q)) := by
  constructor
  · rintro ⟨d, ⟨h₁, h₂⟩, rfl⟩
    rw [rescue_eq]
    have ht := d.sum_one
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, FinDist.pmf_eq_coe] at ht
    have h00 : 0 ≤ d (false, false) := d.nonneg _
    have h01 : 0 ≤ d (false, true) := d.nonneg _
    have h11 : 0 ≤ d (true, true) := d.nonneg _
    exact ⟨max_le (d.nonneg _) (by linarith), le_min (by linarith) (by linarith)⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨hr, hd⟩ := max_le_iff.mp hl
    obtain ⟨ha, hb⟩ := le_min_iff.mp hu
    let mass : Bool × Bool → ℝ := fun x ↦
      if x.1 then (if x.2 then p - r else r) else (if x.2 then q - p + r else 1 - q - r)
    have hn : ∀ x, 0 ≤ mass x := by
      rintro ⟨a, b⟩
      cases a <;> cases b <;> simp [mass] <;> linarith
    have ht : ∑ x, mass x = 1 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, mass, Bool.false_eq_true,
        ite_false, ite_true]
      ring
    let d : FinDist (Bool × Bool) := ⟨mass, hn, ht⟩
    refine ⟨d, ⟨?_, ?_⟩, ?_⟩
    · change p - r + r = p
      ring
    · change p - r + (q - p + r) = q
      ring
    · rw [rescue_eq]
      rfl

/-- Exact identified set of reservation fees, including a zero missed-shift loss. -/
theorem exists_price_iff {p q L : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L) (f : ℝ) :
    (∃ d, Marginals d p q ∧ L * rescue d = f) ↔
      f ∈ Set.Icc (L * max 0 (p - q)) (L * min p (1 - q)) := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hl, hu⟩ := (exists_rescue_prob_iff (p := p) (q := q) (rescue d)).mp ⟨d, hd, rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left hl hL, mul_le_mul_of_nonneg_left hu hL⟩
  · rintro ⟨hl, hu⟩
    rcases hL.eq_or_lt with h | h
    · subst L
      have hb : max 0 (p - q) ≤ min p (1 - q) := by
        obtain ⟨hp₀, hp₁⟩ := hp
        obtain ⟨hq₀, hq₁⟩ := hq
        exact max_le (le_min hp₀ (by linarith)) (le_min (by linarith) (by linarith))
      obtain ⟨d, hd, _⟩ := (exists_rescue_prob_iff (p := p) (q := q) _).mpr ⟨le_rfl, hb⟩
      exact ⟨d, hd, by linarith⟩
    · obtain ⟨d, hd, he⟩ := (exists_rescue_prob_iff (p := p) (q := q) (f / L)).mpr
        ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩
      exact ⟨d, hd, by rw [he, mul_div_cancel₀ _ h.ne']⟩

end MathEconLibExamples.Decision.BackupCare
