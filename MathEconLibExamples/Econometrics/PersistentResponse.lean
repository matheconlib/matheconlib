/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# How much of an impulse response can be permanent?

A shock raises earnings by a permanent level and finitely many temporary components.
Each temporary component has nonnegative impact and retains a fraction in `[0, ρ]` each
period, with `ρ < 1`. The econometrician observes the exact responses at dates 0, 1 and 2.
The number of components and their retention rates are unknown. Retention zero permits
an impact that disappears after date 0.

For a positive last drop and positive second difference, `identifiedSet_eq_Icc` gives
both sharp bounds. Every value between them can be implemented using at most two temporary
components, one of which disappears immediately. The interval is empty when the data
contradict the cap. `mem_iff` also covers flat or increasing records.

This is the order-two moment problem on a bounded interval after subtracting a candidate
permanent level. The target is the constant component of the response.
The model has no measurement error or offsetting shocks.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Econometrics.PersistentResponse

open MathEconLib.Identification

/-- The temporary part at date `t`, from pairs of impact and retention. -/
def temporary (l : List (ℝ × ℝ)) (t : ℕ) : ℝ :=
  (l.map fun z ↦ z.1 * z.2 ^ t).sum

/-- A nonnegative permanent level and temporary components satisfying the retention cap. -/
def admissible (ρ : ℝ) : Set (ℝ × List (ℝ × ℝ)) :=
  {m | 0 ≤ m.1 ∧ ∀ z ∈ m.2, 0 ≤ z.1 ∧ z.2 ∈ Set.Icc 0 ρ}

/-- The first three responses, starting on impact. -/
def observations (m : ℝ × List (ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (m.1 + temporary m.2 0, m.1 + temporary m.2 1, m.1 + temporary m.2 2)

variable {ρ a b c p : ℝ}

private theorem test (l : List (ℝ × ℝ)) (hl : ∀ z ∈ l, 0 ≤ z.1 ∧ z.2 ∈ Set.Icc 0 ρ)
    (u v w : ℝ) (h : ∀ r ∈ Set.Icc 0 ρ, 0 ≤ u + v * r + w * r ^ 2) :
    0 ≤ u * temporary l 0 + v * temporary l 1 + w * temporary l 2 := by
  induction l with
  | nil => simp [temporary]
  | cons z l ih =>
    obtain ⟨hz, hr⟩ := hl z (by simp)
    have htail := ih fun z hz ↦ hl z (List.mem_cons_of_mem _ hz)
    have hhead := mul_nonneg hz (h z.2 hr)
    simp only [temporary, List.map_cons, List.sum_cons, pow_zero, pow_one] at htail ⊢
    linarith only [htail, hhead]

private theorem realize {x y z : ℝ} (hρ : 0 ≤ ρ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hcap : z ≤ ρ * y) (hdet : y ^ 2 ≤ x * z) :
    ∃ l : List (ℝ × ℝ), l.length ≤ 2 ∧ (∀ s ∈ l, 0 ≤ s.1 ∧ s.2 ∈ Set.Icc 0 ρ) ∧
      temporary l 0 = x ∧ temporary l 1 = y ∧ temporary l 2 = z := by
  rcases hz.eq_or_lt with he | hpos
  · subst z
    have hy0 : y = 0 := by nlinarith
    exact ⟨[(x, 0)], by simp [temporary, hx, hρ, hy0]⟩
  have hyp : 0 < y := hy.lt_of_ne fun he ↦ by rw [← he, mul_zero] at hcap; exact hpos.not_ge hcap
  have hw := (div_le_iff₀ hpos).mpr hdet
  refine ⟨[(x - y ^ 2 / z, 0), (y ^ 2 / z, z / y)], by simp, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨sub_nonneg.mpr hw, le_rfl, hρ⟩
    · exact ⟨div_nonneg (sq_nonneg _) hz, div_nonneg hz hy, (div_le_iff₀ hyp).mpr hcap⟩
  · simp [temporary]
  · simp [temporary]
    field_simp
  · simp [temporary]
    field_simp

/-- A test with no shape restrictions on the observations. The last inequality is the determinant
condition for the first three moments of the temporary response. -/
theorem mem_iff (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    p ∈ identifiedSet (admissible ρ) observations Prod.fst (a, b, c) ↔
      0 ≤ p ∧ p ≤ a ∧ p ≤ b ∧ p ≤ c ∧ c - p ≤ ρ * (b - p) ∧
        (b - p) ^ 2 ≤ (a - p) * (c - p) := by
  rw [mem_identifiedSet]
  constructor
  · rintro ⟨⟨p, l⟩, ⟨hp, hl⟩, he, rfl⟩
    simp only [observations, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp only [add_sub_cancel_left, le_add_iff_nonneg_right]
    have hx : 0 ≤ temporary l 0 := by simpa using test l hl 1 0 0 (by simp)
    have hy : 0 ≤ temporary l 1 := by simpa using test l hl 0 1 0 (by
      intro r hr
      simpa using hr.1)
    have hz : 0 ≤ temporary l 2 := by simpa using test l hl 0 0 1 (by
      intro r _
      simpa using sq_nonneg r)
    refine ⟨hp, hx, hy, hz, ?_, ?_⟩
    · linarith only [test l hl 0 ρ (-1) (fun r hr ↦ by
        nlinarith [mul_le_mul_of_nonneg_right hr.2 hr.1])]
    · rcases hx.eq_or_lt with heq | hpos
      · have h := test l hl 1 (-1) 0 (fun r hr ↦ by linarith [hr.2])
        have : temporary l 1 = 0 := by linarith
        simp [this, ← heq]
      · apply le_of_mul_le_mul_left _ hpos
        linarith only [test l hl (temporary l 1 ^ 2) (-2 * temporary l 1 * temporary l 0)
          (temporary l 0 ^ 2) (fun r _ ↦ by
            nlinarith only [sq_nonneg (temporary l 1 - temporary l 0 * r)])]
  · rintro ⟨hp, ha, hb, hc, hcap, hdet⟩
    obtain ⟨l, _, hl, h₀, h₁, h₂⟩ := realize hρ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      (sub_nonneg.mpr hc) hcap hdet
    exact ⟨(p, l), ⟨hp, hl⟩, by simp [observations, h₀, h₁, h₂], rfl⟩

/-- A known ceiling on temporary retention supplies the lower endpoint. The upper endpoint
uses only the three responses. The interval convention includes incompatible observations. -/
theorem identifiedSet_eq_Icc (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hbc : c < b)
    (hd : 0 < a - 2 * b + c) :
    identifiedSet (admissible ρ) observations Prod.fst (a, b, c) =
      Set.Icc (max 0 ((c - ρ * b) / (1 - ρ))) ((a * c - b ^ 2) / (a - 2 * b + c)) := by
  ext p
  rw [mem_iff hρ hρ', Set.mem_Icc, max_le_iff, div_le_iff₀ (sub_pos.mpr hρ'), le_div_iff₀ hd]
  constructor
  · rintro ⟨hp, _, _, _, hcap, hdet⟩
    exact ⟨⟨hp, by linarith⟩, by linarith⟩
  · rintro ⟨⟨hp, hcap⟩, hdet⟩
    have hc : p ≤ c := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [hdet, sq_nonneg (b - c)]
    exact ⟨hp, by linarith, by linarith, hc, by linarith, by linarith⟩

/-- Even an unrestricted finite population of decay rates needs only two representatives
to reproduce the data and the target simultaneously. -/
theorem two_components_suffice (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (h : p ∈ identifiedSet (admissible ρ) observations Prod.fst (a, b, c)) :
    ∃ l : List (ℝ × ℝ), l.length ≤ 2 ∧ (p, l) ∈ admissible ρ ∧
      observations (p, l) = (a, b, c) := by
  obtain ⟨hp, ha, hb, hc, hcap, hdet⟩ := (mem_iff hρ hρ').mp h
  obtain ⟨l, hn, hl, h₀, h₁, h₂⟩ := realize hρ (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    (sub_nonneg.mpr hc) hcap hdet
  exact ⟨l, hn, ⟨hp, hl⟩, by simp [observations, h₀, h₁, h₂]⟩

/-- With retention capped at two thirds, the permanent increase can range from 2 to 4. -/
theorem earnings_example :
    identifiedSet (admissible (2 / 3)) observations Prod.fst (12, 8, 6) = Set.Icc 2 4 := by
  rw [identifiedSet_eq_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

end MathEconLib.Examples.Econometrics.PersistentResponse
