/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rainfall reports and hard feasibility

L. V. Kantorovich and A. B. Gorstko, Оптимальные решения в экономике
(Nauka, 1972), pp. 120–121, substitute exact wet/dry water balances into
a two-crop problem. The first identity below gives that substitution.
The finite report theorem is a modern extension. It permits excess rainfall,
requires nonnegative irrigation and protects every listed scenario, even one
whose prior mass is zero. Gross yield is fixed when the water target is met.
-/

@[expose] public section

open MathEconLib.Probability Finset

namespace MathEconLib.Examples.Decision.IrrigationReports

/-- With exact balance, a common rain realization affects revenue through a
constant. This identity is physically applicable when both deficits are nonnegative. -/
theorem twoCrops (revenue₁ revenue₂ b₁ b₂ price rain land x : ℝ) :
    x * (revenue₁ - price * (b₁ - rain)) + (land - x) * (revenue₂ - price * (b₂ - rain)) =
    land * (revenue₂ - price * (b₂ - rain)) +
      x * ((revenue₁ - revenue₂) - price * (b₁ - b₂)) := by
  ring

variable {Ω R : Type*}

noncomputable def deficit (b : ℝ) (rain : Ω → ℝ) (i : Ω) := max (b - rain i) 0

/-- A report has one action. Feasibility on a zero-probability row is still required. -/
def Covers (d : Ω → ℝ) (report : Ω → R) (water : R → ℝ) :=
  ∀ i, d i ≤ water (report i)

theorem covers_iff (b : ℝ) (rain : Ω → ℝ) (report : Ω → R) (water : R → ℝ) :
    Covers (deficit b rain) report water ↔
      ∀ i, b ≤ water (report i) + rain i ∧ 0 ≤ water (report i) := by
  simp only [Covers, deficit, max_le_iff, sub_le_iff_le_add]

variable [Fintype Ω]

/-- Largest requirement in each report cell, with zero on unused labels. -/
noncomputable def peak (d : Ω → ℝ) (report : Ω → R) (r : R) : ℝ := by
  classical
  let s := (univ.filter fun i => report i = r).image d
  exact if hs : s.Nonempty then s.max' hs else 0

theorem peak_le_iff (d : Ω → ℝ) (report : Ω → R) (i : Ω) (x : ℝ) :
    peak d report (report i) ≤ x ↔ ∀ j, report j = report i → d j ≤ x := by
  classical
  let s := univ.filter fun j => report j = report i
  have hs : (s.image d).Nonempty :=
    ⟨d i, mem_image_of_mem d (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩
  unfold peak
  rw [dite_eq_left hs, max'_le_iff]
  simp

theorem peak_covers (d : Ω → ℝ) (report : Ω → R) :
    Covers d report (peak d report) :=
  fun i => (peak_le_iff d report i _).mp le_rfl i rfl

/-- The reported peak attains minimum expected use, hence minimum cost for any
fixed nonnegative unit price. The report alphabet can be infinite. -/
theorem optimal (μ : FinDist Ω) (d : Ω → ℝ) (report : Ω → R)
    (water : R → ℝ) (hw : Covers d report water) :
    μ.expect (peak d report ∘ report) ≤ μ.expect (water ∘ report) := by
  apply μ.expect_mono
  intro i
  apply (peak_le_iff d report i (water (report i))).mpr
  intro j hj
  rw [← hj]
  exact hw j

/-- With hard feasibility, equality of expected cost at a positive unit price
forces exact service at every state of positive prior mass. -/
theorem exact_iff (μ : FinDist Ω) (d : Ω → ℝ) (report : Ω → R)
    (water : R → ℝ) (hw : Covers d report water) :
    μ.expect (water ∘ report) = μ.expect d ↔
      ∀ i, 0 < μ.pmf i → water (report i) = d i := by
  constructor
  · intro h i hi
    have he : μ.expect (fun j => d j - (water ∘ report) j) = 0 := by
      rw [μ.expect_sub, h, sub_self]
    have hle : ∀ j, d j - (water ∘ report) j ≤
        μ.expect (fun k => d k - (water ∘ report) k) := by
      intro j
      rw [he]
      exact sub_nonpos.mpr (hw j)
    have hzero := FinDist.eq_expect_of_pmf_pos_of_forall_le_expect
      (f := fun j => d j - (water ∘ report) j) hle hi
    exact (sub_eq_zero.mp (hzero.trans he)).symm
  · intro h
    apply le_antisymm _ (μ.expect_mono _ _ hw)
    apply μ.expect_mono_of_support
    exact fun i hi => (h i (mem_filter.mp hi).2).le

/-- No information loss precisely when every listed state in each report cell
needs at most what each positive-mass state in that cell needs. -/
theorem lossless_iff (μ : FinDist Ω) (d : Ω → ℝ) (report : Ω → R) :
    μ.expect (peak d report ∘ report) = μ.expect d ↔
      ∀ i, 0 < μ.pmf i → ∀ j, report j = report i → d j ≤ d i := by
  rw [exact_iff μ d report _ (peak_covers d report)]
  refine ⟨fun h i hi => (peak_le_iff d report i _).mp (h i hi).le, fun h i hi => ?_⟩
  exact le_antisymm ((peak_le_iff d report i _).mpr (h i hi)) (peak_covers d report i)

/-- Label set for an arbitrary finite prior. The maximum covers all null states,
and only needs a further label if no positive-mass state attains it. -/
noncomputable def keys (μ : FinDist Ω) (d : Ω → ℝ) (m : Ω) : Finset ℝ :=
  insert (d m) (μ.support.image d)

theorem lower_bound [DecidableEq R] (μ : FinDist Ω) (d : Ω → ℝ)
    (m : Ω) (hm : ∀ i, d i ≤ d m) (report : Ω → R) (water : R → ℝ)
    (hw : Covers d report water) (he : μ.expect (water ∘ report) = μ.expect d) :
    (keys μ d m).card ≤ (univ.image report).card := by
  let decode := fun r => min (water r) (d m)
  have hs : keys μ d m ⊆ (univ.image report).image decode := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_image.mpr ⟨report m, mem_image_of_mem _ (mem_univ _), min_eq_right (hw m)⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨report i, mem_image_of_mem _ (mem_univ _), ?_⟩
      have hh := (exact_iff μ d report water hw).mp he i (mem_filter.mp hi).2
      exact (congrArg (fun y => min y (d m)) hh).trans (min_eq_left (hm i))
  exact (card_le_card hs).trans card_image_le

/-- The lower bound is attained with real-valued messages and the identity decoder. -/
theorem attain (μ : FinDist Ω) (d : Ω → ℝ) (m : Ω) (hm : ∀ i, d i ≤ d m) :
    ∃ report : Ω → ℝ, Covers d report id ∧ μ.expect (id ∘ report) = μ.expect d ∧
      univ.image report = keys μ d m := by
  let report := fun i => if 0 < μ.pmf i then d i else d m
  have h : Covers d report id := by
    intro i
    change d i ≤ if 0 < μ.pmf i then d i else d m
    split
    · exact le_rfl
    · exact hm i
  have he := (exact_iff μ d report id h).mpr (fun i hi => ite_eq_left hi)
  refine ⟨report, h, he, eq_of_subset_of_card_le ?_ (lower_bound μ d m hm report id h he)⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  apply mem_insert.mpr
  by_cases hi : 0 < μ.pmf i
  · exact Or.inr (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, (ite_eq_left hi).symm⟩)
  · exact Or.inl (ite_eq_right hi)

/-- A must-cover zero-mass drought can make a pooled rain report costly even
when all positive-mass states have identical requirements. -/
theorem drought :
    let μ := FinDist.pure false
    let d := deficit 1 (fun dry : Bool => if dry then (0 : ℝ) else 1)
    let report := fun _ : Bool => ()
    μ.expect d = 0 ∧ μ.expect (peak d report ∘ report) = 1 := by
  intro μ d report
  have h₀ : d false = 0 := by simp [d, deficit]
  have h₁ : d true = 1 := by simp [d, deficit]
  unfold μ
  rw [FinDist.expect_pure, FinDist.expect_pure]
  exact ⟨h₀, le_antisymm ((peak_le_iff d report false _).mpr (by
    intro j _
    cases j
    · rw [h₀]
      exact zero_le_one
    · exact h₁.le)) (h₁.ge.trans (peak_covers d report true))⟩

end MathEconLib.Examples.Decision.IrrigationReports
