/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.HarvestGuarantee
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Liquid reserves for correlated harvest defaults

The guarantee fund pays lenders. Household relief is budgeted separately.
Strict exceedance counts only unpaid calls. With normalized scenario weights
its mass is a probability. Stress testing also covers zero-weight scenarios.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover.HarvestGuarantee

open Finset

variable {W Ω : Type*} [Fintype W] [Fintype Ω]

/-- Total guarantee calls on one book after a joint harvest. -/
def calls (m z : W → ℝ) (Y : Ω → W → ℝ) (ω : Ω) :=
  ∑ i, loss (m i) (Y ω i) (z i)

omit [Fintype Ω] in
theorem calls_bounds (m z : W → ℝ) (Y : Ω → W → ℝ) (hz : ∀ i, 0 ≤ z i) (ω : Ω) :
    0 ≤ calls m z Y ω ∧ calls m z Y ω ≤ ∑ i, z i := by
  exact ⟨sum_nonneg fun _ _ => le_max_left _ _, sum_le_sum fun i _ =>
    max_le (hz i) (sub_le_self _ (le_max_left _ _))⟩

omit [Fintype Ω] in
/-- A scenario is fundable precisely when there are protected collections
and nonnegative lender transfers within the reserve. -/
theorem fundable_iff (m z : W → ℝ) (Y : Ω → W → ℝ) (hz : ∀ i, 0 ≤ z i) (ω : Ω) (R : ℝ) :
    (∃ d g : W → ℝ, (∑ i, g i) ≤ R ∧ ∀ i, 0 ≤ d i ∧ d i ≤ z i ∧
      d i ≤ max 0 (Y ω i - m i) ∧ 0 ≤ g i ∧ z i ≤ d i + g i) ↔ calls m z Y ω ≤ R := by
  constructor
  · rintro ⟨d, g, hg, hi⟩
    apply le_trans _ hg
    apply sum_le_sum
    intro i _
    obtain ⟨_, _, hd, hn, he⟩ := hi i
    exact minimum_guarantee hn hd he
  · intro h
    refine ⟨fun i => repay (m i) (Y ω i) (z i), fun i => loss (m i) (Y ω i) (z i),
      h, fun i => ?_⟩
    obtain ⟨hn, hl, he, _⟩ := settlement (m := m i) (y := Y ω i) (hz i)
    exact ⟨hn, hl, min_le_right _ _, le_max_left _ _, he.ge⟩

omit [Fintype Ω] in
/-- A stress state witnesses the least reserve covering every modeled harvest. -/
theorem stress_reserve [Finite Ω] [Nonempty Ω] (m z : W → ℝ) (Y : Ω → W → ℝ) :
    ∃ ω, ∀ R, (∀ i, calls m z Y i ≤ R) ↔ calls m z Y ω ≤ R := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨ω, _, hw⟩ := univ.exists_max_image (calls m z Y) univ_nonempty
  exact ⟨ω, fun _ => ⟨fun h => h ω, fun h i => (hw i (mem_univ _)).trans h⟩⟩

/-- Mass of states in which the fund falls short. -/
def breach (π D : Ω → ℝ) (R : ℝ) := ∑ i, if R < D i then π i else 0

variable {π D : Ω → ℝ} {ε : ℝ}

theorem breach_anti (hp : ∀ i, 0 ≤ π i) : Antitone (breach π D) := by
  intro x y h
  apply sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | exact hp i | linarith

theorem zero_breach (hp : ∀ i, 0 ≤ π i) (R : ℝ) :
    breach π D R = 0 ↔ ∀ i, 0 < π i → D i ≤ R := by
  unfold breach
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => by split <;> first | exact hp i | exact le_rfl)]
  constructor
  · intro h i hi
    by_contra! hn
    exact hi.ne' (by simpa [hn] using h i (mem_univ _))
  · intro h i _
    split
    · rename_i hi
      exact le_antisymm (le_of_not_gt fun he => hi.not_ge (h i he)) (hp i)
    · rfl

/-- The reserve is an actual loss level. At that level the strictly worse
states fit the tolerance, but including ties exceeds it. -/
theorem reserve (hp : ∀ i, 0 ≤ π i) (he : 0 ≤ ε) (ht : ε < ∑ i, π i) (D : Ω → ℝ) :
    ∃ w, (ε < ∑ i, if D w ≤ D i then π i else 0) ∧
      ∀ R, breach π D R ≤ ε ↔ D w ≤ R := by
  have hn : (univ : Finset Ω).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
    exact ht.not_ge he
  let S := univ.filter fun w => ε < ∑ i, if D w ≤ D i then π i else 0
  obtain ⟨j, _, hj⟩ := univ.exists_min_image D hn
  have hS : j ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa only [ite_eq_left (hj _ (mem_univ _))] using ht
  obtain ⟨w, hw, hm⟩ := S.exists_max_image D ⟨j, hS⟩
  have hw' := (mem_filter.mp hw).2
  refine ⟨w, hw', fun R => ⟨?_, ?_⟩⟩
  · intro h
    by_contra! hl
    apply hw'.not_ge
    refine le_trans ?_ h
    apply sum_le_sum
    intro i _
    split_ifs <;> first | exact le_rfl | exact hp i | linarith
  · intro h
    apply le_trans (breach_anti hp h)
    by_contra! hh
    let T := univ.filter fun i => D w < D i
    have hT : T.Nonempty := by
      by_contra hem
      have heq : breach π D (D w) = 0 := by
        rw [zero_breach hp]
        exact fun i _ => le_of_not_gt fun hi => hem ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      exact hh.not_ge (heq.le.trans he)
    obtain ⟨u, hu, hmin⟩ := T.exists_min_image D hT
    apply (mem_filter.mp hu).2.not_ge
    apply hm
    refine mem_filter.mpr ⟨mem_univ _, hh.trans_le ?_⟩
    apply sum_le_sum
    intro i hi
    by_cases hwi : D w < D i
    · rw [ite_eq_left hwi, ite_eq_left (hmin i (mem_filter.mpr ⟨hi, hwi⟩))]
    · rw [ite_eq_right hwi]
      split <;> first | exact hp i | exact le_rfl

omit [Fintype Ω] in
/-- Pooling strictly lowers the sum of stand-alone stress reserves exactly
when no harvest realizes all household peaks simultaneously. -/
theorem pooling [Finite Ω] (m z : W → ℝ) (Y : Ω → W → ℝ) (peak : W → Ω)
    (hp : ∀ i ω, loss (m i) (Y ω i) (z i) ≤ loss (m i) (Y (peak i) i) (z i)) :
    (∃ R, R < (∑ i, loss (m i) (Y (peak i) i) (z i)) ∧ ∀ ω, calls m z Y ω ≤ R) ↔
      ¬ ∃ ω, ∀ i, loss (m i) (Y ω i) (z i) = loss (m i) (Y (peak i) i) (z i) := by
  classical
  constructor
  · rintro ⟨R, hr, hc⟩ ⟨ω, hω⟩
    exact hr.not_ge ((sum_congr rfl fun i _ => (hω i).symm).le.trans (hc ω))
  · intro h
    cases isEmpty_or_nonempty Ω with
    | inl he =>
      refine ⟨(∑ i, loss (m i) (Y (peak i) i) (z i)) - 1, ?_, fun ω => isEmptyElim ω⟩
      exact sub_lt_self _ zero_lt_one
    | inr hn =>
      obtain ⟨ω, hw⟩ := stress_reserve m z Y
      refine ⟨calls m z Y ω, ?_, (hw _).mpr le_rfl⟩
      have hi := fun i (_ : i ∈ univ) => hp i ω
      refine lt_of_le_of_ne (sum_le_sum hi) fun he => h ⟨ω, fun i => ?_⟩
      exact (sum_eq_sum_iff_of_le hi).mp he i (mem_univ _)

namespace Pair

/-- Two unit loans with unit protected income. A true coordinate marks failure. -/
def harvest (ω : Bool × Bool) (i : Bool) : ℝ :=
  if (if i then ω.1 else ω.2) then 1 else 2

/-- Equal marginal failure rates, with joint failure probability t. -/
def mass (t : ℝ) (ω : Bool × Bool) : ℝ := if ω.1 = ω.2 then t else 1 / 2 - t

abbrev book := calls (fun _ => 1) (fun _ => 1) harvest

theorem fixed_marginals {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    (∀ ω, 0 ≤ mass t ω) ∧ (∑ ω, mass t ω) = 1 ∧
    (∀ i, (∑ ω, mass t ω * loss 1 (harvest ω i) 1) = 1 / 2) ∧
    (∑ ω, mass t ω * book ω) = 1 := by
  refine ⟨fun ω => ?_, ?_, fun i => ?_, ?_⟩
  · unfold mass
    split <;> linarith
  · simp [Fintype.sum_prod_type, mass]
    linarith
  · cases i <;> norm_num [Fintype.sum_prod_type, mass, harvest, loss]
  · norm_num [Fintype.sum_prod_type, book, calls, mass, harvest, loss]
    linarith

theorem tail (t R : ℝ) :
    breach (mass t) book R =
      if R < 0 then 1 else if R < 1 then 1 - t else if R < 2 then t else 0 := by
  norm_num [breach, Fintype.sum_prod_type, book, calls, mass, harvest, loss]
  simp only [show (R < 0 ∨ R < 1) ↔ R < 1 from
    or_iff_right_of_imp (fun h => h.trans zero_lt_one)]
  split_ifs <;> linarith

/-- Exact reserve including both probability ties. -/
theorem reserve_iff {t ε : ℝ} (hu : t ≤ 1 / 2) (he : 0 ≤ ε) (hl : ε < 1) (R : ℝ) :
    breach (mass t) book R ≤ ε ↔
      (if ε < t then (2 : ℝ) else if ε < 1 - t then 1 else 0) ≤ R := by
  rw [tail]
  split_ifs <;> constructor <;> intro h <;> linarith

end Pair

end MathEconLib.Examples.PortfolioCover.HarvestGuarantee
