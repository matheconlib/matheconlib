/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ProtectionForecast

/-!
# Staged protection and abandonment

Before the report, pay a sunk fee for each prepared firm. Preparation changes
the duration and quote for later completion but supplies no current protection.
The initial shield is chosen jointly with preparation. Fees are paid even for
unused preparations, including any redundant overlap with the initial shield.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset ProtectionTiming

/-- Terms available to firms prepared before the report. -/
structure StagedProtection (ι Ω R : Type*) where
  /-- Technology and prices without preparation. -/
  base : ProtectionTiming ι Ω R
  /-- Sunk charge in present units. -/
  fee : ι → R
  /-- Construction time remaining after the report. -/
  remaining : Ω → ι → ℕ
  /-- Completion quote before discounting. -/
  finish : Ω → ι → R

namespace StagedProtection

variable {ι Ω R S : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
  (p : StagedProtection ι Ω R)

/-- Only prepared firms get the revised completion terms. -/
def afterPrep (a : Finset ι) : ProtectionTiming ι Ω R :=
  { p.base with
    duration := fun w i => if i ∈ a then p.remaining w i else p.base.duration w i
    quote := fun w i => if i ∈ a then p.finish w i else p.base.quote w i }

variable [DecidableEq S] [AddCommMonoid R] [LinearOrder R] [Mul R] [Nonempty Ω]
  (s : Ω → S) (d : ℕ)

/-- Optimized expenditure including preparation, paid once before learning. -/
def cost (a : Finset ι) : R := (p.afterPrep a).reportCost s d + ∑ i ∈ a, p.fee i

theorem cost_empty : p.cost s d ∅ = p.base.reportCost s d := by
  have h : p.afterPrep ∅ = p.base := by simp [afterPrep]
  simp [cost, h]

/-- An optimal portfolio with no redundant preparations exists. -/
theorem exists_minimal :
    ∃ a, (∀ b, p.cost s d a ≤ p.cost s d b) ∧
      ∀ b, b ⊂ a → p.cost s d a < p.cost s d b := by
  let f := p.cost s d
  obtain ⟨x, _, hx⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨a, ha, hm⟩ := exists_min_image (univ.filter fun b => f b = f x) card
    ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have he := (mem_filter.mp ha).2
  refine ⟨a, fun b => he.trans_le (hx b (mem_univ _)), fun b hb => ?_⟩
  by_contra! hn
  have h : f b = f x := le_antisymm (hn.trans_eq he) (hx b (mem_univ _))
  exact (card_lt_card hb).not_ge (hm b (mem_filter.mpr ⟨mem_univ _, h⟩))

variable [AddLeftMono R]

/-- Least cost among portfolios containing the firm, excluding its own fee. -/
def preparedBase (i : ι) : R :=
  univ.inf' univ_nonempty fun a : Finset ι =>
    (p.afterPrep (insert i (a.erase i))).reportCost s d + ∑ j ∈ a.erase i, p.fee j

/-- Best alternative if preparation of this firm is unavailable. -/
def without (i : ι) : R :=
  univ.inf' univ_nonempty fun a : Finset ι => p.cost s d (a.erase i)

/-- Exact fee test allowing all other preparations and orders to adjust. -/
theorem prepare_iff (i : ι) :
    (∃ a, i ∈ a ∧ ∀ b, p.cost s d a ≤ p.cost s d b) ↔
      p.preparedBase s d i + p.fee i ≤ p.without s d i := by
  let f := fun a : Finset ι =>
    (p.afterPrep (insert i (a.erase i))).reportCost s d + ∑ j ∈ a.erase i, p.fee j
  have he (a : Finset ι) : f a + p.fee i = p.cost s d (insert i (a.erase i)) := by
    simp only [f, cost, sum_insert (notMem_erase _ _), add_assoc]
    rw [add_comm (p.fee i)]
  constructor
  · rintro ⟨a, ha, h⟩
    refine le_inf' _ _ fun b _ => ?_
    exact (add_le_add_left (inf'_le f (mem_univ a)) _).trans
      ((he a).trans_le (by rw [insert_erase ha]; exact h _))
  · intro h
    obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty f
    refine ⟨insert i (a.erase i), mem_insert_self _ _, fun b => ?_⟩
    rw [← he, ← ha]
    by_cases hb : i ∈ b
    · exact (add_le_add_left (inf'_le f (mem_univ b)) _).trans_eq
        ((he b).trans (by rw [insert_erase hb]))
    · exact h.trans ((inf'_le (fun c : Finset ι => p.cost s d (c.erase i))
        (mem_univ b)).trans_eq (by rw [erase_eq_of_notMem hb]))

/-- Remove a preparation when a replacement initial shield preserves the
final orders and costs at most the saved fee more in every revision. -/
private theorem replace_prep {a : Finset ι} {i : ι} (hi : i ∈ a)
    {x : Schedule ι Ω} (hx : x ∈ (p.afterPrep a).policies s d)
    (ho : ∀ w, (p.afterPrep a).bill x w ≤ (p.afterPrep a).reportCost s d)
    (b : Finset ι) (hb : b ∈ robustPlans p.base.exposed p.base.current p.base.essential)
    (hs : x.1 ⊆ b) (hf : ∀ w, b ⊆ x.2 w) (hn : ∀ w, i ∉ x.2 w \ b)
    (hc : ∀ w, (∑ j ∈ b, p.base.initial j) +
      (∑ j ∈ x.2 w \ b, p.base.discount w * (p.afterPrep a).quote w j) ≤
      (p.afterPrep a).bill x w + p.fee i) :
    p.cost s d (a.erase i) ≤ p.cost s d a := by
  obtain ⟨hm, hr, hd⟩ := mem_filter.mp hx
  have hsub (w : Ω) : x.2 w \ b ⊆ x.2 w \ x.1 := sdiff_subset_sdiff Subset.rfl hs
  have hne (w : Ω) (j : ι) (hj : j ∈ x.2 w \ b) : j ≠ i :=
    fun he => hn w (he ▸ hj)
  have ht (w : Ω) (j : ι) (hj : j ∈ x.2 w \ b) :
      d + (p.afterPrep (a.erase i)).duration w j ≤ p.base.deadline w := by
    simpa [afterPrep, hne w j hj] using hd w j (hsub w hj)
  unfold cost
  rw [← sum_erase_add a p.fee hi, add_comm (∑ j ∈ a.erase i, p.fee j), ← add_assoc]
  apply add_le_add_left
  apply ((p.afterPrep (a.erase i)).reportCost_le_iff s d _).mpr
  refine ⟨(b, x.2), mem_filter.mpr ⟨(ProtectionTiming.mem_schedules _ _).mpr
    ⟨hb, fun w => ⟨hf w, (((p.afterPrep a).mem_schedules _).mp hm).2 w |>.2.1,
      fun j hj => (Nat.le_add_left _ d).trans (ht w j hj)⟩⟩, hr, ht⟩, fun w => ?_⟩
  refine le_trans ?_ ((hc w).trans (add_le_add_left (ho w) _))
  unfold bill
  apply add_le_add_right
  apply sum_le_sum
  intro j hj
  simp [afterPrep, hne w j hj]

/-- If deleting a preparation strictly raises optimized expenditure, every
optimal policy uses it in some revision. Under monotone propagation and no
all-in discount, every such policy also abandons it in another revision. -/
theorem exercise_and_abandon {a : Finset ι} {i : ι} (hi : i ∈ a)
    (hneed : p.cost s d a < p.cost s d (a.erase i))
    (hm : Monotone p.base.exposed) (hp : 0 ≤ p.fee i)
    (hn : ∀ w, p.base.initial i ≤ p.base.discount w * p.finish w i + p.fee i)
    {x : Schedule ι Ω} (hx : x ∈ (p.afterPrep a).policies s d)
    (ho : ∀ w, (p.afterPrep a).bill x w ≤ (p.afterPrep a).reportCost s d) :
    (∃ w, i ∈ x.2 w \ x.1) ∧ ∃ v, i ∉ x.2 v := by
  obtain ⟨hs, hf⟩ := ((p.afterPrep a).mem_schedules x).mp (mem_filter.mp hx).1
  have hex : ∃ w, i ∈ x.2 w \ x.1 := by
    by_contra! h
    apply hneed.not_ge
    exact p.replace_prep s d hi hx ho x.1 hs Subset.rfl (fun w => (hf w).1) h
      (fun w => le_add_of_nonneg_right hp)
  refine ⟨hex, ?_⟩
  obtain ⟨w, hw⟩ := hex
  have hout := (mem_sdiff.mp hw).2
  by_contra! hall
  apply hneed.not_ge
  apply p.replace_prep s d hi hx ho (insert i x.1) _ (subset_insert _ _)
    (fun v => insert_subset (hall v) (hf v).1)
    (fun _ h => (mem_sdiff.mp h).2 (mem_insert_self _ _))
  · intro v
    let q := fun j => p.base.discount v * (p.afterPrep a).quote v j
    have he : p.base.initial i ≤ q i + p.fee i := by
      simpa [q, afterPrep, hi] using hn v
    change _ + (∑ j ∈ x.2 v \ insert i x.1, q j) ≤
      ((∑ j ∈ x.1, p.base.initial j) + ∑ j ∈ x.2 v \ x.1, q j) + p.fee i
    rw [sum_insert hout, sdiff_insert, ← sum_erase_add _ q (mem_sdiff.mpr ⟨hall v, hout⟩)]
    exact (add_le_add_left (add_le_add_left he _) _).trans_eq (by ac_rfl)
  · apply (mem_robustPlans _ _ _ _).mpr
    intro u hu
    exact ((mem_robustPlans _ _ _ _).mp hs u hu).mono_right
      (failures_anti p.base.exposed u hm (subset_insert _ _))

/-- Without informative reports, staged work cannot improve the optimum
unless it offers a price advantage or propagation violates monotonicity. -/
theorem common_order_le (hm : Monotone p.base.exposed) (hp : ∀ i, 0 ≤ p.fee i)
    (hn : ∀ w i, p.base.initial i ≤ p.base.discount w * p.finish w i + p.fee i)
    (a : Finset ι) :
    p.base.reportCost (fun _ => ()) d ≤ p.cost (fun _ => ()) d a := by
  let t : Ω → Unit := fun _ => ()
  obtain ⟨b, hb, hmin⟩ := p.exists_minimal t d
  have he : b = ∅ := by
    by_contra h
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨x, hx, ho⟩ := ((p.afterPrep b).reportCost_le_iff t d _).mp le_rfl
    obtain ⟨⟨w, hw⟩, v, hv⟩ := p.exercise_and_abandon t d hi
      (hmin _ (erase_ssubset hi)) hm (hp i) (fun u => hn u i) hx ho
    have eq := (mem_filter.mp hx).2.1 w v rfl
    exact hv (eq ▸ (mem_sdiff.mp hw).1)
  exact (p.cost_empty t d).symm.trans_le (he ▸ hb a)

end StagedProtection
end MathEconLib.ComparativeStatics.IndustrialResilience
