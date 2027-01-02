/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.MergerPolicy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-best merger screening

Conditional on a public signal, the regulator posts one worker payment and
one signed charge. Firms know the state, can negotiate a signed price, and
trade at indifference. Worker protection and a hard public funding limit
hold in each participating state, even one with zero weight.

The charge is revenue when positive and a subsidy when negative. Fiscal
value captures avoided distortionary finance less quadratic collection
or financing costs. Transfers themselves cancel in total surplus.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest

open MergerPolicy

/-- One information cell. Masses can be unnormalized. -/
structure Cell (Ω : Type) where
  joint : Ω → ℝ
  damage : Ω → ℝ
  mass : Ω → ℝ
  nonneg : ∀ i, 0 ≤ mass i

structure Finance where
  budget : ℝ
  peak : ℝ
  cost : ℝ
  budget_nonneg : 0 ≤ budget
  peak_nonneg : 0 ≤ peak
  cost_pos : 0 < cost

variable {Ω : Type} (C : Cell Ω) (F : Finance)

/-- Fiscal value is zero at zero charge. Its initial slope is twice
the cost coefficient times the revenue target. -/
def fiscal (t : ℝ) := F.cost * (F.peak ^ 2 - (F.peak - t) ^ 2)

/-- Recover the acceptance rule from the two participation constraints.
The price can depend on the state, but the policy cannot. -/
theorem ownership_consent (A D : Project) (q f d t : ℝ) :
    (∃ p, Consent A D q f d t p) ↔ d + t ≤ benefit A D q f + harm A D q := by
  rw [consent_iff, accounting]
  constructor <;> intro h <;> linarith

/-- Fixed terms, protection conditional on trade, and a per-deal subsidy cap. -/
def Allowed (d t : ℝ) : Prop :=
  0 ≤ d ∧ -F.budget ≤ t ∧ ∀ i, d + t ≤ C.joint i → C.damage i ≤ d

variable [Fintype Ω]

def score (c t : ℝ) :=
  ∑ i, if c ≤ C.joint i then C.mass i * (C.joint i - C.damage i + fiscal F t) else 0

/-- Prohibition has the same value as retaining independence. -/
def outcomes : Set ℝ :=
  {v | v = 0 ∨ ∃ d t, Allowed C F d t ∧ v = score C F (d + t) t}

/-- Largest worker loss among participating states, floored at zero.
The inserted zero also covers an empty cell. -/
def losses (c : ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image fun i ↦ if c ≤ C.joint i then C.damage i else 0)

def protection (c : ℝ) := (losses C c).max' ⟨0, by simp [losses]⟩

theorem protection_iff (c d : ℝ) :
    protection C c ≤ d ↔ 0 ≤ d ∧ ∀ i, c ≤ C.joint i → C.damage i ≤ d := by
  constructor
  · intro hl
    have h (v : ℝ) (hv : v ∈ losses C c) : v ≤ d :=
      (Finset.le_max' (losses C c) v hv).trans hl
    refine ⟨h 0 (by simp [losses]), fun i hi ↦ h _ ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, ite_eq_left hi⟩)
  · rintro ⟨hd, hm⟩
    suffices ∀ v ∈ losses C c, v ≤ d from this _ (Finset.max'_mem _ _)
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    split
    next h => exact hm i h
    next => exact hd

/-- Largest public charge consistent with cutoff c and worker protection. -/
def ceiling (c : ℝ) := c - protection C c

theorem terms_iff (c t : ℝ) :
    Allowed C F (c - t) t ↔ -F.budget ≤ t ∧ t ≤ ceiling C c := by
  unfold Allowed ceiling
  rw [sub_add_cancel]
  have he := protection_iff C c (c - t)
  constructor
  · rintro ⟨hd, hb, hw⟩
    exact ⟨hb, by linarith [he.mpr ⟨hd, hw⟩]⟩
  · rintro ⟨hb, ht⟩
    obtain ⟨hd, hw⟩ := he.mp (by linarith)
    exact ⟨hd, hb, hw⟩

/-- Exact public liquidity requirement for a fixed participation cutoff. -/
theorem budget_iff (c : ℝ) :
    (∃ t, Allowed C F (c - t) t) ↔ max 0 (protection C c - c) ≤ F.budget := by
  rw [max_le_iff, and_iff_right F.budget_nonneg]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hb, hu⟩ := (terms_iff C F c t).mp ht
    unfold ceiling at hu
    linarith
  · intro h
    exact ⟨-F.budget, (terms_iff C F _ _).mpr ⟨le_rfl, by unfold ceiling; linarith⟩⟩

def levy (c : ℝ) := min F.peak (ceiling C c)

def payment (c : ℝ) := c - levy C F c

def viable (c : ℝ) : Prop := -F.budget ≤ ceiling C c

theorem implement {c : ℝ} (h : viable C F c) : Allowed C F (payment C F c) (levy C F c) := by
  apply (terms_iff C F c _).mpr
  exact ⟨le_min (by linarith [F.budget_nonneg, F.peak_nonneg]) h, min_le_right _ _⟩

theorem subsidy_iff (c : ℝ) : levy C F c < 0 ↔ c < protection C c := by
  rw [levy, min_lt_iff, or_iff_right F.peak_nonneg.not_gt, ceiling, sub_neg]

theorem tax_iff (c : ℝ) : 0 < levy C F c ↔ 0 < F.peak ∧ protection C c < c := by
  rw [levy, lt_min_iff, ceiling, sub_pos]

/-- At a fixed cutoff the best fiscal instrument is the revenue target
clipped by the worker protection requirement. -/
theorem fiscal_best {c t : ℝ} (ht : t ≤ ceiling C c) :
    fiscal F t ≤ fiscal F (levy C F c) := by
  unfold fiscal levy
  apply mul_le_mul_of_nonneg_left _ F.cost_pos.le
  apply sub_le_sub le_rfl
  rcases le_total F.peak (ceiling C c) with h | h
  · rw [min_eq_left h, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [min_eq_right h]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) _

def candidate (c : ℝ) := score C F c (levy C F c)

theorem attainable {c : ℝ} (h : viable C F c) : candidate C F c ∈ outcomes C F := by
  refine Or.inr ⟨_, _, implement C F h, ?_⟩
  rw [payment, sub_add_cancel]
  rfl

/-- Tighten the posted cutoff to the lowest gain actually trading.
The same states participate, including ties, and weakly more revenue
is available. This step does not assume observable worker damage. -/
theorem tighten {d t : ℝ} (h : Allowed C F d t)
    (hne : ∃ i, d + t ≤ C.joint i) :
    ∃ j, viable C F (C.joint j) ∧
      (∀ i, d + t ≤ C.joint i ↔ C.joint j ≤ C.joint i) ∧
      score C F (d + t) t ≤ candidate C F (C.joint j) := by
  let s := Finset.univ.filter fun i ↦ d + t ≤ C.joint i
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj, hm⟩ := s.exists_min_image C.joint
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hl := (Finset.mem_filter.mp hj).2
  have he (k : Ω) : d + t ≤ C.joint k ↔ C.joint j ≤ C.joint k :=
    ⟨fun hk ↦ hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), hl.trans⟩
  have hp := (protection_iff C (C.joint j) d).mpr
    ⟨h.1, fun k hk ↦ h.2.2 k ((he k).mpr hk)⟩
  have ht : t ≤ ceiling C (C.joint j) := by unfold ceiling; linarith
  refine ⟨j, h.2.1.trans ht, he, Finset.sum_le_sum fun k _ ↦ ?_⟩
  by_cases hk : d + t ≤ C.joint k
  · rw [ite_eq_left hk, ite_eq_left ((he k).mp hk)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (fiscal_best C F ht)) (C.nonneg k)
  · rw [ite_eq_right hk, ite_eq_right (mt (he k).mpr hk)]

/-- Finite test for bounding every policy, including outright prohibition. -/
theorem upper_iff (v : ℝ) :
    (∀ y ∈ outcomes C F, y ≤ v) ↔
      0 ≤ v ∧ ∀ i, viable C F (C.joint i) → candidate C F (C.joint i) ≤ v := by
  constructor
  · intro h
    exact ⟨h 0 (Or.inl rfl), fun i hi ↦ h _ (attainable C F hi)⟩
  · rintro ⟨h₀, hm⟩ y (rfl | ⟨d, t, h, rfl⟩)
    · exact h₀
    by_cases hn : ∃ i, d + t ≤ C.joint i
    · obtain ⟨j, hj, _, hl⟩ := tighten C F h hn
      exact hl.trans (hm j hj)
    · have hz : score C F (d + t) t = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact ite_eq_right (fun hi ↦ hn ⟨i, hi⟩)
      exact hz.trans_le h₀

theorem prohibition_iff :
    IsGreatest (outcomes C F) 0 ↔
      ∀ i, viable C F (C.joint i) → candidate C F (C.joint i) ≤ 0 := by
  exact ⟨fun h ↦ ((upper_iff C F 0).mp fun _ hy ↦ h.2 hy).2,
    fun h ↦ ⟨Or.inl rfl, fun _ hy ↦ (upper_iff C F 0).mpr ⟨le_rfl, h⟩ _ hy⟩⟩

/-- Necessary and sufficient test for any proposed posted terms. -/
theorem optimal_iff {d t : ℝ} (h : Allowed C F d t) :
    IsGreatest (outcomes C F) (score C F (d + t) t) ↔
      0 ≤ score C F (d + t) t ∧
      ∀ i, viable C F (C.joint i) → candidate C F (C.joint i) ≤ score C F (d + t) t := by
  exact ⟨fun hh ↦ (upper_iff C F _).mp fun _ hy ↦ hh.2 hy,
    fun hh ↦ ⟨Or.inr ⟨d, t, h, rfl⟩, fun _ hy ↦ (upper_iff C F _).mpr hh _ hy⟩⟩

/-- A maximizing policy exists even for an empty cell. At most one
candidate per state plus prohibition needs to be examined. -/
theorem solve :
    IsGreatest (outcomes C F) 0 ∨
    ∃ i, viable C F (C.joint i) ∧ IsGreatest (outcomes C F) (candidate C F (C.joint i)) := by
  classical
  by_cases h : IsGreatest (outcomes C F) 0
  · exact Or.inl h
  rw [prohibition_iff] at h
  push Not at h
  obtain ⟨i, hi, hp⟩ := h
  let s := Finset.univ.filter fun j ↦ viable C F (C.joint j)
  obtain ⟨j, hj, hm⟩ := s.exists_max_image (fun k ↦ candidate C F (C.joint k))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hu (k : Ω) (hk : viable C F (C.joint k)) :=
    hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hv := (Finset.mem_filter.mp hj).2
  exact Or.inr ⟨j, hv, attainable C F hv, fun _ hy ↦
    (upper_iff C F _).mpr ⟨hp.le.trans (hu i hi), hu⟩ _ hy⟩

/-- Populate a signal cell from state-specific ownership equilibria. -/
def ownership (A D : Ω → Project) (q f m : Ω → ℝ) (hm : ∀ i, 0 ≤ m i) : Cell Ω where
  joint i := benefit (A i) (D i) (q i) (f i) + harm (A i) (D i) (q i)
  damage i := harm (A i) (D i) (q i)
  mass := m
  nonneg := hm

omit [Fintype Ω] in
theorem ownership_allowed (A D : Ω → Project) (q f m : Ω → ℝ) (hm : ∀ i, 0 ≤ m i)
    (d t : ℝ) :
    Allowed (ownership A D q f m hm) F d t ↔ 0 ≤ d ∧ -F.budget ≤ t ∧
      ∀ i, (∃ p, Consent (A i) (D i) (q i) (f i) d t p) → Protect (A i) (D i) (q i) d := by
  simp only [Allowed, ownership, ownership_consent, Protect, harm]
  constructor
  · rintro ⟨hd, ht, h⟩
    refine ⟨hd, ht, fun i hi ↦ ⟨hd, ?_⟩⟩
    linarith [h i hi]
  · rintro ⟨hd, ht, h⟩
    refine ⟨hd, ht, fun i hi ↦ ?_⟩
    linarith [(h i hi).2]

/-- Two equally profitable deals for the firms. Worker loss is zero
with probability 3/4 and 3/2 with probability 1/4. -/
def pooled : Cell Bool where
  joint _ := 1
  damage i := if i then 3/2 else 0
  mass i := if i then 1/4 else 3/4
  nonneg i := by cases i <;> norm_num

theorem pooled_terms :
    protection pooled 1 = 3/2 ∧ levy pooled F 1 = -(1/2) ∧ payment pooled F 1 = 3/2 := by
  have he : protection pooled 1 = 3/2 := by
    apply le_antisymm
    · apply (protection_iff pooled _ _).mpr
      exact ⟨by norm_num, fun i _ ↦ by cases i <;> norm_num [pooled]⟩
    · have hh := ((protection_iff pooled 1 _).mp le_rfl).2 true (by simp [pooled])
      exact hh
  have hl : levy pooled F 1 = -(1/2) := by
    rw [levy, ceiling, he, min_eq_right (by linarith [F.peak_nonneg])]
    norm_num
  exact ⟨he, hl, by rw [payment, hl]; norm_num⟩

theorem pooled_score :
    candidate pooled F 1 = 5/8 - F.cost * (F.peak + 1/4) := by
  rw [candidate, (pooled_terms F).2.1]
  simp only [score, Fintype.sum_bool, pooled, fiscal, le_refl, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Even a deal with positive expected surplus can be optimally blocked.
The fiscal and budget conditions are independent. Equality permits a tie. -/
theorem pooled_ban_iff :
    IsGreatest (outcomes pooled F) 0 ↔
      F.budget < 1/2 ∨ 5/8 ≤ F.cost * (F.peak + 1/4) := by
  have hv : viable pooled F 1 ↔ 1/2 ≤ F.budget := by
    rw [viable, ceiling, (pooled_terms F).1]
    constructor <;> intro h <;> linarith
  rw [prohibition_iff]
  constructor
  · intro h
    rcases lt_or_ge F.budget (1/2) with hB | hB
    · exact Or.inl hB
    have hl : candidate pooled F 1 ≤ 0 := h true (hv.mpr hB)
    rw [pooled_score] at hl
    exact Or.inr (by linarith)
  · intro h i hi
    change candidate pooled F 1 ≤ 0
    rw [pooled_score]
    rcases h with h | h
    · exact (h.not_ge (hv.mp hi)).elim
    · linarith

/-- Perfect inspection reveals which state occurred. Keep the original
masses, so the two optimal values add without renormalizing. -/
def inspected (i : Bool) : Cell Unit where
  joint _ := pooled.joint i
  damage _ := pooled.damage i
  mass _ := pooled.mass i
  nonneg _ := pooled.nonneg i

private theorem inspected_floor (i : Bool) :
    protection (inspected i) 1 = pooled.damage i := by
  apply le_antisymm
  · refine (protection_iff _ _ _).mpr ⟨?_, fun _ _ ↦ le_rfl⟩
    cases i <;> norm_num [pooled]
  · exact ((protection_iff (inspected i) 1 _).mp le_rfl).2 () (by simp [inspected, pooled])

/-- With information the high-displacement deal is blocked at every budget. -/
theorem inspected_ban : IsGreatest (outcomes (inspected true) F) 0 := by
  apply (prohibition_iff _ _).mpr
  intro i _
  have hl : levy (inspected true) F 1 = -(1/2) := by
    rw [levy, ceiling, inspected_floor]
    change min F.peak (1 - 3/2) = -(1/2)
    rw [min_eq_right (by linarith [F.peak_nonneg])]
    norm_num
  change candidate (inspected true) F 1 ≤ 0
  rw [candidate, hl]
  have hf : fiscal F (-(1/2)) ≤ 0 := by
    unfold fiscal
    apply mul_nonpos_of_nonneg_of_nonpos F.cost_pos.le
    linarith [F.peak_nonneg]
  have hs : score (inspected true) F 1 (-(1/2)) = 1/4 * (1 - 3/2 + fiscal F (-(1/2))) := by
    simp [score, inspected, pooled]
  rw [hs]
  linarith

/-- The low-displacement state admits the fiscal peak if it is at most
one. When the pooled deal is blocked this is the full value of inspection. -/
theorem inspected_approve (hp : F.peak ≤ 1) :
    IsGreatest (outcomes (inspected false) F) (3/4 * (1 + F.cost * F.peak ^ 2)) := by
  have he : ceiling (inspected false) 1 = 1 := by
    rw [ceiling, inspected_floor]
    simp [pooled]
  have hv : viable (inspected false) F 1 := by
    unfold viable
    rw [he]
    linarith [F.budget_nonneg]
  have hl : levy (inspected false) F 1 = F.peak := by
    rw [levy, he, min_eq_left hp]
  have hs : candidate (inspected false) F 1 = 3/4 * (1 + F.cost * F.peak ^ 2) := by
    rw [candidate, hl]
    simp [score, inspected, pooled, fiscal]
  refine ⟨hs ▸ attainable (inspected false) F hv, ?_⟩
  have hn : 0 ≤ 3/4 * (1 + F.cost * F.peak ^ 2) := by
    have hc := F.cost_pos
    positivity
  exact fun _ hy ↦ (upper_iff (inspected false) F _).mpr ⟨hn, fun _ _ ↦ hs.le⟩ _ hy

end MathEconLibExamples.SupplierOwnership.SecondBest
