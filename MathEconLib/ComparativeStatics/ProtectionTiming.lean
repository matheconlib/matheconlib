/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.StrategicProtection
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Timing industrial protection

Install an initial shield before current shocks. Once a forecast is observed,
new projects may start. They must finish by the deadline for that forecast.
Each final shield must cover all shocks in the forecast. Projects can proceed
in parallel. Only the second purchase is discounted.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience

open Finset

/-- Two investment dates. Time available for construction starts at the revision.
The discount multiplier converts a future quote to today's units. -/
structure ProtectionTiming (ι Ω R : Type*) where
  /-- Firms disabled by the loss of the given set of suppliers. -/
  exposed : Finset ι → Finset ι
  /-- Shocks the initial shield must withstand. -/
  current : Finset (Finset ι)
  /-- Firms required to survive in both stages. -/
  essential : Finset ι
  /-- Possible shocks after each forecast revision. -/
  forecast : Ω → Finset (Finset ι)
  /-- Construction time for a firm ordered at the revision. -/
  duration : Ω → ι → ℕ
  /-- Time available from each revision until its shock. -/
  deadline : Ω → ℕ
  /-- Price of installing each protection before the first stage. -/
  initial : ι → R
  /-- Price quoted for each firm after each revision. -/
  quote : Ω → ι → R
  /-- Present-value multiplier applied to the revised quote. -/
  discount : Ω → R

namespace ProtectionTiming

section
variable {ι Ω R : Type*} [DecidableEq ι] [Fintype Ω] (m : ProtectionTiming ι Ω R)

/-- The set of forecast families, ignoring duplicate labels. -/
def revisions : Finset (Finset (Finset ι)) := univ.image m.forecast

/-- A nonempty revision index gives a nonempty forecast menu. -/
theorem revisions_nonempty [Nonempty Ω] : m.revisions.Nonempty := univ_nonempty.image _

end

variable {ι Ω R : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
  (m : ProtectionTiming ι Ω R)

/-- A common initial shield and a final shield for each revision. -/
abbrev Schedule (ι Ω : Type*) := Finset ι × (Ω → Finset ι)

/-- All feasible schedules. A project finishing exactly at the deadline qualifies. -/
def schedules : Finset (Schedule ι Ω) :=
  univ.filter fun x => x.1 ∈ robustPlans m.exposed m.current m.essential ∧
    ∀ w, x.1 ⊆ x.2 w ∧ x.2 w ∈ robustPlans m.exposed (m.forecast w) m.essential ∧
      ∀ i ∈ x.2 w \ x.1, m.duration w i ≤ m.deadline w

theorem mem_schedules (x : Schedule ι Ω) :
    x ∈ m.schedules ↔ x.1 ∈ robustPlans m.exposed m.current m.essential ∧
      ∀ w, x.1 ⊆ x.2 w ∧ x.2 w ∈ robustPlans m.exposed (m.forecast w) m.essential ∧
        ∀ i ∈ x.2 w \ x.1, m.duration w i ≤ m.deadline w := by
  simp only [schedules, mem_filter, mem_univ, true_and]

/-- Installing a joint shield immediately always works. -/
theorem schedules_nonempty : m.schedules.Nonempty := by
  obtain ⟨s, hs⟩ :=
    robustPlans_nonempty m.exposed (m.current ∪ univ.biUnion m.forecast) m.essential
  have h := (mem_robustPlans _ _ _ _).mp hs
  refine ⟨(s, fun _ => s), (m.mem_schedules _).mpr ⟨?_, ?_⟩⟩
  · exact (mem_robustPlans _ _ _ _).mpr fun a ha => h a (mem_union_left _ ha)
  · intro w
    refine ⟨Subset.rfl, (mem_robustPlans _ _ _ _).mpr ?_, ?_⟩
    · exact fun a ha => h a (mem_union_right _ (mem_biUnion.mpr ⟨w, mem_univ _, ha⟩))
    · intro i hi
      exact False.elim ((mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1)

variable [AddCommMonoid R] [LinearOrder R] [Mul R] [Nonempty Ω]

/-- Present expenditure in one revision. Only new protections are purchased later. -/
def bill (x : Schedule ι Ω) (w : Ω) : R :=
  (∑ i ∈ x.1, m.initial i) + ∑ i ∈ x.2 w \ x.1, m.discount w * m.quote w i

/-- Least worst-case present expenditure. -/
def minimum : R :=
  m.schedules.inf' m.schedules_nonempty fun x => univ.sup' univ_nonempty (m.bill x)

/-- Return all optimal policies, including indifferent timing decisions. -/
def best : Finset (Schedule ι Ω) :=
  m.schedules.filter fun x => univ.sup' univ_nonempty (m.bill x) = m.minimum

theorem best_nonempty : m.best.Nonempty := by
  obtain ⟨x, hx, he⟩ := exists_mem_eq_inf' m.schedules_nonempty
    (fun y => univ.sup' univ_nonempty (m.bill y))
  exact ⟨x, mem_filter.mpr ⟨hx, he.symm⟩⟩

/-- A budget suffices exactly when a single schedule respects it in every revision. -/
theorem minimum_le_iff (b : R) :
    m.minimum ≤ b ↔ ∃ x ∈ m.schedules, ∀ w, m.bill x w ≤ b := by
  simp only [minimum, inf'_le_iff, sup'_le_iff, mem_univ, true_implies]

/-- A feasible schedule is optimal iff each rival has a revision at least as
expensive as the candidate's largest bill. -/
theorem mem_best_iff (x : Schedule ι Ω) :
    x ∈ m.best ↔ x ∈ m.schedules ∧ ∀ y ∈ m.schedules,
      ∃ w, ∀ v, m.bill x v ≤ m.bill y w := by
  rw [best, mem_filter]
  refine and_congr_right fun hx => ?_
  have h : m.minimum ≤ univ.sup' univ_nonempty (m.bill x) := inf'_le _ hx
  rw [le_antisymm_iff, and_iff_left h, minimum, le_inf'_iff]
  simp only [le_sup'_iff, sup'_le_iff, mem_univ, true_and, true_implies]

/-- Every optimal plan must install a firm now exactly when postponing it
forces some revision above the optimal budget for every feasible schedule. -/
theorem required_now_iff (i : ι) :
    (∀ x ∈ m.best, i ∈ x.1) ↔
      ∀ x ∈ m.schedules, i ∉ x.1 → ∃ w, m.minimum < m.bill x w := by
  constructor
  · intro h x hx hi
    by_contra! hb
    have he : univ.sup' univ_nonempty (m.bill x) = m.minimum :=
      le_antisymm (sup'_le _ _ fun w _ => hb w) (inf'_le _ hx)
    exact hi (h x (mem_filter.mpr ⟨hx, he⟩))
  · intro h x hx
    obtain ⟨hs, he⟩ := mem_filter.mp hx
    by_contra hi
    obtain ⟨w, hw⟩ := h x hs hi
    exact (not_lt_of_ge ((le_sup' (m.bill x) (mem_univ w)).trans_eq he)) hw

variable [AddLeftMono R]

/-- Deferring a block preserves optimality if today's smaller shield remains safe,
every deferred project can finish in time, and its discounted price never rises. -/
theorem defer_block {s t : Finset ι} {f : Ω → Finset ι}
    (ht : (t, f) ∈ m.best) (hst : s ⊆ t)
    (hs : s ∈ robustPlans m.exposed m.current m.essential)
    (hfit : ∀ w, ∀ i ∈ t \ s, m.duration w i ≤ m.deadline w)
    (hprice : ∀ w, ∀ i ∈ t \ s, m.discount w * m.quote w i ≤ m.initial i) :
    (s, f) ∈ m.best := by
  obtain ⟨hfeas, hwin⟩ := (m.mem_best_iff _).mp ht
  have h := ((m.mem_schedules _).mp hfeas).2
  refine (m.mem_best_iff _).mpr ⟨(m.mem_schedules _).mpr ⟨hs, ?_⟩, ?_⟩
  · intro w
    refine ⟨hst.trans (h w).1, (h w).2.1, ?_⟩
    intro i hi
    obtain ⟨hif, his⟩ := mem_sdiff.mp hi
    by_cases hit : i ∈ t
    · exact hfit w i (mem_sdiff.mpr ⟨hit, his⟩)
    · exact (h w).2.2 i (mem_sdiff.mpr ⟨hif, hit⟩)
  · intro y hy
    obtain ⟨w, hw⟩ := hwin y hy
    refine ⟨w, fun v => le_trans ?_ (hw v)⟩
    have htf : t ⊆ f v := (h v).1
    have hd : Disjoint (f v \ t) (t \ s) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    simp only [bill]
    rw [← sdiff_union_sdiff_cancel htf hst, sum_union hd,
      ← sum_sdiff (f := m.initial) hst]
    rw [add_comm (∑ i ∈ f v \ t, m.discount v * m.quote v i), ← add_assoc,
      add_comm (∑ i ∈ t \ s, m.initial i)]
    exact add_le_add_left (add_le_add_right (sum_le_sum (hprice v)) _) _

/-- When every project fits and discounted future prices equal today's prices,
the two-date optimum recovers the strategic protection model exactly. -/
theorem minimum_eq_strategicCost (hm : Monotone m.exposed)
    (hfit : ∀ w i, m.duration w i ≤ m.deadline w)
    (he : ∀ w i, m.discount w * m.quote w i = m.initial i) :
    m.minimum = strategicCost m.exposed m.current m.essential m.initial m.revisions_nonempty := by
  have hbill (x : Schedule ι Ω) (w : Ω) (hs : x.1 ⊆ x.2 w) :
      m.bill x w = ∑ i ∈ x.2 w, m.initial i := by
    simp only [bill, he]
    rw [add_comm, sum_sdiff hs]
  apply le_antisymm
  · apply (m.minimum_le_iff _).mpr
    obtain ⟨s, hs, h⟩ := (strategicCost_le_iff m.exposed m.current m.essential m.initial
      m.revisions_nonempty hm _).mp le_rfl
    have hall (w : Ω) := h (m.forecast w) (mem_image_of_mem _ (mem_univ w))
    choose f hf using hall
    refine ⟨(s, f), (m.mem_schedules _).mpr
      ⟨hs, fun w => ⟨(hf w).1, (hf w).2.1, fun i _ => hfit w i⟩⟩, ?_⟩
    exact fun w => (hbill (s, f) w (hf w).1).trans_le (hf w).2.2
  · apply (strategicCost_le_iff m.exposed m.current m.essential m.initial
      m.revisions_nonempty hm _).mpr
    obtain ⟨x, hx, hb⟩ := (m.minimum_le_iff _).mp le_rfl
    obtain ⟨hs, hf⟩ := (m.mem_schedules _).mp hx
    refine ⟨x.1, hs, ?_⟩
    intro g hg
    obtain ⟨w, _, rfl⟩ := mem_image.mp hg
    exact ⟨x.2 w, (hf w).1, (hf w).2.1, (hbill x w (hf w).1).symm.trans_le (hb w)⟩

/-- Schedules committing to firm i before the forecast. -/
def start (i : ι) := m.schedules.filter fun x => i ∈ x.1

/-- Schedules retaining the option to protect firm i later or leave it unprotected. -/
def wait (i : ι) := m.schedules.filter fun x => i ∉ x.1

/-- All spending except the initial payment for i. Later purchases stay in the bill. -/
def otherBill (i : ι) (x : Schedule ι Ω) (w : Ω) : R :=
  (∑ j ∈ x.1.erase i, m.initial j) +
    ∑ j ∈ x.2 w \ x.1, m.discount w * m.quote w j

/-- Least worst expenditure on the rest of a schedule that starts i now. -/
def startBase (i : ι) (ha : (m.start i).Nonempty) : R :=
  (m.start i).inf' ha fun x => univ.sup' univ_nonempty (m.otherBill i x)

/-- Optimized bill conditional on leaving i out initially. -/
def waitCost (i : ι) (hb : (m.wait i).Nonempty) : R :=
  (m.wait i).inf' hb fun x => univ.sup' univ_nonempty (m.bill x)

private theorem start_bill (i : ι) {x : Schedule ι Ω} (hx : x ∈ m.start i) :
    univ.sup' univ_nonempty (m.bill x) =
      m.initial i + univ.sup' univ_nonempty (m.otherBill i x) := by
  have he (w : Ω) : m.bill x w = m.initial i + m.otherBill i x w := by
    rw [bill, otherBill, ← add_assoc, add_sum_erase _ _ (mem_filter.mp hx).2]
  apply le_antisymm
  · apply sup'_le
    intro w hw
    rw [he]
    exact add_le_add_right (le_sup' (m.otherBill i x) hw) _
  · obtain ⟨w, hw, h⟩ := exists_mem_eq_sup' univ_nonempty (m.otherBill i x)
    rw [h, ← he]
    exact le_sup' (m.bill x) hw

/-- Exact break-even price. If both choices are feasible, some optimum starts i
now iff its price plus the optimized remaining expenditure fits the best waiting
budget. Neither side's residual optimization uses the initial quote for i. -/
theorem start_optimal_iff (i : ι) (ha : (m.start i).Nonempty) (hb : (m.wait i).Nonempty) :
    (∃ x ∈ m.best, i ∈ x.1) ↔ m.initial i + m.startBase i ha ≤ m.waitCost i hb := by
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨hs, he⟩ := mem_filter.mp hx
    have h : x ∈ m.start i := mem_filter.mpr ⟨hs, hi⟩
    refine (add_le_add_right (inf'_le (fun y => univ.sup' univ_nonempty
      (m.otherBill i y)) h) _).trans ?_
    rw [← m.start_bill i h, he]
    exact le_inf' hb _ fun y hy => inf'_le _ (mem_filter.mp hy).1
  · intro h
    obtain ⟨x, hx, he⟩ := exists_mem_eq_inf' ha fun y => univ.sup' univ_nonempty
      (m.otherBill i y)
    have hs : x ∈ m.schedules := (mem_filter.mp hx).1
    refine ⟨x, mem_filter.mpr ⟨hs, le_antisymm ?_ (inf'_le _ hs)⟩, (mem_filter.mp hx).2⟩
    rw [m.start_bill i hx, ← he]
    apply le_inf'
    intro y hy
    by_cases hi : i ∈ y.1
    · have h' : y ∈ m.start i := mem_filter.mpr ⟨hy, hi⟩
      rw [m.start_bill i h']
      exact add_le_add_right (inf'_le _ h') _
    · have h' : y ∈ m.wait i := mem_filter.mpr ⟨hy, hi⟩
      exact h.trans (inf'_le _ h')

/-- The reverse weak inequality permits waiting. Equality therefore admits both
timings, even when the remaining investments differ. -/
theorem wait_optimal_iff (i : ι) (ha : (m.start i).Nonempty) (hb : (m.wait i).Nonempty) :
    (∃ x ∈ m.best, i ∉ x.1) ↔ m.waitCost i hb ≤ m.initial i + m.startBase i ha := by
  obtain ⟨y, hy, hbase⟩ := exists_mem_eq_inf' ha fun z =>
    univ.sup' univ_nonempty (m.otherBill i z)
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨hs, he⟩ := mem_filter.mp hx
    have h : x ∈ m.wait i := mem_filter.mpr ⟨hs, hi⟩
    rw [startBase, hbase, ← m.start_bill i hy]
    exact (inf'_le (fun z => univ.sup' univ_nonempty (m.bill z)) h).trans
      (he.trans_le (inf'_le _ (mem_filter.mp hy).1))
  · intro h
    obtain ⟨x, hx, he⟩ := exists_mem_eq_inf' hb fun z => univ.sup' univ_nonempty (m.bill z)
    have hs : x ∈ m.schedules := (mem_filter.mp hx).1
    refine ⟨x, mem_filter.mpr ⟨hs, le_antisymm ?_ (inf'_le _ hs)⟩, (mem_filter.mp hx).2⟩
    rw [← he]
    apply le_inf'
    intro z hz
    by_cases hi : i ∈ z.1
    · have h' : z ∈ m.start i := mem_filter.mpr ⟨hz, hi⟩
      rw [m.start_bill i h']
      exact h.trans (add_le_add_right (inf'_le _ h') _)
    · exact inf'_le _ (show z ∈ m.wait i from mem_filter.mpr ⟨hz, hi⟩)

end ProtectionTiming
end MathEconLib.ComparativeStatics.IndustrialResilience
