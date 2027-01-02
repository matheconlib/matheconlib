/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.ProtectionTiming

/-!
# Buying forecasts before construction

The free alternative is a common second order placed immediately at the
revision date. A report takes time and permits different orders only for
distinguishable revisions. Prices and discount multipliers are held fixed
as delivery time varies. The fee is paid once in present units.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.IndustrialResilience.ProtectionTiming

open Finset

variable {ι Ω R S T : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
  (m : ProtectionTiming ι Ω R) [DecidableEq S] [DecidableEq T]

/-- Orders respond only to observable reports. Delay and construction must
both fit, including when construction takes zero time. -/
def policies (s : Ω → S) (d : ℕ) : Finset (Schedule ι Ω) :=
  m.schedules.filter fun x =>
    (∀ u v, s u = s v → x.2 u = x.2 v) ∧
    ∀ w, ∀ i ∈ x.2 w \ x.1, d + m.duration w i ≤ m.deadline w

theorem policies_nonempty (s : Ω → S) (d : ℕ) : (m.policies s d).Nonempty := by
  obtain ⟨a, ha⟩ :=
    robustPlans_nonempty m.exposed (m.current ∪ univ.biUnion m.forecast) m.essential
  have h := (mem_robustPlans _ _ _ _).mp ha
  have hempty : ∀ i ∈ a \ a, False := fun _ hi =>
    (mem_sdiff.mp hi).2 (mem_sdiff.mp hi).1
  refine ⟨(a, fun _ => a), mem_filter.mpr ⟨(m.mem_schedules _).mpr ⟨?_, ?_⟩,
    fun _ _ _ => rfl, fun _ i hi => (hempty i hi).elim⟩⟩
  · exact (mem_robustPlans _ _ _ _).mpr fun b hb => h b (mem_union_left _ hb)
  · intro w
    refine ⟨Subset.rfl, (mem_robustPlans _ _ _ _).mpr ?_, fun i hi => (hempty i hi).elim⟩
    exact fun b hb => h b (mem_union_right _ (mem_biUnion.mpr ⟨w, mem_univ _, hb⟩))

/-- A finer report arriving no later preserves every available policy. -/
theorem policies_subset {s : Ω → S} {t : Ω → T} {d e : ℕ}
    (href : ∀ u v, t u = t v → s u = s v) (h : e ≤ d) :
    m.policies s d ⊆ m.policies t e := by
  intro x hx
  obtain ⟨ha, hb, hc⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ha, fun u v huv => hb u v (href u v huv),
    fun w i hi => (Nat.add_le_add_right h _).trans (hc w i hi)⟩

variable [AddCommMonoid R] [LinearOrder R] [Mul R] [Nonempty Ω]

/-- Least worst-case present cost before paying the report fee. -/
def reportCost (s : Ω → S) (d : ℕ) : R :=
  (m.policies s d).inf' (m.policies_nonempty s d) fun x => univ.sup' univ_nonempty (m.bill x)

theorem reportCost_le_iff (s : Ω → S) (d : ℕ) (b : R) :
    m.reportCost s d ≤ b ↔ ∃ x ∈ m.policies s d, ∀ w, m.bill x w ≤ b := by
  simp only [reportCost, inf'_le_iff, sup'_le_iff, mem_univ, true_implies]

/-- Full immediate disclosure recovers the unrestricted timing optimum. -/
theorem reportCost_id : m.reportCost id 0 = m.minimum := by
  have h : m.policies id 0 = m.schedules := by
    apply filter_true_of_mem
    intro x hx
    refine ⟨fun _ _ huv => congrArg x.2 huv, ?_⟩
    simpa only [zero_add] using fun w => ((m.mem_schedules _).mp hx).2 w |>.2.2
  unfold reportCost minimum
  congr 1

theorem reportCost_le {s : Ω → S} {t : Ω → T} {d e : ℕ}
    (href : ∀ u v, t u = t v → s u = s v) (h : e ≤ d) :
    m.reportCost t e ≤ m.reportCost s d := by
  obtain ⟨x, hx, hb⟩ := (m.reportCost_le_iff s d _).mp le_rfl
  exact (m.reportCost_le_iff t e _).mpr ⟨x, m.policies_subset href h hx, hb⟩

/-- A report strictly improves on a common order exactly when each common
policy breaches the informed optimum in some revision. -/
theorem strict_gain_iff (s : Ω → S) (d : ℕ) :
    m.reportCost s d < m.reportCost (fun _ => ()) 0 ↔
      ∀ x ∈ m.policies (fun _ => ()) 0, ∃ w, m.reportCost s d < m.bill x w := by
  rw [← not_le, reportCost_le_iff]
  push Not
  rfl

/-- Delivery consumes no value exactly when some immediate optimum has
enough construction slack for the whole delay, including in cheap revisions. -/
theorem no_loss_iff (s : Ω → S) (d : ℕ) :
    m.reportCost s d = m.reportCost s 0 ↔
      ∃ x ∈ m.policies s 0, (∀ w, m.bill x w ≤ m.reportCost s 0) ∧
        ∀ w, ∀ i ∈ x.2 w \ x.1, d + m.duration w i ≤ m.deadline w := by
  have h := m.policies_subset (s := s) (t := s) (fun _ _ he => he) (Nat.zero_le d)
  rw [le_antisymm_iff, and_iff_left (m.reportCost_le (s := s) (t := s)
    (fun _ _ he => he) (Nat.zero_le d)), reportCost_le_iff]
  constructor
  · rintro ⟨x, hx, hb⟩
    exact ⟨x, h hx, hb, (mem_filter.mp hx).2.2⟩
  · rintro ⟨x, hx, hb, hd⟩
    obtain ⟨ha, hs, _⟩ := mem_filter.mp hx
    exact ⟨x, mem_filter.mpr ⟨ha, hs, hd⟩, hb⟩

/-- If any delivery date misses the budget, the affordable dates form a
finite initial segment, possibly empty. The first excluded date is sharp. -/
theorem cutoff (s : Ω → S) (b : R) (h : ∃ d, b < m.reportCost s d) :
    ∃ k, ∀ d, m.reportCost s d ≤ b ↔ d < k := by
  refine ⟨Nat.find h, fun d => ⟨fun hd => ?_, fun hd => le_of_not_gt (Nat.find_min h hd)⟩⟩
  by_contra! hn
  exact (Nat.find_spec h).not_ge ((m.reportCost_le (s := s) (t := s)
    (fun _ _ he => he) hn).trans hd)

/-- A budget works at every delivery date iff one feasible initial investment
alone covers every revision within that budget. -/
theorem all_dates_iff (s : Ω → S) (b : R) :
    (∀ d, m.reportCost s d ≤ b) ↔
      ∃ a, (a, fun _ => a) ∈ m.schedules ∧ (∑ i ∈ a, m.initial i) ≤ b := by
  constructor
  · intro h
    let D := univ.sup m.deadline
    obtain ⟨⟨a, f⟩, hx, hb⟩ := (m.reportCost_le_iff s (D + 1) b).mp (h _)
    obtain ⟨ha, _, ht⟩ := mem_filter.mp hx
    have he : f = fun _ => a := by
      funext w
      apply Subset.antisymm _ (((m.mem_schedules _).mp ha).2 w).1
      intro i hi
      by_contra hn
      have hd : m.deadline w ≤ D := le_sup (f := m.deadline) (mem_univ w)
      exact Nat.not_succ_le_self D ((Nat.le_add_right _ _).trans
        ((ht w i (mem_sdiff.mpr ⟨hi, hn⟩)).trans hd))
    subst f
    obtain ⟨w⟩ := ‹Nonempty Ω›
    exact ⟨a, ha, by simpa [bill] using hb w⟩
  · rintro ⟨a, ha, hb⟩ d
    refine (m.reportCost_le_iff s d _).mpr ⟨(a, fun _ => a),
      mem_filter.mpr ⟨ha, fun _ _ _ => rfl, ?_⟩, fun w => ?_⟩
    · simp
    · simpa [bill] using hb

section
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [Mul G] [AddLeftMono G]
  (p : ProtectionTiming ι Ω G)

/-- Signed break-even fee relative to a free common order at the revision date.
A negative value means even free delivery at this date loses money. -/
def feeLimit (s : Ω → S) (d : ℕ) : G :=
  p.reportCost (fun _ => ()) 0 - p.reportCost s d

/-- The break-even fee is attained by a single implementable policy. -/
theorem fee_le_iff (s : Ω → S) (d : ℕ) (fee : G) :
    fee ≤ p.feeLimit s d ↔ ∃ x ∈ p.policies s d,
      ∀ w, p.bill x w + fee ≤ p.reportCost (fun _ => ()) 0 := by
  rw [feeLimit, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, reportCost_le_iff]
  simp only [le_sub_iff_add_le]

/-- Immediate information cannot hurt since the planner can ignore it. -/
theorem feeLimit_zero_nonneg (s : Ω → S) : 0 ≤ p.feeLimit s 0 :=
  sub_nonneg.mpr (p.reportCost_le (fun _ _ _ => rfl) le_rfl)

/-- Later delivery weakly lowers willingness to pay. -/
theorem feeLimit_antitone (s : Ω → S) : Antitone (p.feeLimit s) := by
  intro d e h
  exact sub_le_sub_left (p.reportCost_le (s := s) (t := s) (fun _ _ he => he) h) _

omit [AddLeftMono G] in
/-- Subtract lost construction opportunities from the immediate value of information. -/
theorem feeLimit_eq (s : Ω → S) (d : ℕ) :
    p.feeLimit s d = p.feeLimit s 0 - (p.reportCost s d - p.reportCost s 0) :=
  (sub_sub_sub_cancel_right _ _ _).symm

end

end MathEconLib.ComparativeStatics.IndustrialResilience.ProtectionTiming
