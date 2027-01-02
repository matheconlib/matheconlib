/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.FirmCapacity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Effective load carrying capability under an expected unserved energy criterion

Net load d precedes the existing firm fleet K. The new portfolio delivers g in each
scenario, for example wind plus solar plus storage discharge minus charging. A storage
schedule is supplied externally. Its physical feasibility is a separate obligation.

Credit is the largest constant load addition that leaves expected unserved energy
no higher than baseline. It can be negative for a harmful schedule. With zero
baseline shortfall it includes any existing headroom. At least one hour must have
positive weight, since otherwise every load addition passes the test.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FirmCapacity

variable {ι : Type*} [Fintype ι] {w d g : ι → ℝ} {K c : ℝ}

omit [Fintype ι] in
private theorem shift_required (w d : ι → ℝ) (b k : ℝ) (s : Finset ι)
    (hp : 0 < ∑ i ∈ s, w i) :
    required w (fun i ↦ d i - k) b s = required w d b s - k := by
  unfold required
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [div_sub' hp.ne']
  congr 1
  abel

/-- Unlike purchases, residual firm capacity can be negative after a load increase.
Only groups with positive weight impose a constraint on this signed quantity. -/
theorem unserved_le_iff_required (hw : ∀ i, 0 ≤ w i) {b : ℝ} (hb : 0 ≤ b) (k : ℝ) :
    unserved w d k ≤ b ↔ ∀ s : Finset ι, 0 < ∑ i ∈ s, w i → required w d b s ≤ k := by
  have he : unserved w d k = unserved w (fun i ↦ d i - k) 0 := by simp [unserved]
  rw [he]
  constructor
  · intro h s hp
    have hl := required_le hw le_rfl h s
    rw [shift_required w d b k s hp] at hl
    exact sub_nonpos.mp hl
  · intro h
    apply unserved_le_of_tail hw hb
    generalize Finset.univ.filter (fun i ↦ 0 < d i - k) = s
    rcases (Finset.sum_nonneg (s := s) fun i _ ↦ hw i).eq_or_lt with hz | hp
    · simp [required, ← hz]
    rw [shift_required w d b k s hp]
    exact sub_nonpos.mpr (h s hp)

/-- Exact boundary for a flat load increase at the baseline reliability level. -/
def IsELCC (w d g : ι → ℝ) (K c : ℝ) : Prop :=
  ∀ x : ℝ, unserved w (fun i ↦ d i - g i) (K - x) ≤ unserved w d K ↔ x ≤ c

/-- One positive-weight group attains the tightest bound on additional load. -/
theorem exists_elcc (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i) (d g : ι → ℝ) (K : ℝ) :
    ∃ s : Finset ι, 0 < ∑ i ∈ s, w i ∧
      IsELCC w d g K (K - required w (fun i ↦ d i - g i) (unserved w d K) s) := by
  classical
  have hb : 0 ≤ unserved w d K :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (le_max_right _ _)
  let S := Finset.univ.powerset.filter fun s : Finset ι ↦ 0 < ∑ i ∈ s, w i
  have mem (s : Finset ι) : s ∈ S ↔ 0 < ∑ i ∈ s, w i := by simp [S]
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image S
    (required w (fun i ↦ d i - g i) (unserved w d K)) ⟨_, (mem _).mpr hp⟩
  refine ⟨s, (mem s).mp hs, fun x ↦ ?_⟩
  rw [unserved_le_iff_required hw hb, le_sub_comm]
  exact ⟨fun h ↦ h s ((mem s).mp hs), fun h t ht ↦ (hm t ((mem t).mpr ht)).trans h⟩

/-- Additional demand and retirements draw on the same credit, MW for MW. -/
theorem IsELCC.joint_iff (hc : IsELCC w d g K c) (x r : ℝ) :
    unserved w (fun i ↦ d i + x - g i) (K - r) ≤ unserved w d K ↔ x + r ≤ c := by
  rw [← hc (x + r)]
  have he (i : ι) : d i + x - g i - (K - r) = d i - g i - (K - (x + r)) := by abel
  simp only [unserved, he]

/-- For nonnegative credit the maximum physical retirement is the smaller of credit
and installed capacity. A negative credit rules out even zero retirement. -/
theorem IsELCC.retire_iff (hc : IsELCC w d g K c) (r : ℝ) :
    r ∈ Set.Icc 0 K ∧ unserved w (fun i ↦ d i - g i) (K - r) ≤ unserved w d K ↔
      r ∈ Set.Icc 0 (min K c) := by
  rw [hc r, Set.mem_Icc, Set.mem_Icc, le_min_iff, and_assoc]

/-- A portfolio that never draws power has nonnegative credit. -/
theorem IsELCC.nonneg (hc : IsELCC w d g K c) (hw : ∀ i, 0 ≤ w i)
    (hg : ∀ i, 0 ≤ g i) : 0 ≤ c := by
  apply (hc 0).mp
  rw [sub_zero]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (max_le_max (by linarith only [hg i]) le_rfl) (hw i)

/-- At a nonnegative avoided cost per firm MW, an investment can pay for itself
from feasible retirements exactly up to the value of the largest retirement. -/
theorem IsELCC.pays_iff (hc : IsELCC w d g K c) (hK : 0 ≤ K) (hcredit : 0 ≤ c)
    {price : ℝ} (hp : 0 ≤ price) (cost : ℝ) :
    (∃ r ∈ Set.Icc 0 K, unserved w (fun i ↦ d i - g i) (K - r) ≤ unserved w d K ∧
      cost ≤ price * r) ↔ cost ≤ price * min K c := by
  constructor
  · rintro ⟨r, hr, he, hm⟩
    exact hm.trans (mul_le_mul_of_nonneg_left ((hc.retire_iff r).mp ⟨hr, he⟩).2 hp)
  · intro hm
    obtain ⟨hr, he⟩ := (hc.retire_iff (min K c)).mpr ⟨le_min hK hcredit, le_rfl⟩
    exact ⟨_, hr, he, hm⟩

/-- With loads 10 and 2 and a 7 MW fleet, peak delivery a sets the credit
provided the second hour remains covered. This includes equal-energy profiles
(4, 0) and (0, 4), and a storage shift (2, -2) with zero net energy. -/
example (a b : ℝ) (h : a ≤ 5 + b) :
    IsELCC (fun _ ↦ 1) (fun i : Bool ↦ if i then 10 else 2)
      (fun i ↦ if i then a else b) 7 a := by
  intro x
  simp only [unserved, show (Finset.univ : Finset Bool) = {true, false} by decide,
    Finset.sum_insert (by decide : true ∉ ({false} : Finset Bool)), Finset.sum_singleton,
    ite_true, Bool.false_eq_true, ite_false, one_mul]
  norm_num
  constructor
  · intro hx
    linarith [le_max_left (10 - a - (7 - x)) (0 : ℝ),
      le_max_right (2 - b - (7 - x)) (0 : ℝ)]
  · intro hx
    rw [max_eq_right (show 2 - b - (7 - x) ≤ 0 by linarith), add_zero]
    exact max_le (by linarith) (by norm_num)

end MathEconLibExamples.FirmCapacity
