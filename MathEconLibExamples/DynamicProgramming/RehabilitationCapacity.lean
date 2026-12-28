/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reserving rehabilitation places

A place guarantees access on every return for one member of a finite cohort.
The reservation cannot be reassigned. Losses are additive and fixed independently
of other assignments. The signed gain is baseline discounted loss minus treated
discounted loss. Under the renewal timing of MathEconLib issue 1686, each loss is
(H + cost) / (1 - β q), with offense harm H and repeat probability q.

A supporting price separates admitted and excluded gains. We construct nested
optima by admitting a highest positive remaining gain, leaving slots unused
when none remains. The price supporting both capacities is the exact value of
one extra place. Risk ranking alone can miss arbitrarily much surplus.
-/

@[expose] public section

open Finset

namespace MathEconLibExamples.RehabilitationCapacity

variable {ι : Type*} {g : ι → ℝ} {k : ℕ} {S T : Finset ι} {p : ℝ}

/-- A supported assignment can leave capacity unused only at zero price. -/
structure Supports (g : ι → ℝ) (k : ℕ) (S : Finset ι) (p : ℝ) : Prop where
  feasible : S.card ≤ k
  nonneg : 0 ≤ p
  admitted : ∀ i ∈ S, p ≤ g i
  excluded : ∀ i ∉ S, g i ≤ p
  slack : S.card < k → p = 0

/-- Regret of any competing assignment. The three terms charge unused places,
missed surplus and admissions below price. Ties cost nothing. -/
theorem Supports.regret [DecidableEq ι] (h : Supports g k S p) (T : Finset ι) :
    (∑ i ∈ S, g i) - ∑ i ∈ T, g i =
      (k - (T.card : ℝ)) * p + (∑ i ∈ S \ T, (g i - p)) +
        ∑ i ∈ T \ S, (p - g i) := by
  have hc : ((k : ℝ) - S.card) * p = 0 := by
    rcases h.feasible.eq_or_lt with he | hl
    · rw [he, sub_self, zero_mul]
    · rw [h.slack hl, mul_zero]
  have hd := sum_sdiff_sub_sum_sdiff (s₂ := S) (s₁ := T) (f := fun i ↦ g i - p)
  rw [show (∑ i ∈ T \ S, (p - g i)) = -(∑ i ∈ T \ S, (g i - p)) by
    rw [← sum_neg_distrib]; simp only [neg_sub]]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at hd ⊢
  linarith only [hd, hc]

/-- A price bounds the value of any capacity change, in either direction. -/
theorem Supports.bound (h : Supports g k S p) (T : Finset ι) :
    (∑ i ∈ T, g i) - ∑ i ∈ S, g i ≤ ((T.card : ℝ) - k) * p := by
  classical
  have ha : 0 ≤ ∑ i ∈ S \ T, (g i - p) :=
    sum_nonneg fun i hi ↦ sub_nonneg.mpr (h.admitted i (mem_sdiff.mp hi).1)
  have hb : 0 ≤ ∑ i ∈ T \ S, (p - g i) :=
    sum_nonneg fun i hi ↦ sub_nonneg.mpr (h.excluded i (mem_sdiff.mp hi).2)
  linarith only [h.regret T, ha, hb]

/-- Supported assignments maximize total gain under the hard cap. -/
theorem Supports.optimal (h : Supports g k S p) (ht : T.card ≤ k) :
    ∑ i ∈ T, g i ≤ ∑ i ∈ S, g i :=
  sub_nonpos.mp ((h.bound T).trans (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (by exact_mod_cast ht)) h.nonneg))

variable [Finite ι]

/-- A supported assignment extends by one place at a weakly lower price.
The new price supports both assignments and equals their welfare difference. -/
theorem Supports.extend (h : Supports g k S p) :
    ∃ q : ℝ, ∃ T : Finset ι, q ≤ p ∧ S ⊆ T ∧ Supports g k S q ∧
      Supports g (k + 1) T q ∧ (∑ i ∈ T, g i) - ∑ i ∈ S, g i = q := by
  classical
  let := Fintype.ofFinite ι
  by_cases hp : ∃ i ∉ S, 0 < g i
  · obtain ⟨i, hi, hpos⟩ := hp
    obtain ⟨j, hj, hm⟩ := exists_max_image (univ \ S) g ⟨i, by simp [hi]⟩
    have hj' : j ∉ S := (mem_sdiff.mp hj).2
    have hq := hpos.trans_le (hm i (by simp [hi]))
    have hle := h.excluded j hj'
    have hc : S.card = k := h.feasible.eq_or_lt.resolve_right fun hl ↦
      hq.not_ge (hle.trans_eq (h.slack hl))
    have ho : Supports g k S (g j) :=
      ⟨h.feasible, hq.le, fun a ha ↦ hle.trans (h.admitted a ha),
        fun a ha ↦ hm a (by simp [ha]), fun hl ↦ False.elim (hl.ne hc)⟩
    refine ⟨g j, insert j S, hle, subset_insert _ _, ho, ?_, ?_⟩
    · have he : (insert j S).card = k + 1 := by rw [card_insert_of_notMem hj', hc]
      refine ⟨he.le, hq.le, ?_, ?_, fun hl ↦ False.elim (hl.ne he)⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | hs
        · exact le_rfl
        · exact ho.admitted a hs
      · exact fun a ha ↦ ho.excluded a fun hs ↦ ha (mem_insert_of_mem hs)
    · rw [sum_insert hj', add_sub_cancel_right]
  · push Not at hp
    have hz : Supports g k S 0 := ⟨h.feasible, le_rfl,
      fun i hi ↦ h.nonneg.trans (h.admitted i hi), hp, fun _ ↦ rfl⟩
    exact ⟨0, S, h.nonneg, Subset.rfl, hz, ⟨h.feasible.step, le_rfl, hz.admitted, hp,
      fun _ ↦ rfl⟩, sub_self _⟩

/-- Every capacity has a supported optimum, even for an empty cohort. -/
theorem exists_supported (g : ι → ℝ) (k : ℕ) :
    ∃ S : Finset ι, ∃ p : ℝ, Supports g k S p := by
  classical
  let := Fintype.ofFinite ι
  induction k with
  | zero =>
    obtain ⟨p, _, hp⟩ := exists_max_image (insert (0 : ℝ) (univ.image g)) id
      (insert_nonempty _ _)
    exact ⟨∅, p, le_rfl, hp 0 (mem_insert_self ..), by simp,
      fun i _ ↦ hp (g i) (by simp), fun h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    obtain ⟨S, p, hs⟩ := ih
    obtain ⟨q, T, _, _, _, ht, _⟩ := hs.extend
    exact ⟨T, q, ht⟩

/-- Every supported optimum at the next capacity realizes the same marginal
value. It is the least current supporting price, including at zero capacity. -/
theorem Supports.shadow (h : Supports g k S p) {r : ℝ} (ht : Supports g (k + 1) T r) :
    IsLeast {q | Supports g k S q} ((∑ i ∈ T, g i) - ∑ i ∈ S, g i) := by
  obtain ⟨q, U, _, _, hs, hu, he⟩ := h.extend
  have heq := le_antisymm (hu.optimal ht.feasible) (ht.optimal hu.feasible)
  rw [heq, he]
  refine ⟨hs, ?_⟩
  intro b hb
  change Supports g k S b at hb
  have hc : (U.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hu.feasible
  have hm := mul_le_mul_of_nonneg_right hc hb.nonneg
  linarith only [hb.bound U, hm, he]

/-- The marginal value of a second place never exceeds that of the first. -/
theorem Supports.diminishing (h : Supports g k S p) {r t : ℝ} {U : Finset ι}
    (ht : Supports g (k + 1) T r) (hu : Supports g (k + 2) U t) :
    (∑ i ∈ U, g i) - (∑ i ∈ T, g i) ≤ (∑ i ∈ T, g i) - ∑ i ∈ S, g i := by
  obtain ⟨q, V, _, _, hs, hv, he⟩ := h.extend
  have hval := le_antisymm (hv.optimal ht.feasible) (ht.optimal hv.feasible)
  rw [hval, he]
  exact (hv.shadow hu).2 hv

/-- Baseline risk priority compares the selected cases to everyone left out. -/
def RiskRanked (risk : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, risk j ≤ risk i

/-- With discount one half and no intervention costs, the high-risk case moves
from probability one to six sevenths. The other moves from two thirds to zero.
Both gains are positive. At common offense harm four times L, risk priority
loses exactly L relative to the best one-place assignment. -/
theorem risk_regret (L : ℝ) (hL : 0 < L) :
    let risk : Bool → ℝ := fun i ↦ if i then 1 else 2 / 3
    let treated : Bool → ℝ := fun i ↦ if i then 6 / 7 else 0
    let gain := fun i ↦ 4 * L / (1 - 1 / 2 * risk i) - 4 * L / (1 - 1 / 2 * treated i)
    RiskRanked risk {true} ∧ ¬ RiskRanked risk {false} ∧
      (∀ i, 0 < gain i) ∧ Supports gain 1 {false} L ∧
      (∑ i ∈ ({false} : Finset Bool), gain i) - (∑ i ∈ ({true} : Finset Bool), gain i) = L := by
  dsimp only
  refine ⟨?_, ?_, ?_, ⟨le_rfl, hL.le, ?_, ?_, ?_⟩, ?_⟩
  · simp [RiskRanked]
    norm_num
  · simp [RiskRanked]
    norm_num
  · intro i
    cases i <;> norm_num <;> linarith
  · intro i hi
    simp only [mem_singleton] at hi
    subst i
    norm_num
    linarith
  · intro i hi
    cases i <;> norm_num at *
    linarith
  · simp
  · norm_num
    ring

end MathEconLibExamples.RehabilitationCapacity
