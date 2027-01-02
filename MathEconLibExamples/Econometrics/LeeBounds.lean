/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.Identification
public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.TrimmingInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds on a treatment effect when treatment changes who is observed

Wages are recorded only for people who work, and a training program may change who works. Even in
an experiment, the workers in the two arms are then different groups, and the difference in their
mean wages is not an effect on anyone. The same problem arises when treatment changes who answers a
survey, stays in school, or survives.

Suppose that treatment makes nobody drop out of the record. Everyone recorded in the control arm
would also have been recorded with treatment. In the treated arm, this group is mixed with people
who are recorded only because of treatment. The data reveal how large the group is but not which
treated outcomes belong to it. Its mean treated outcome is therefore lowest when it has the lowest
recorded outcomes and highest when it has the highest. These two trimmed means bound the average
effect on the group, and every value between the bounds is attained by a population that fits both
arms.

The data are the laws of the recorded outcome, or of its absence, in the two arms. Random assignment
enters through the assumption that both arms draw from one law of types. The result concerns
population laws with finitely many outcomes, not estimation. An outcome with positive probability
may be split at the cutoff.

## References

David S. Lee (2009), [Training, Wages, and Sample Selection: Estimating Sharp Bounds on Treatment
Effects](https://doi.org/10.1111/j.1467-937X.2009.00536.x). The bounds there are for a continuous
outcome.

Joel L. Horowitz and Charles F. Manski (1995), [Identification and Robustness with Contaminated and
Corrupted Data](https://econometricsociety.org/publications/econometrica/1995/03/01/identification-and-robustness-contaminated-and-corrupted-data), which Lee cites for the trimming argument.
-/

@[expose] public section

open MathEconLib.Identification MathEconLib.Probability

namespace MathEconLib.Examples.Econometrics.LeeBounds

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The recorded outcomes. The value `none` means that no outcome is recorded. -/
def recorded : Set (Option Y) := {y | y.isSome}

instance : DecidablePred (· ∈ (recorded : Set (Option Y))) :=
  fun y ↦ inferInstanceAs (Decidable (y.isSome = true))

/-- The law of the outcome or its absence in the control arm and in the treated arm. Both arms draw
from one law of types, as random assignment implies. -/
noncomputable def arms (P : FinDist (Option Y × Option Y)) :
    FinDist (Option Y) × FinDist (Option Y) :=
  (P.map Prod.fst, P.map Prod.snd)

/-- Nobody recorded without treatment is unrecorded with treatment. -/
def MonotoneSelection (P : FinDist (Option Y × Option Y)) : Prop :=
  ∀ x : Y, P (some x, none) = 0

/-- The share of the population that is recorded in both arms. -/
noncomputable def alwaysShare (P : FinDist (Option Y × Option Y)) : ℝ :=
  P.expect fun t ↦ if t.1.isSome ∧ t.2.isSome then 1 else 0

/-- The payoff of a recorded outcome, and zero otherwise. The theorems never use the zero. -/
def payoff (f : Y → ℝ) (y : Option Y) : ℝ := y.elim 0 f

/-- The average effect among those recorded in both arms. It is undefined when their share is
zero. -/
noncomputable def alwaysEffect (f : Y → ℝ) (P : FinDist (Option Y × Option Y)) : ℝ :=
  (P.expect fun t ↦ if t.1.isSome ∧ t.2.isSome then payoff f t.2 - payoff f t.1 else 0) /
    alwaysShare P

omit [DecidableEq Y] in
private theorem probEvent_recorded (q : FinDist (Option Y)) :
    q.probEvent recorded = ∑ y : Y, q (some y) := by
  rw [FinDist.probEvent_eq_sum_ite, Fintype.sum_option]
  simp [recorded]

omit [DecidableEq Y] in
private theorem none_add (q : FinDist (Option Y)) :
    q none + ∑ y : Y, q (some y) = 1 := by
  have h := q.sum_one
  rwa [Fintype.sum_option] at h

private theorem fst_apply (P : FinDist (Option Y × Option Y)) (x : Option Y) :
    (arms P).1 x = P (x, none) + ∑ y : Y, P (x, some y) := by
  rw [arms, FinDist.map_apply, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single x (by intro b _ h; simp [h]) (by simp), Fintype.sum_option]
  simp

private theorem snd_apply (P : FinDist (Option Y × Option Y)) (y : Option Y) :
    (arms P).2 y = P (none, y) + ∑ x : Y, P (some x, y) := by
  rw [arms, FinDist.map_apply, Finset.sum_filter, Fintype.sum_prod_type_right,
    Finset.sum_eq_single y (by intro b _ h; simp [h]) (by simp), Fintype.sum_option]
  simp

omit [DecidableEq Y] in
private theorem alwaysShare_eq (P : FinDist (Option Y × Option Y)) :
    alwaysShare P = ∑ x : Y, ∑ y : Y, P (some x, some y) := by
  simp [alwaysShare, FinDist.expect_eq_sum, Fintype.sum_prod_type, Fintype.sum_option]

private theorem share_of_monotone {P : FinDist (Option Y × Option Y)} (hP : MonotoneSelection P) :
    alwaysShare P = (arms P).1.probEvent recorded := by
  rw [alwaysShare_eq, probEvent_recorded]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [fst_apply, hP, zero_add]

/-- Under monotone selection, treatment does not lower the share recorded. This is the only
restriction that the assumption puts on the data. -/
theorem probEvent_recorded_le {P : FinDist (Option Y × Option Y)} (hP : MonotoneSelection P) :
    (arms P).1.probEvent recorded ≤ (arms P).2.probEvent recorded := by
  rw [← share_of_monotone hP, alwaysShare_eq, probEvent_recorded, Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [snd_apply]
  exact le_add_of_nonneg_left (P.nonneg _)

omit [DecidableEq Y] in
private theorem cond_some (q : FinDist (Option Y)) (h : 0 < q.probEvent recorded) (y : Y) :
    (q.conditionalOn recorded h) (some y) = q (some y) / q.probEvent recorded := by
  rw [FinDist.conditionalOn_apply, FinDist.condProb_eq_of_pos _ _ (by simp [recorded]) h]

omit [DecidableEq Y] in
private theorem cond_none (q : FinDist (Option Y)) (h : 0 < q.probEvent recorded) :
    (q.conditionalOn recorded h) none = 0 := by
  rw [FinDist.conditionalOn_apply, FinDist.condProb_eq_zero_of_notMem _ _ (by simp [recorded])]

/-- **Lee bounds.** Suppose that treatment makes nobody drop out of the record. Trim the recorded
treated outcomes to the fraction `s₀ / s₁` that would have been recorded anyway, from the bottom or
from the top. The effects on this group that are compatible with the two arms are exactly the
numbers between the two trimmed means, less the recorded control mean. -/
theorem identifiedSet_alwaysEffect (f : Y → ℝ) (p : FinDist (Option Y) × FinDist (Option Y))
    (h0 : 0 < p.1.probEvent recorded)
    (h01 : p.1.probEvent recorded ≤ p.2.probEvent recorded) :
    let r := p.1.probEvent recorded / p.2.probEvent recorded
    let μ₀ := p.1.conditionalOn recorded h0
    let μ₁ := p.2.conditionalOn recorded (h0.trans_le h01)
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect f) p =
      Set.Icc (μ₁.bottomMass (payoff f) r / r - μ₀.expect (payoff f))
        ((μ₁.expect (payoff f) - μ₁.bottomMass (payoff f) (1 - r)) / r -
          μ₀.expect (payoff f)) := by
  intro r μ₀ μ₁
  have h1 := h0.trans_le h01
  have hr : 0 < r := div_pos h0 h1
  have hr1 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.le, (div_le_one h1).2 h01⟩
  have hrs : p.2.probEvent recorded * r = p.1.probEvent recorded := mul_div_cancel₀ _ h1.ne'
  have hμ₀ : μ₀.expect (payoff f) = (∑ x : Y, p.1 (some x) * f x) / p.1.probEvent recorded := by
    rw [FinDist.expect_eq_sum, Fintype.sum_option, Finset.sum_div]
    simp [μ₀, payoff, cond_some, div_mul_eq_mul_div]
  -- The effect depends on the law only through the treated outcomes kept in the group.
  have key (P) (hP : MonotoneSelection P) (hp : arms P = p) (w : Option Y → ℝ) (hw : w none = 0)
      (hPw : ∀ y, ∑ x : Y, P (some x, some y) = p.2.probEvent recorded * w (some y)) :
      alwaysEffect f P = (∑ y, w y * payoff f y) / r - μ₀.expect (payoff f) := by
    have hrow (x : Y) : ∑ y : Y, P (some x, some y) = p.1 (some x) := by
      rw [← hp, fst_apply, hP, zero_add]
    have hnum : (P.expect fun t ↦
        if t.1.isSome ∧ t.2.isSome then payoff f t.2 - payoff f t.1 else 0) =
        p.2.probEvent recorded * (∑ y, w y * payoff f y) - ∑ x : Y, p.1 (some x) * f x := by
      simp only [FinDist.expect_eq_sum, Fintype.sum_prod_type, Fintype.sum_option, payoff,
        FinDist.pmf_eq_coe, smul_eq_mul]
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_and, and_false,
        and_self, ite_false, ite_true, mul_zero, Finset.sum_const_zero, zero_add,
        Option.elim_some, hw, zero_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, hPw, mul_assoc]
      · exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, hrow]
    rw [alwaysEffect, hnum, share_of_monotone hP, hp, hμ₀, sub_div]
    congr 1
    rw [← hrs, mul_div_mul_left _ _ h1.ne']
  have himg := μ₁.image_partialWeights (payoff f) hr1
  ext t
  rw [mem_identifiedSet]
  trans t + μ₀.expect (payoff f) ∈ (· / r) '' ((fun w ↦ ∑ y, w y * payoff f y) ''
    μ₁.partialWeights r)
  · constructor
    · rintro ⟨P, ⟨hP, -⟩, hp, rfl⟩
      let w : Option Y → ℝ := fun y ↦
        if y.isSome then (∑ x : Y, P (some x, y)) / p.2.probEvent recorded else 0
      refine ⟨_, ⟨w, ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
      · rintro (_ | y)
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun x _ ↦ P.nonneg _) h1.le
      · rintro (_ | y)
        · exact μ₁.nonneg none
        · change (∑ x : Y, P (some x, some y)) / _ ≤ μ₁ (some y)
          rw [cond_some, ← hp, snd_apply]
          exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (P.nonneg _))
            (FinDist.probEvent_nonneg _ _)
      · rw [Fintype.sum_option]
        simp only [w, Option.isSome_none, Option.isSome_some, ite_true, Bool.false_eq_true,
          ite_false, zero_add]
        rw [← Finset.sum_div, Finset.sum_comm, ← alwaysShare_eq, share_of_monotone hP, hp]
      · rw [key P hP hp w rfl fun y ↦ (mul_div_cancel₀ _ h1.ne').symm]
        ring
    · rintro ⟨_, ⟨w, ⟨hw0, hwd, hws⟩, rfl⟩, ht⟩
      have hwn : w none = 0 := le_antisymm ((hwd none).trans_eq (cond_none _ h1)) (hw0 none)
      have hws' : ∑ y : Y, w (some y) = r := by rw [← hws, Fintype.sum_option, hwn, zero_add]
      have hwd' (y : Y) : p.2.probEvent recorded * w (some y) ≤ p.2 (some y) := by
        have h := hwd (some y)
        rw [FinDist.pmf_eq_coe, cond_some, le_div_iff₀ h1] at h
        linarith
      let mass : Option Y × Option Y → ℝ
        | (some x, some y) => p.1 (some x) * (w (some y) / r)
        | (some _, none) => 0
        | (none, some y) => p.2 (some y) - p.2.probEvent recorded * w (some y)
        | (none, none) => p.2 none
      have hrow (x : Y) : ∑ y : Y, mass (some x, some y) = p.1 (some x) := by
        simp only [mass]
        rw [← Finset.mul_sum, ← Finset.sum_div, hws', div_self hr.ne', mul_one]
      have hcol (y : Y) :
          ∑ x : Y, mass (some x, some y) = p.2.probEvent recorded * w (some y) := by
        simp only [mass]
        rw [← Finset.sum_mul, ← probEvent_recorded, ← hrs]
        field_simp
      have hnone : p.2 none + ∑ y : Y, mass (none, some y) = p.1 none := by
        simp only [mass]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hws', hrs, probEvent_recorded]
        linarith [none_add p.1, none_add p.2]
      let P : FinDist (Option Y × Option Y) := ⟨mass, by
        rintro ⟨_ | x, _ | y⟩
        · exact p.2.nonneg none
        · exact sub_nonneg.2 (hwd' y)
        · exact le_rfl
        · exact mul_nonneg (p.1.nonneg _) (div_nonneg (hw0 _) hr.le), by
        rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option]
        simp only [Fintype.sum_option (f := fun y ↦ mass (some _, y)), hrow]
        change p.2 none + _ + ∑ x : Y, (0 + p.1 (some x)) = 1
        rw [hnone]
        simpa using none_add p.1⟩
      have hP : MonotoneSelection P := fun _ ↦ rfl
      have hp : arms P = p := by
        refine Prod.ext (FinDist.ext _ _ ?_) (FinDist.ext _ _ ?_)
        · rintro (_ | x)
          · exact (fst_apply P none).trans hnone
          · exact (fst_apply P (some x)).trans ((zero_add _).trans (hrow x))
        · rintro (_ | y)
          · refine (snd_apply P none).trans ?_
            change p.2 none + ∑ _x : Y, (0 : ℝ) = p.2 none
            simp
          · refine (snd_apply P (some y)).trans ?_
            change p.2 (some y) - _ + ∑ x : Y, mass (some x, some y) = p.2 (some y)
            rw [hcol, sub_add_cancel]
      refine ⟨P, ⟨hP, by rwa [share_of_monotone hP, hp]⟩, hp, ?_⟩
      rw [key P hP hp w hwn hcol]
      exact sub_eq_of_eq_add ht
  · rw [himg]
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hl, hu⟩, hx⟩
      rw [← sub_eq_iff_eq_add] at hx
      rw [← hx]
      exact ⟨sub_le_sub_right (div_le_div_of_nonneg_right hl hr.le) _,
        sub_le_sub_right (div_le_div_of_nonneg_right hu hr.le) _⟩
    · rintro ⟨hl, hu⟩
      exact ⟨(t + μ₀.expect (payoff f)) * r,
        ⟨(div_le_iff₀ hr).1 (sub_le_iff_le_add.1 hl), (le_div_iff₀ hr).1 (le_sub_iff_add_le.1 hu)⟩,
        mul_div_cancel_right₀ _ hr.ne'⟩

/-- If the two arms record equal shares, nobody is recorded only because of treatment, and the
difference in recorded means is the effect. -/
theorem identifiedSet_alwaysEffect_of_eq (f : Y → ℝ)
    (p : FinDist (Option Y) × FinDist (Option Y)) (h0 : 0 < p.1.probEvent recorded)
    (h : p.1.probEvent recorded = p.2.probEvent recorded) :
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect f) p =
      {(p.2.conditionalOn recorded (h ▸ h0)).expect (payoff f) -
        (p.1.conditionalOn recorded h0).expect (payoff f)} := by
  have hr : p.1.probEvent recorded / p.2.probEvent recorded = 1 := by rw [← h, div_self h0.ne']
  have H := identifiedSet_alwaysEffect f p h0 h.le
  simp only [hr, sub_self, FinDist.bottomMass_one, FinDist.bottomMass_zero, sub_zero, div_one,
    Set.Icc_self] at H
  exact H

/-- If nobody is recorded without treatment, the group is empty and has no effect to report. -/
theorem identifiedSet_eq_empty_of_eq_zero (f : Y → ℝ)
    (p : FinDist (Option Y) × FinDist (Option Y)) (h : p.1.probEvent recorded = 0) :
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect f) p = ∅ := by
  rw [identifiedSet_eq_empty_iff]
  rintro ⟨P, ⟨hP, hs⟩, rfl⟩
  exact hs.ne' ((share_of_monotone hP).trans h)

/-- If treatment lowers the share recorded, no law with monotone selection fits the data. -/
theorem identifiedSet_eq_empty_of_lt (f : Y → ℝ) (p : FinDist (Option Y) × FinDist (Option Y))
    (h : p.2.probEvent recorded < p.1.probEvent recorded) :
    identifiedSet {P | MonotoneSelection P ∧ 0 < alwaysShare P} arms (alwaysEffect f) p = ∅ := by
  rw [identifiedSet_eq_empty_iff]
  rintro ⟨P, ⟨hP, -⟩, rfl⟩
  exact absurd (probEvent_recorded_le hP) (not_le.2 h)

end MathEconLib.Examples.Econometrics.LeeBounds
