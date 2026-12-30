/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.ComparativeStatics.PitCapacity


/-!
# What is another drill campaign worth?

Condition on information already available. A report changes expected recoveries, while
costs, price, excavation capacity and prerequisites stay fixed. The risk-neutral mine can
either commit now or choose a pit after seeing the report. All choices precede extraction.

The gross gain equals the expected regret of committing now. It vanishes exactly when
some pit is optimal for every report of positive weight. Reports need not reveal the
deposit perfectly. Use probabilities summing to one for money units. With unnormalized
weights the fee must be scaled by the same total weight.
-/

@[expose] public section

open MathEconLib.Choice

namespace MathEconLibExamples.ComparativeStatics.OpenPit

variable {B I R : Type*} [Fintype I] [CommRing R] [LinearOrder R]

/-- Expected profit of a report-contingent plan, before the campaign fee. -/
def expected (w : I → R) (v : I → Finset B → R) (plan : I → Finset B) : R :=
  ∑ i, w i * v i (plan i)

/-- Expected loss from committing to one pit instead of following the report. -/
def regret (w : I → R) (v : I → Finset B → R) (plan : I → Finset B) (s : Finset B) : R :=
  ∑ i, w i * (v i (plan i) - v i s)

variable {needs : B → B → Prop} {mass : B → R} {k : R} {w : I → R}
  {v : I → Finset B → R} {plan : I → Finset B} {s : Finset B}

/-- Both the best commitment and an optimal pit for each report exist at nonnegative
capacity, including when the reports are uninformative. -/
theorem drilling_attained [Finite B] (hk : 0 ≤ k) (needs : B → B → Prop) (mass : B → R)
    (w : I → R) (v : I → Finset B → R) :
    ∃ s ∈ best needs mass k (fun a ↦ expected w v (fun _ ↦ a)),
      ∃ plan : I → Finset B, ∀ i, plan i ∈ best needs mass k (v i) := by
  obtain ⟨a, ha⟩ := best_nonempty (needs := needs) (mass := mass)
    (v := fun b ↦ expected w v (fun _ ↦ b)) hk
  have h (i : I) := best_nonempty (needs := needs) (mass := mass) (v := v i) hk
  exact ⟨a, ha, fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩

omit [LinearOrder R] in
/-- The value difference decomposes into report-specific switching gains. -/
theorem gain_eq_regret (w : I → R) (v : I → Finset B → R) (plan : I → Finset B)
    (s : Finset B) :
    expected w v plan - expected w v (fun _ ↦ s) = regret w v plan s := by
  simp only [expected, regret, mul_sub, Finset.sum_sub_distrib]

variable [IsStrictOrderedRing R]

/-- For a feasible commitment, zero expected regret means that same pit is optimal
after every report of positive weight. Ties need no particular selection rule. -/
theorem regret_spec (hw : ∀ i, 0 ≤ w i) (hs : s ∈ capped needs mass k)
    (hp : ∀ i, plan i ∈ best needs mass k (v i)) :
    0 ≤ regret w v plan s ∧
      (regret w v plan s = 0 ↔ ∀ i, 0 < w i → s ∈ best needs mass k (v i)) := by
  have h (i : I) : v i s ≤ v i (plan i) :=
    ((ChoiceFunction.mem_ofValue _).mp (hp i)).2 hs
  have hn (i : I) (_ : i ∈ Finset.univ) := mul_nonneg (hw i) (sub_nonneg.mpr (h i))
  refine ⟨Finset.sum_nonneg hn, (Finset.sum_eq_zero_iff_of_nonneg hn).trans ?_⟩
  constructor
  · intro hz i hi
    have he := sub_eq_zero.mp ((mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left hi.ne')
    exact (ChoiceFunction.mem_ofValue _).mpr ⟨hs, fun a ha ↦
      (((ChoiceFunction.mem_ofValue _).mp (hp i)).2 ha).trans he.le⟩
  · intro hb i _
    rcases (hw i).eq_or_lt with he | hi
    · rw [← he, zero_mul]
    have hu := ((ChoiceFunction.mem_ofValue _).mp (hb i hi)).2
      ((ChoiceFunction.mem_ofValue _).mp (hp i)).1
    rw [le_antisymm hu (h i), sub_self, mul_zero]

/-- Gross value vanishes precisely when the positive-weight reports share an optimizer.
The witness need not equal any selected report-specific optimum. -/
theorem zero_gain_iff (hw : ∀ i, 0 ≤ w i)
    (hs : s ∈ best needs mass k (fun a ↦ expected w v (fun _ ↦ a)))
    (hp : ∀ i, plan i ∈ best needs mass k (v i)) :
    expected w v plan = expected w v (fun _ ↦ s) ↔
      ∃ a ∈ capped needs mass k, ∀ i, 0 < w i → a ∈ best needs mass k (v i) := by
  obtain ⟨ha, hm⟩ := (ChoiceFunction.mem_ofValue _).mp hs
  obtain ⟨hn, hz⟩ := regret_spec hw ha hp
  rw [← sub_eq_zero, gain_eq_regret]
  constructor
  · exact fun h ↦ ⟨s, ha, hz.mp h⟩
  · rintro ⟨a, hf, hb⟩
    have he := (regret_spec hw hf hp).2.mpr hb
    rw [← gain_eq_regret] at he ⊢
    exact le_antisymm (sub_nonpos.mpr ((sub_eq_zero.mp he).le.trans (hm hf)))
      (by rwa [gain_eq_regret])

/-- Choosing an optimal pit separately after each report maximizes expected profit
among all feasible contingent plans. -/
theorem expected_le (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, plan i ∈ best needs mass k (v i))
    {alt : I → Finset B} (ha : ∀ i, alt i ∈ capped needs mass k) :
    expected w v alt ≤ expected w v plan :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (((ChoiceFunction.mem_ofValue _).mp (hp i)).2 (ha i)) (hw i)

/-- Given conditional expected recoveries and optimal choices before and after drilling,
some feasible contingent plan covers the fee exactly when the fee is at most the
probability-weighted gain from switching pits. -/
theorem drilling_fee_iff (output : I → B → R) (cost : B → R) (p fee : R)
    (hw : ∀ i, 0 ≤ w i) :
    let u := fun i a ↦ profit (output i) cost a p
    s ∈ best needs mass k (fun a ↦ expected w u (fun _ ↦ a)) →
    (∀ i, plan i ∈ best needs mass k (u i)) →
    ((∃ alt : I → Finset B, (∀ i, alt i ∈ capped needs mass k) ∧
      ∀ a ∈ capped needs mass k, expected w u (fun _ ↦ a) ≤ expected w u alt - fee) ↔
      fee ≤ regret w u plan s) := by
  intro u hs hp
  obtain ⟨ha, hm⟩ := (ChoiceFunction.mem_ofValue _).mp hs
  rw [← gain_eq_regret, le_sub_comm]
  constructor
  · rintro ⟨alt, hf, h⟩
    exact (h s ha).trans (sub_le_sub (expected_le hw hp hf) le_rfl)
  · intro h
    exact ⟨plan, fun i ↦ ((ChoiceFunction.mem_ofValue _).mp (hp i)).1,
      fun a hf ↦ (hm hf).trans h⟩

end MathEconLibExamples.ComparativeStatics.OpenPit
