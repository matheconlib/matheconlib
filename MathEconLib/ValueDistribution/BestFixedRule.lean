/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.ValueDistribution.SingleParameter

/-!
# A best common rule for finitely many single-parameter rounds

A fixed rule observes the value, not the round. With a common prior the round sum
can be taken inside the integral. A finite menu then admits a measurable choice
of a best action. The comparison needs optimality only on the support interval;
ties, atoms, and zero-frequency rounds are allowed.

For frequencies the weights are nonnegative and sum to one. The proofs also work
for arbitrary real coefficients: only the already weighted sums are compared.
This optimizes the comparator, not the difference from the played strategies.
-/

open MeasureTheory Set

namespace MathEconLib.ValueDistribution

variable {A R : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype R] {D : ValueDistribution} {l u : ℝ}

private theorem integrable_fixedUtility (hd : D.IsSupportedOnInterval l u)
    (P : SingleParameterProblem A) {s : ℝ → A} (hs : Measurable s) :
    Integrable (P.withStrategy s).U (D : Measure ℝ) := by
  obtain ⟨C, hC⟩ := (finite_range fun i ↦
    max |l| |u| * |P.allocation i| + |P.payment i|).bddAbove
  have ha := (measurable_of_finite P.allocation).comp hs
  have hb := (measurable_of_finite P.payment).comp hs
  apply (integrable_const C).mono' ((measurable_id.mul ha).sub hb).aestronglyMeasurable
  filter_upwards [hd] with v hv
  change ‖v * P.allocation (s v) - P.payment (s v)‖ ≤ C
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans (le_trans ?_ (hC (mem_range_self (s v))))
  rw [abs_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (abs_le_max_abs_abs hv.1 hv.2) (abs_nonneg _)) _

-- Keep the incumbent in a tie. Each insertion uses just one measurable test.
omit [Finite A] [MeasurableSingletonClass A] in
private theorem measurable_winner [Nonempty A] (score : ℝ → A → ℝ)
    (hm : ∀ s : ℝ → A, Measurable s → Measurable fun v ↦ score v (s v))
    (menu : Finset A) :
    ∃ s : ℝ → A, Measurable s ∧ ∀ v, ∀ i ∈ menu, score v i ≤ score v (s v) := by
  classical
  induction menu using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary A, measurable_const, by simp⟩
  | @insert i menu _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    refine ⟨fun v ↦ if score v (s v) < score v i then i else s v,
      Measurable.ite (measurableSet_lt (hm s hs) (hm (fun _ ↦ i) measurable_const))
        measurable_const hs, ?_⟩
    intro v j hj
    dsimp only
    rcases Finset.mem_insert.mp hj with rfl | hj
    · split
      · exact le_rfl
      · exact le_of_not_gt ‹_›
    · split
      · exact (h v j hj).trans (le_of_lt ‹_›)
      · exact h v j hj

/-- A measurable common rule maximizing weighted payoff on the support interval
attains the greatest weighted expected utility among measurable common rules. -/
public theorem isGreatest_weightedUtility_of_pointwise (hd : D.IsSupportedOnInterval l u)
    (P : R → SingleParameterProblem A) (w : R → ℝ) {s : ℝ → A} (hs : Measurable s)
    (h : ∀ v ∈ Icc l u, ∀ i, ∑ r, w r * (P r).payoff v i ≤
      ∑ r, w r * (P r).payoff v (s v)) :
    IsGreatest ((fun t ↦ ∑ r, w r * ∫ v, ((P r).withStrategy t).U v ∂(D : Measure ℝ)) ''
        {t | Measurable t})
      (∑ r, w r * ∫ v, ((P r).withStrategy s).U v ∂(D : Measure ℝ)) := by
  refine ⟨⟨s, hs, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have hi {a : ℝ → A} (ha : Measurable a) (r : R) (_ : r ∈ Finset.univ) :
      Integrable (fun v ↦ w r * ((P r).withStrategy a).U v) (D : Measure ℝ) :=
    (integrable_fixedUtility hd (P r) ha).const_mul _
  have le := integral_mono_ae (integrable_finsetSum _ (hi ht))
    (integrable_finsetSum _ (hi hs)) (hd.mono fun v hv ↦ h v hv (t v))
  rw [integral_finsetSum _ (hi ht), integral_finsetSum _ (hi hs)] at le
  simpa only [integral_const_mul] using le

/-- On a finite nonempty bid menu there is a single measurable rule that is
pointwise optimal at every value and attains the best weighted expected utility. -/
public theorem exists_measurable_isGreatest_weightedUtility [Nonempty A]
    (hd : D.IsSupportedOnInterval l u) (P : R → SingleParameterProblem A) (w : R → ℝ) :
    ∃ s : ℝ → A, Measurable s ∧
      (∀ v i, ∑ r, w r * (P r).payoff v i ≤ ∑ r, w r * (P r).payoff v (s v)) ∧
      IsGreatest ((fun t ↦ ∑ r, w r * ∫ v, ((P r).withStrategy t).U v ∂(D : Measure ℝ)) ''
          {t | Measurable t})
        (∑ r, w r * ∫ v, ((P r).withStrategy s).U v ∂(D : Measure ℝ)) := by
  let score := fun v i ↦ ∑ r, w r * (P r).payoff v i
  have hm (s : ℝ → A) (hs : Measurable s) : Measurable fun v ↦ score v (s v) := by
    refine Finset.measurable_sum _ fun r _ ↦ ?_
    exact measurable_const.mul ((measurable_id.mul
      ((measurable_of_finite (P r).allocation).comp hs)).sub
        ((measurable_of_finite (P r).payment).comp hs))
  let := Fintype.ofFinite A
  obtain ⟨s, hs, h⟩ := measurable_winner score hm Finset.univ
  exact ⟨s, hs, fun v i ↦ h v i (Finset.mem_univ _),
    isGreatest_weightedUtility_of_pointwise hd P w hs fun v _ i ↦ h v i (Finset.mem_univ _)⟩

end MathEconLib.ValueDistribution
