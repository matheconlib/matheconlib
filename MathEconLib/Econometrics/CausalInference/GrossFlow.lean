/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.CausalInference.Compliance
public import MathEconLib.Probability.FinDist.Coupling

/-!
# Gross and net flows between treatment categories

Let types have a finite law `μ`, and let the instrument change from `z` to `z'`. The probability of
a treatment event shows only a net flow, the inflow minus the outflow. If no type of positive
probability leaves the event, the increase in its probability is the inflow. If none enters it, the
decrease is the outflow. Each statement needs its own direction only, and it applies to any event,
including a threshold of a real-valued dose. The same identity holds with a weight on each type,
such as the effect of a treatment or an indicator of a potential outcome.

Now let `q : T → C` sort treatments into finitely many categories. The probability that a type
switches category is a gross flow, which depends on the joint law of the two potential treatments.
It exceeds the total variation distance between the two category laws by the sum over categories of
the smaller of the inflow and the outflow. The two are therefore equal exactly when no category has
offsetting flows among types of positive probability, which is eventwise monotonicity over the
fibers of `q`. Under that condition, the two category laws determine the inflow and outflow of each
category. They do not determine how much moves between each pair of categories.

The statement about switching needs categories. For a general family of events, overlapping or
repeated events count the same switch several times. With `q : T → C`, a switch leaves exactly one
category and enters exactly one.

## Relation to data

The laws here are those of potential treatments. Suppose that the observed treatment is consistent
with them, so that it equals `D z ω` when the instrument is `z`, and that the instrument is
independent of the type `ω`, as under randomized assignment. Then, for each `z` assigned with
positive probability, the observed share of a treatment event among those with instrument `z` is its
probability under the law of `D z`, and the results below apply to the observed shares. This step is
`PotentialResponse.probEvent_observed_div_eq`. The weights in `NoExit.expect_enter_eq` are arbitrary
functions of the type, and nothing here says when a weighted mean can be recovered from data.

The law `μ` and the response `D` are given throughout. Equality in the bound on switching is a
restriction on them. The joint law in `FinDist.exists_map_fst_map_snd_tv` attains the bound for any
two category laws, but it describes another population with the same shares. It also concerns one
contrast. With three or more instrument values, the category laws can rule out attaining the bound
at every contrast at once.

## Main statements

* `PotentialResponse.NoExit.probEvent_enter_eq` and `PotentialResponse.NoExit.probEvent_exit_eq`:
  The flow into an event that no type leaves, and out of an event that no type enters.
* `PotentialResponse.NoExit.expect_enter_eq`: The total weight of the types that enter an event that
  no type leaves, for any weight on types.
* `PotentialResponse.noExit_iff_probEvent_le`: If an event has a direction, it is the one in which
  the probability of the event rises.
* `PotentialResponse.probEvent_switch_sub_tv`: The gap between the switching probability and the
  total variation distance.
* `PotentialResponse.tv_le_probEvent_switch`: Total variation is a lower bound on the switching
  probability.
* `PotentialResponse.probEvent_switch_eq_tv_iff`: The bound is attained exactly under eventwise
  monotonicity over categories.
* `PotentialResponse.EventwiseMonotone.probEvent_inflow_eq` and
  `PotentialResponse.EventwiseMonotone.probEvent_outflow_eq`: The flows of each category.
* `PotentialResponse.sum_abs_outflow_sub_max`: The total error from reading outflows off the
  category laws, with no restriction on compliance.
* `PotentialResponse.probEvent_observed_div_eq`: Randomized arms with positive probability recover
  the law of each potential treatment.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.CausalInference

namespace PotentialResponse

variable {Z Ω T C : Type*} [Fintype Ω]

/-! ### One event -/

section Event

variable {μ : FinDist Ω} {D : PotentialResponse Z Ω T} {A : Set T} [DecidablePred (· ∈ A)]
  {z z' : Z}

/-- The outflow from an event is zero exactly when no type of positive probability leaves it. -/
theorem probEvent_exit_eq_zero_iff :
    μ.probEvent {ω | D z ω ∈ A ∧ D z' ω ∉ A} = 0 ↔ NoExit D {ω | 0 < μ.pmf ω} A z z' :=
  FinDist.probEvent_diff_eq_zero_iff (e := {ω | D z ω ∈ A}) (e' := {ω | D z' ω ∈ A})

/-- If no type of positive probability leaves an event, its inflow is the increase in its
probability. -/
theorem NoExit.probEvent_enter_eq (h : NoExit D {ω | 0 < μ.pmf ω} A z z') :
    μ.probEvent {ω | D z ω ∉ A ∧ D z' ω ∈ A} =
      μ.probEvent {ω | D z' ω ∈ A} - μ.probEvent {ω | D z ω ∈ A} := by
  have hnet : μ.probEvent {ω | D z ω ∉ A ∧ D z' ω ∈ A} -
      μ.probEvent {ω | D z ω ∈ A ∧ D z' ω ∉ A} =
        μ.probEvent {ω | D z' ω ∈ A} - μ.probEvent {ω | D z ω ∈ A} :=
    FinDist.probEvent_diff_sub_diff μ {ω | D z ω ∈ A} {ω | D z' ω ∈ A}
  rwa [probEvent_exit_eq_zero_iff.2 h, sub_zero] at hnet

/-- If no type of positive probability enters an event, its outflow is the decrease in its
probability. -/
theorem NoExit.probEvent_exit_eq (h : NoExit D {ω | 0 < μ.pmf ω} A z' z) :
    μ.probEvent {ω | D z ω ∈ A ∧ D z' ω ∉ A} =
      μ.probEvent {ω | D z ω ∈ A} - μ.probEvent {ω | D z' ω ∈ A} := by
  rw [← h.probEvent_enter_eq]
  simp only [and_comm]

/-- If no type of positive probability leaves an event, the total weight of the types that enter it
is the increase in the weight on the event, for any weight `g` on types. The weight can be negative,
so the total can fall while the probability of the event rises. With weight one, this is
`NoExit.probEvent_enter_eq`. -/
theorem NoExit.expect_enter_eq (h : NoExit D {ω | 0 < μ.pmf ω} A z z') (g : Ω → ℝ) :
    μ.expect (fun ω ↦ if D z ω ∉ A ∧ D z' ω ∈ A then g ω else 0) =
      μ.expect (fun ω ↦ if D z' ω ∈ A then g ω else 0) -
        μ.expect (fun ω ↦ if D z ω ∈ A then g ω else 0) := by
  have hexit : μ.expect (fun ω ↦ if D z ω ∈ A ∧ D z' ω ∉ A then g ω else 0) = 0 := by
    rw [FinDist.expect_eq_sum_support]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have hno := h ω (Finset.mem_filter.mp hω).2
    rw [ite_eq_right (fun hx ↦ hx.2 (hno hx.1)), smul_zero]
  have net := μ.expect_indicator_diff_sub_diff {ω | D z ω ∈ A} {ω | D z' ω ∈ A} g
  simpa only [Set.mem_ofPred_eq, hexit, sub_zero] using net

/-- If an event has a common direction, its probabilities reveal the direction: no type of positive
probability leaves the event exactly when its probability does not fall. When the probability does
not change, both directions hold, and no type of positive probability crosses.

A net change can hide flows in both directions. In general, reading the direction from the
probabilities therefore requires the common-direction premise. One exception is an event of
probability zero at `z`, which no type of positive probability can leave. -/
theorem noExit_iff_probEvent_le
    (h : NoExit D {ω | 0 < μ.pmf ω} A z z' ∨ NoExit D {ω | 0 < μ.pmf ω} A z' z) :
    NoExit D {ω | 0 < μ.pmf ω} A z z' ↔
      μ.probEvent {ω | D z ω ∈ A} ≤ μ.probEvent {ω | D z' ω ∈ A} := by
  constructor
  · intro h
    have hin := μ.probEvent_nonneg {ω | D z ω ∉ A ∧ D z' ω ∈ A}
    rw [h.probEvent_enter_eq] at hin
    linarith
  · intro hle
    rcases h with h | h
    · exact h
    · have hout := μ.probEvent_nonneg {ω | D z ω ∈ A ∧ D z' ω ∉ A}
      rw [← probEvent_exit_eq_zero_iff]
      rw [h.probEvent_exit_eq] at hout ⊢
      linarith

/-- With a common direction, the inflow to an event is the increase in its probability, or zero if
its probability falls. -/
theorem probEvent_enter_eq_max
    (h : NoExit D {ω | 0 < μ.pmf ω} A z z' ∨ NoExit D {ω | 0 < μ.pmf ω} A z' z) :
    μ.probEvent {ω | D z ω ∉ A ∧ D z' ω ∈ A} =
      max (μ.probEvent {ω | D z' ω ∈ A} - μ.probEvent {ω | D z ω ∈ A}) 0 := by
  have hin := μ.probEvent_nonneg {ω | D z ω ∉ A ∧ D z' ω ∈ A}
  have hout := μ.probEvent_nonneg {ω | D z ω ∈ A ∧ D z' ω ∉ A}
  rcases h with h | h
  · rw [h.probEvent_enter_eq] at hin ⊢
    exact (max_eq_left hin).symm
  · have hzero : μ.probEvent {ω | D z ω ∉ A ∧ D z' ω ∈ A} = 0 := by
      simpa only [and_comm] using probEvent_exit_eq_zero_iff.2 h
    rw [h.probEvent_exit_eq] at hout
    rw [hzero, max_eq_right (by linarith)]

/-- With a common direction, the outflow from an event is the decrease in its probability, or zero
if its probability rises. -/
theorem probEvent_exit_eq_max
    (h : NoExit D {ω | 0 < μ.pmf ω} A z z' ∨ NoExit D {ω | 0 < μ.pmf ω} A z' z) :
    μ.probEvent {ω | D z ω ∈ A ∧ D z' ω ∉ A} =
      max (μ.probEvent {ω | D z ω ∈ A} - μ.probEvent {ω | D z' ω ∈ A}) 0 := by
  rw [← probEvent_enter_eq_max h.symm]
  simp only [and_comm]

end Event

/-! ### Categories -/

section Category

variable [Fintype C] [DecidableEq C]

section

variable (μ : FinDist Ω) (D : PotentialResponse Z Ω T) (q : T → C) (z z' : Z)

/-- The probability of switching category exceeds the total variation distance between the category
laws by the sum, over categories, of the smaller of the inflow and the outflow. -/
theorem probEvent_switch_sub_tv :
    μ.probEvent {ω | q (D z ω) ≠ q (D z' ω)} -
        (μ.map fun ω ↦ q (D z ω)).tv (μ.map fun ω ↦ q (D z' ω)) =
      ∑ c, min (μ.probEvent {ω | q (D z ω) ≠ c ∧ q (D z' ω) = c})
        (μ.probEvent {ω | q (D z ω) = c ∧ q (D z' ω) ≠ c}) :=
  μ.probEvent_ne_sub_tv_map _ _

/-- The probability of switching category is at least the total variation distance between the
category laws, with no restriction on compliance. -/
theorem tv_le_probEvent_switch :
    (μ.map fun ω ↦ q (D z ω)).tv (μ.map fun ω ↦ q (D z' ω)) ≤
      μ.probEvent {ω | q (D z ω) ≠ q (D z' ω)} :=
  μ.tv_map_le_probEvent_ne _ _

/-- **Gross flows equal net flows exactly when no category has offsetting flows.** The probability
of switching category is the total variation distance between the category laws if and only if, for
each category, no type of positive probability leaves it or no type of positive probability enters
it. -/
theorem probEvent_switch_eq_tv_iff :
    μ.probEvent {ω | q (D z ω) ≠ q (D z' ω)} =
        (μ.map fun ω ↦ q (D z ω)).tv (μ.map fun ω ↦ q (D z' ω)) ↔
      ∀ c, NoExit D {ω | 0 < μ.pmf ω} (q ⁻¹' {c}) z z' ∨
        NoExit D {ω | 0 < μ.pmf ω} (q ⁻¹' {c}) z' z :=
  μ.probEvent_ne_eq_tv_map_iff _ _

/-- Suppose each category's outflow is estimated by the fall in its probability, or zero if its
probability rises. The absolute errors sum to the gap between the switching probability and the
total variation distance, with no restriction on compliance. The category laws alone do not
determine this gap, because the switching probability depends on the joint law of the potential
treatments. The total error therefore generally cannot be estimated from the shares. -/
theorem sum_abs_outflow_sub_max :
    ∑ c, |μ.probEvent {ω | q (D z ω) = c ∧ q (D z' ω) ≠ c} -
        max ((μ.map fun ω ↦ q (D z ω)).pmf c - (μ.map fun ω ↦ q (D z' ω)).pmf c) 0| =
      μ.probEvent {ω | q (D z ω) ≠ q (D z' ω)} -
        (μ.map fun ω ↦ q (D z ω)).tv (μ.map fun ω ↦ q (D z' ω)) := by
  rw [probEvent_switch_sub_tv]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := FinDist.probEvent_diff_sub_max_eq_min μ {ω | q (D z ω) = c} {ω | q (D z' ω) = c}
  simp only [Set.mem_ofPred_eq] at h
  rw [FinDist.map_pmf_eq_probEvent, FinDist.map_pmf_eq_probEvent, h, abs_of_nonneg]
  exact le_min (μ.probEvent_nonneg _) (μ.probEvent_nonneg _)

end

variable {μ : FinDist Ω} {D : PotentialResponse Z Ω T} {q : T → C} {z z' : Z} {E : Z → Z → Prop}

/-- Under eventwise monotonicity over categories, the category laws determine the switching
probability at every admissible contrast. -/
theorem EventwiseMonotone.probEvent_switch_eq
    (h : EventwiseMonotone D {ω | 0 < μ.pmf ω} E fun c ↦ q ⁻¹' {c}) (hE : E z z') :
    μ.probEvent {ω | q (D z ω) ≠ q (D z' ω)} =
      (μ.map fun ω ↦ q (D z ω)).tv (μ.map fun ω ↦ q (D z' ω)) :=
  (probEvent_switch_eq_tv_iff μ D q z z').2 (h hE)

/-- Under eventwise monotonicity over categories, the inflow to a category is the increase in its
probability, or zero if its probability falls. -/
theorem EventwiseMonotone.probEvent_inflow_eq
    (h : EventwiseMonotone D {ω | 0 < μ.pmf ω} E fun c ↦ q ⁻¹' {c}) (hE : E z z') (c : C) :
    μ.probEvent {ω | q (D z ω) ≠ c ∧ q (D z' ω) = c} =
      max ((μ.map fun ω ↦ q (D z' ω)).pmf c - (μ.map fun ω ↦ q (D z ω)).pmf c) 0 := by
  simp only [FinDist.map_pmf_eq_probEvent]
  exact probEvent_enter_eq_max (D := fun z ω ↦ q (D z ω)) (A := {c}) (h hE c)

/-- Under eventwise monotonicity over categories, the outflow from a category is the decrease in its
probability, or zero if its probability rises. -/
theorem EventwiseMonotone.probEvent_outflow_eq
    (h : EventwiseMonotone D {ω | 0 < μ.pmf ω} E fun c ↦ q ⁻¹' {c}) (hE : E z z') (c : C) :
    μ.probEvent {ω | q (D z ω) = c ∧ q (D z' ω) ≠ c} =
      max ((μ.map fun ω ↦ q (D z ω)).pmf c - (μ.map fun ω ↦ q (D z' ω)).pmf c) 0 := by
  simp only [FinDist.map_pmf_eq_probEvent]
  exact probEvent_exit_eq_max (D := fun z ω ↦ q (D z ω)) (A := {c}) (h hE c)

end Category

/-! ### Observed treatments -/

section Observed

variable [Fintype Z] [DecidableEq Z]

/-- **Randomized arms recover the laws of potential treatments.** Suppose that the instrument, with
law `π`, is independent of the type, with law `μ`, and that the observed treatment `t` agrees with
the potential treatment at the assigned instrument value. If `z` is assigned with positive
probability, the observed share of the event `A` given `z` is the probability of `A` under the
potential treatment `D z`. -/
theorem probEvent_observed_div_eq {μ : FinDist Ω} {π : FinDist Z} {P : FinDist (Z × Ω)}
    {D : PotentialResponse Z Ω T} {t : Z × Ω → T} {z : Z}
    (hindep : ∀ z ω, P.pmf (z, ω) = π.pmf z * μ.pmf ω)
    (hcons : ∀ x, 0 < P.pmf x → t x = D x.1 x.2) (hz : 0 < π.pmf z)
    (A : Set T) [DecidablePred (· ∈ A)] :
    P.probEvent {x | x.1 = z ∧ t x ∈ A} / P.probEvent {x | x.1 = z} =
      μ.probEvent {ω | D z ω ∈ A} := by
  have hden : P.probEvent {x | x.1 = z} = π.pmf z := by
    simp only [FinDist.probEvent_eq_sum_ite, Set.mem_ofPred_eq, ← FinDist.pmf_eq_coe,
      Fintype.sum_prod_type_right, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hindep,
      ← Finset.mul_sum, μ.sum_one, mul_one]
  have hnum : P.probEvent {x | x.1 = z ∧ t x ∈ A} = π.pmf z * μ.probEvent {ω | D z ω ∈ A} := by
    simp only [FinDist.probEvent_eq_sum_ite, Set.mem_ofPred_eq, ← FinDist.pmf_eq_coe,
      Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.sum_eq_single z (fun z' _ h ↦ ite_eq_right fun h' ↦ h h'.1) (by simp)]
    rw [mul_ite, mul_zero, ← hindep]
    rcases (P.nonneg (z, ω)).eq_or_lt with h | h
    · simp only [← h, ite_self]
    · simp only [hcons _ h, true_and]
  rw [hnum, hden, mul_div_cancel_left₀ _ hz.ne']

end Observed

end PotentialResponse

end MathEconLib.CausalInference
