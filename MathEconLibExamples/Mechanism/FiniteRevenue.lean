/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Quasilinear.FiniteRevenueMechanism
public import MathEconLib.Mechanism.Quasilinear.FiniteRevenueScalar

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked finite revenue certificates

One buyer has equally likely noncollinear values `(1,1)`, `(3,1)`, `(1,3)`. Feasible pure outcomes
are exit, the first item, or the second item: at most one item is delivered. A supplied flow sends
`1/3` from each high type to the low type and one from low to exit.

The price-one fair lottery and price-two favored-item menu has revenue `5/3` and binds every
positively weighted constraint. Its low lottery is not a virtual maximizer. The same flow bounds
all IC/participating menus by two; low exiting and high types paying three attains that bound.
These optimality claims use the stated at-most-one-item feasibility, not unrestricted bundles.

A separate scalar control retains a zero-mass middle report with nonzero virtual contribution.
It also compares binding payments with a lower-payment implementability witness: the latter
requires the IC slack terms. Tests consume these developments instead of copying them.
-/

@[expose] public section

open scoped BigOperators
open MathEconLib.Probability MathEconLib.Mechanism
open MathEconLib.GameTheory
open MathEconLib.Mechanism.Quasilinear.FiniteRevenue

namespace MathEconLib.Examples.Mechanism.FiniteRevenue

abbrev TypeIndex := Fin 3
abbrev Outcome := Fin 3

/-- Rows are low, high-first, high-second; columns are exit, first item, second item. -/
def value : TypeIndex → Outcome → ℝ := ![![0, 1, 1], ![0, 3, 1], ![0, 1, 3]]

/-- Feasible pure outcomes deliver no item or exactly one of the two items. -/
def quantity : Outcome → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

theorem pure_supply (o : Outcome) :
    (∀ g, 0 ≤ quantity o g) ∧ quantity o 0 + quantity o 1 ≤ 1 := by
  fin_cases o <;> constructor <;>
    first | (intro g; fin_cases g <;> norm_num [quantity]) | norm_num [quantity]

theorem value_eq_type_pairing (t : TypeIndex) (o : Outcome) :
    value t o = value t 1 * quantity o 0 + value t 2 * quantity o 1 := by
  fin_cases t <;> fin_cases o <;> norm_num [value, quantity]

noncomputable def typeLaw : FinDist TypeIndex := FinDist.uniform

noncomputable def flow (t s : TypeIndex) : ℝ := if t ≠ 0 ∧ s = 0 then 1 / 3 else 0

def exitFlow (t : TypeIndex) : ℝ := if t = 0 then 1 else 0

theorem value_exit (t : TypeIndex) : value t 0 = 0 := by
  fin_cases t <;> norm_num [value]

/-- The actual two coordinates are not on a scalar affine line. -/
theorem noncollinear :
    (value 1 1 - value 0 1) * (value 2 2 - value 0 2) -
      (value 1 2 - value 0 2) * (value 2 1 - value 0 1) = 4 := by
  norm_num [value]

theorem suppliedFlow : IsRevenueFlow typeLaw flow exitFlow where
  nonneg t s := by fin_cases t <;> fin_cases s <;> norm_num [flow]
  exit_nonneg t := by fin_cases t <;> norm_num [exitFlow]
  balance t := by
    fin_cases t <;> norm_num [flow, exitFlow, typeLaw, FinDist.uniform_pmf, Fin.sum_univ_three]

/-- All probability mass is on the two feasible items, never on an infeasible bundle. -/
noncomputable def lotteryAllocation : TypeIndex → FinDist Outcome :=
  ![FinDist.mixture ⟨1 / 2, by norm_num⟩ (FinDist.pure 1) (FinDist.pure 2),
    FinDist.pure 1, FinDist.pure 2]

def lotteryPayment : TypeIndex → ℝ := ![1, 2, 2]

noncomputable def attainingAllocation : TypeIndex → FinDist Outcome :=
  ![FinDist.pure 0, FinDist.pure 1, FinDist.pure 2]

def attainingPayment : TypeIndex → ℝ := ![0, 3, 3]

theorem lottery_ic (t s : TypeIndex) :
    0 ≤ icSlack value lotteryAllocation lotteryPayment t s := by
  fin_cases t <;> fin_cases s <;>
    norm_num [icSlack, truthfulUtility, value, lotteryAllocation, lotteryPayment,
      FinDist.expect_mixture, FinDist.expect_pure]

theorem lottery_ir (t : TypeIndex) :
    0 ≤ truthfulUtility value lotteryAllocation lotteryPayment t := by
  fin_cases t <;>
    norm_num [truthfulUtility, value, lotteryAllocation, lotteryPayment,
      FinDist.expect_mixture, FinDist.expect_pure]

theorem lottery_binding :
    (∀ t s, 0 < flow t s → icSlack value lotteryAllocation lotteryPayment t s = 0) ∧
      ∀ t, 0 < exitFlow t → truthfulUtility value lotteryAllocation lotteryPayment t = 0 :=
  ⟨fun t s ↦ by
    fin_cases t <;> fin_cases s <;>
      norm_num [flow, icSlack, truthfulUtility, value, lotteryAllocation, lotteryPayment,
        FinDist.expect_mixture, FinDist.expect_pure],
    fun t ↦ by
      fin_cases t <;>
        norm_num [exitFlow, truthfulUtility, value, lotteryAllocation, lotteryPayment,
          FinDist.expect_mixture, FinDist.expect_pure]⟩

theorem virtual_values (t : TypeIndex) (o : Outcome) :
    weightedVirtualValue typeLaw flow value t o =
      (![![0, -1 / 3, -1 / 3], ![0, 1, 1 / 3], ![0, 1 / 3, 1]] : TypeIndex → Outcome → ℝ) t o := by
  fin_cases t <;> fin_cases o <;>
    norm_num [weightedVirtualValue, flow, value, typeLaw, FinDist.uniform_pmf, Fin.sum_univ_three]

theorem lottery_virtualSurplus :
    weightedVirtualSurplus typeLaw flow value lotteryAllocation = 5 / 3 := by
  norm_num [weightedVirtualSurplus, lotteryAllocation, FinDist.expect_mixture,
    FinDist.expect_pure, virtual_values, Fin.sum_univ_three]

/-- Apply the named slack/binding theorem, rather than merely compute the payment sum. -/
theorem lottery_revenue : typeLaw.expect lotteryPayment = 5 / 3 :=
  calc
    typeLaw.expect lotteryPayment = weightedVirtualSurplus typeLaw flow value lotteryAllocation :=
      (revenue_eq_weightedVirtualSurplus_iff_binding typeLaw flow exitFlow suppliedFlow
        value lotteryAllocation lotteryPayment lottery_ic lottery_ir).mpr lottery_binding
    _ = 5 / 3 := lottery_virtualSurplus

def bound : TypeIndex → ℝ := ![0, 1, 1]

theorem virtual_bound (t : TypeIndex) (o : Outcome) :
    weightedVirtualValue typeLaw flow value t o ≤ bound t := by
  fin_cases t <;> fin_cases o <;> norm_num [virtual_values, bound]

theorem virtual_at_selected (t : TypeIndex) :
    weightedVirtualValue typeLaw flow value t t = bound t := by
  fin_cases t <;> norm_num [virtual_values, bound]

theorem virtualMax_values (t : TypeIndex) : virtualMax typeLaw flow value t = bound t :=
  le_antisymm (Finset.sup'_le _ _ (fun o _ ↦ virtual_bound t o))
    ((virtual_at_selected t).symm.le.trans (le_virtualMax typeLaw flow value t t))

/-- Binding weighted constraints alone do not make the low lottery a virtual maximizer. -/
theorem lottery_not_virtualMax :
    (lotteryAllocation 0).expect (weightedVirtualValue typeLaw flow value 0) <
      virtualMax typeLaw flow value 0 := by
  norm_num [lotteryAllocation, FinDist.expect_mixture, FinDist.expect_pure,
    virtual_values, virtualMax_values, bound]

theorem attaining_ic (t s : TypeIndex) :
    0 ≤ icSlack value attainingAllocation attainingPayment t s := by
  fin_cases t <;> fin_cases s <;>
    norm_num [icSlack, truthfulUtility, value, attainingAllocation, attainingPayment,
      FinDist.expect_pure]

theorem attaining_ir (t : TypeIndex) :
    0 ≤ truthfulUtility value attainingAllocation attainingPayment t := by
  fin_cases t <;>
    norm_num [truthfulUtility, value, attainingAllocation, attainingPayment, FinDist.expect_pure]

theorem attaining_binding :
    (∀ t s, 0 < flow t s → icSlack value attainingAllocation attainingPayment t s = 0) ∧
      ∀ t, 0 < exitFlow t → truthfulUtility value attainingAllocation attainingPayment t = 0 :=
  ⟨fun t s ↦ by
    fin_cases t <;> fin_cases s <;>
      norm_num [flow, icSlack, truthfulUtility, value, attainingAllocation, attainingPayment,
        FinDist.expect_pure],
    fun t ↦ by
      fin_cases t <;>
        norm_num [exitFlow, truthfulUtility, value, attainingAllocation, attainingPayment,
          FinDist.expect_pure]⟩

theorem attaining_support : ∀ t o, 0 < (attainingAllocation t).pmf o →
    weightedVirtualValue typeLaw flow value t o = virtualMax typeLaw flow value t := by
  intro t o
  fin_cases t <;> fin_cases o <;>
    norm_num [attainingAllocation, FinDist.pure_pmf, virtual_values, virtualMax_values, bound]

/-- The supplied flow also certifies a feasible menu attaining its universal upper bound. -/
theorem attaining_revenue : typeLaw.expect attainingPayment = 2 :=
  calc
    typeLaw.expect attainingPayment = ∑ t, virtualMax typeLaw flow value t :=
      (revenue_eq_sum_virtualMax_iff typeLaw flow exitFlow suppliedFlow value
        attainingAllocation attainingPayment attaining_ic attaining_ir).mpr
          ⟨attaining_binding, attaining_support⟩
    _ = 2 := by norm_num [virtualMax_values, bound, Fin.sum_univ_three]

theorem revenue_le_two (allocation : TypeIndex → FinDist Outcome) (payment : TypeIndex → ℝ)
    (hIC : ∀ t s, 0 ≤ icSlack value allocation payment t s)
    (hIR : ∀ t, 0 ≤ truthfulUtility value allocation payment t) : typeLaw.expect payment ≤ 2 :=
  calc
    typeLaw.expect payment ≤ ∑ t, virtualMax typeLaw flow value t :=
      revenue_le_sum_virtualMax typeLaw flow exitFlow suppliedFlow value allocation payment hIC hIR
    _ = 2 := by norm_num [virtualMax_values, bound, Fin.sum_univ_three]

/-- In the low report, the allocation is genuinely randomized between the two feasible items. -/
theorem low_lottery_masses :
    (lotteryAllocation 0).pmf 0 = 0 ∧
      (lotteryAllocation 0).pmf 1 = 1 / 2 ∧ (lotteryAllocation 0).pmf 2 = 1 / 2 := by
  norm_num only [lotteryAllocation, Matrix.cons_val_zero, FinDist.mixture_pmf, FinDist.pure_pmf]
  norm_num

theorem lottery_mean_quantity (t : TypeIndex) (g : Fin 2) :
    (lotteryAllocation t).expect (fun o ↦ quantity o g) =
      (![![1 / 2, 1 / 2], ![1, 0], ![0, 1]] : TypeIndex → Fin 2 → ℝ) t g := by
  fin_cases t <;> fin_cases g <;>
    norm_num [lotteryAllocation, quantity, FinDist.expect_mixture, FinDist.expect_pure]

/-- The same supplied utility compares complete consequences at the fixed true profile. -/
def comparison (i : Unit) (θ : Unit → TypeIndex)
    (c d : FinDist Outcome × (Unit → ℝ)) : Prop :=
  (oneBuyerEnvironment value).consequenceUtility i θ c ≤
    (oneBuyerEnvironment value).consequenceUtility i θ d

/-- Apply the existing incentive API, including the actual always-available exit report. -/
theorem lottery_isDSICWith :
    (oneBuyerMechanism (0 : Outcome) lotteryAllocation lotteryPayment).IsDSICWith
      comparison (fun _ ↦ some) :=
  (isDSICWith_iff_nonneg_slacks (0 : Outcome) value value_exit
    lotteryAllocation lotteryPayment).mpr ⟨lottery_ic, lottery_ir⟩

theorem attaining_isDSICWith :
    (oneBuyerMechanism (0 : Outcome) attainingAllocation attainingPayment).IsDSICWith
      comparison (fun _ ↦ some) :=
  (isDSICWith_iff_nonneg_slacks (0 : Outcome) value value_exit
    attainingAllocation attainingPayment).mpr ⟨attaining_ic, attaining_ir⟩

/-- Exercise the existing representation bridge on the checked lottery mechanism. -/
theorem lottery_isDominant : ∀ (θ : Unit → TypeIndex) (i : Unit),
    StrategicGame.Strategy.IsDominant
      (i := i)
      (G := (oneBuyerMechanism (0 : Outcome) lotteryAllocation lotteryPayment).toStrategicGame
        (oneBuyerEnvironment value).consequenceUtility θ) (some (θ i)) :=
  (Mechanism.isDSICWith_iff_isDominant_of_representation _ comparison
    (oneBuyerEnvironment value).consequenceUtility (fun _ _ _ _ ↦ Iff.rfl)
    (fun _ ↦ some)).mp lottery_isDSICWith

namespace ScalarControl

/-- An increasing, nonuniform scalar grid. -/
def types : Fin 3 ↪o ℝ :=
  OrderEmbedding.ofStrictMono (![1, 2, 4] : Fin 3 → ℝ) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *)

/-- The middle report has zero mass but remains in the incentive domain. -/
noncomputable def law : FinDist (Fin 3) :=
  ⟨![1 / 2, 0, 1 / 2],
    (by intro t; fin_cases t <;> norm_num), (by norm_num [Fin.sum_univ_three])⟩

@[simp] theorem law_pmf (t : Fin 3) : law.pmf t = (![1 / 2, 0, 1 / 2] : Fin 3 → ℝ) t := rfl

noncomputable def quantity : Fin 3 → ℝ := ![0, 1 / 2, 1]

def bindingPayment : Fin 3 → ℝ := ![0, 1, 3]

noncomputable def lowerPayment : Fin 3 → ℝ := ![0, 1 / 2, 3 / 2]

theorem quantity_feasible (t : Fin 3) : 0 ≤ quantity t ∧ quantity t ≤ 1 := by
  fin_cases t <;> norm_num [quantity]

theorem weight_values (t : Fin 3) :
    adjacentVirtualWeight law types t = (![0, -1, 2] : Fin 3 → ℝ) t := by
  fin_cases t <;>
    norm_num [adjacentVirtualWeight, adjacentFlow, strictTail, types, Fin.sum_univ_succ] <;>
    simp only [← FinDist.pmf_eq_coe, law_pmf] <;> norm_num

/-- A null report contributes to virtual surplus because positive flow passes through it. -/
theorem zero_mass_contribution :
    law.pmf 1 = 0 ∧ adjacentVirtualWeight law types 1 = -1 ∧
      adjacentVirtualWeight law types 1 * quantity 1 = -1 / 2 := by
  norm_num only [law_pmf, weight_values, quantity]
  norm_num

theorem binding_ic (t s : Fin 3) :
    0 ≤ types t * quantity t - bindingPayment t -
      (types t * quantity s - bindingPayment s) := by
  fin_cases t <;> fin_cases s <;> norm_num [types, quantity, bindingPayment]

theorem binding_ir (t : Fin 3) : 0 ≤ types t * quantity t - bindingPayment t := by
  fin_cases t <;> norm_num [types, quantity, bindingPayment]

theorem lower_ic (t s : Fin 3) :
    0 ≤ types t * quantity t - lowerPayment t - (types t * quantity s - lowerPayment s) := by
  fin_cases t <;> fin_cases s <;> norm_num [types, quantity, lowerPayment]

theorem lower_ir (t : Fin 3) : 0 ≤ types t * quantity t - lowerPayment t := by
  fin_cases t <;> norm_num [types, quantity, lowerPayment]

theorem scalar_virtualSurplus :
    (∑ t, adjacentVirtualWeight law types t * quantity t) = 3 / 2 := by
  norm_num [weight_values, quantity, Fin.sum_univ_succ]

/-- Apply the named discrete identity, including its actual adjacent and boundary slack terms. -/
theorem binding_revenue : law.expect bindingPayment = 3 / 2 :=
  calc
    law.expect bindingPayment = _ :=
      revenue_eq_adjacentVirtualSurplus_sub_slacks law types quantity bindingPayment
    _ = 3 / 2 := by
      rw [scalar_virtualSurplus]
      norm_num [types, quantity, bindingPayment, strictTail, Fin.sum_univ_succ]

theorem lower_revenue : law.expect lowerPayment = 3 / 4 :=
  calc
    law.expect lowerPayment = _ :=
      revenue_eq_adjacentVirtualSurplus_sub_slacks law types quantity lowerPayment
    _ = 3 / 4 := by
      rw [scalar_virtualSurplus]
      norm_num [types, quantity, lowerPayment, strictTail, Fin.sum_univ_succ]
      norm_num only [← FinDist.pmf_eq_coe, law_pmf]
      norm_num

/-- The lower-endpoint implementability witness is IC but leaves a genuine revenue slack. -/
theorem nonbinding_gap :
    (∑ t, adjacentVirtualWeight law types t * quantity t) - law.expect lowerPayment = 3 / 4 := by
  rw [scalar_virtualSurplus, lower_revenue]
  norm_num

end ScalarControl

end MathEconLib.Examples.Mechanism.FiniteRevenue
