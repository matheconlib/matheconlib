/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Choice
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Two-good total-value maximization with vector reports

Two agents each report a pair of real per-good values. Values are additive across the two goods;
an agent may receive both. Each good has one unit of supply shared between the agents. Feasible
allocations are nonnegative and satisfy the joint per-good sum constraint, including fractional
allocations. There is no unit-demand constraint across goods.

The rule awards each good to its highest nonnegative reported value, breaking ties in favor of
agent zero, and withholds a good when both values are negative. It selects zero or one units and
maximizes total value over the entire feasible set at every real vector-report profile. Per-good
optimization is valid here because both additive values and the declared feasibility constraints
separate across goods. This argument does not assert the same for unit-demand or complementary
values.

The main theorem applies `IsTotalValueMaximizingOn`; its subtype corollary applies the named
compatibility theorem. Concrete profiles check split awards, both goods to one agent, ties and a
withheld negative-value good. Double awards violate supply even when individual bounds hold;
withholding everything is feasible but fails total-value maximization. Transfers are zero data;
no payment, incentive, participation, or Groves result is asserted.
-/

@[expose] public section

namespace MathEconLib.Examples.Mechanism.TwoGoodEfficiency

open MathEconLib.Mechanism

/-- An allocation gives each of two agents a quantity of each of two goods. -/
abbrev Allocation := Fin 2 → Fin 2 → ℝ

/-- The two coordinates are the agent's additive per-good values. -/
def coordinate (t : ℝ × ℝ) (g : Fin 2) : ℝ := if g = 0 then t.1 else t.2

/-- Supply is shared across agents separately for each good. -/
def feasible : Set Allocation := {x | (∀ i g, 0 ≤ x i g) ∧ ∀ g, ∑ i, x i g ≤ 1}

/-- Additive own-type valuations on the existing generic environment carrier. -/
def environment : QuasilinearEnvironment (Fin 2) (fun _ ↦ ℝ × ℝ) Allocation :=
  QuasilinearEnvironment.ofPrivate fun i t x ↦ ∑ g, coordinate t g * x i g

/-- A single good goes to its highest nonnegative value, with priority to agent zero on ties. -/
noncomputable def share (a b : ℝ) (i : Fin 2) : ℝ :=
  if 0 ≤ a ∧ b ≤ a then (if i = 0 then 1 else 0)
  else if 0 ≤ b then (if i = 1 then 1 else 0) else 0

/-- Each agent receives a nonnegative quantity of the good. -/
theorem share_nonneg (a b : ℝ) (i : Fin 2) : 0 ≤ share a b i := by
  unfold share
  split_ifs <;> norm_num

/-- The rule either awards the whole good to an agent or awards them none of it. -/
theorem share_zero_or_one (a b : ℝ) (i : Fin 2) : share a b i = 0 ∨ share a b i = 1 := by
  unfold share
  split_ifs <;> simp

/-- The two awards together consume at most one unit. -/
theorem share_supply (a b : ℝ) : share a b 0 + share a b 1 ≤ 1 := by
  by_cases h : 0 ≤ a ∧ b ≤ a
  · simp [share, h]
  · by_cases hb : 0 ≤ b <;> simp [share, h, hb]

/-- The single-good rule beats every nonnegative allocation respecting total supply. -/
theorem share_maximizes (a b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
    a * x + b * y ≤ a * share a b 0 + b * share a b 1 := by
  by_cases h : 0 ≤ a ∧ b ≤ a
  · have hm : a * x + b * y ≤ a := calc
      a * x + b * y ≤ a * x + a * y :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h.2 hy)
      _ = a * (x + y) := (mul_add a x y).symm
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hs h.1
      _ = a := mul_one a
    simpa [share, h] using hm
  · by_cases hb : 0 ≤ b
    · have hab : a ≤ b := by
        by_cases ha : 0 ≤ a
        · exact le_of_lt (lt_of_not_ge fun hba ↦ h ⟨ha, hba⟩)
        · exact (le_of_not_ge ha).trans hb
      have hm : a * x + b * y ≤ b := calc
        a * x + b * y ≤ b * x + b * y :=
          add_le_add (mul_le_mul_of_nonneg_right hab hx) (le_refl _)
        _ = b * (x + y) := (mul_add b x y).symm
        _ ≤ b * 1 := mul_le_mul_of_nonneg_left hs hb
        _ = b := mul_one b
      simpa [share, h, hb] using hm
    · have ha : a ≤ 0 := le_of_not_ge fun ha ↦ h ⟨ha, (le_of_not_ge hb).trans ha⟩
      have hm := add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hx)
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hy)
      simpa [share, h, hb] using hm

/-- A vector-report allocation rule with no monetary component used in its objective. -/
noncomputable def mechanism : DirectMechanism (Fin 2) (fun _ ↦ ℝ × ℝ) Allocation where
  outcome r i g := share (coordinate (r 0) g) (coordinate (r 1) g) i
  transfer _ _ := 0

/-- The selected allocation awards whole units, even though the comparison set permits fractions. -/
theorem outcome_zero_or_one (r : Profile (fun _ : Fin 2 ↦ ℝ × ℝ)) (i g : Fin 2) :
    mechanism.outcome r i g = 0 ∨ mechanism.outcome r i g = 1 := share_zero_or_one _ _ i

/-- Every report produces nonnegative allocations that respect each good's joint supply. -/
theorem outcome_feasible (r : Profile (fun _ : Fin 2 ↦ ℝ × ℝ)) :
    mechanism.outcome r ∈ feasible := by
  refine ⟨fun i g ↦ share_nonneg _ _ i, ?_⟩
  intro g
  simpa [mechanism, Fin.sum_univ_succ] using
    share_supply (coordinate (r 0) g) (coordinate (r 1) g)

/-- Total value can be grouped by good, with both agents' allocations in each summand. -/
theorem totalValue_eq (r : Profile (fun _ : Fin 2 ↦ ℝ × ℝ)) (x : Allocation) :
    environment.totalValue r x =
      ∑ g, (coordinate (r 0) g * x 0 g + coordinate (r 1) g * x 1 g) := by
  change (∑ i, ∑ g, coordinate (r i) g * x i g) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp [Fin.sum_univ_succ]

/-- At every real vector-report profile, the selected allocation is feasible and maximizes total
value over all nonnegative allocations satisfying joint per-good supply. -/
theorem isTotalValueMaximizingOn :
    DirectMechanism.IsTotalValueMaximizingOn environment mechanism feasible := by
  rw [DirectMechanism.isTotalValueMaximizingOn_iff]
  intro r
  refine ⟨outcome_feasible r, fun x hx ↦ ?_⟩
  rw [totalValue_eq, totalValue_eq]
  apply Finset.sum_le_sum
  intro g _
  have hs : x 0 g + x 1 g ≤ 1 := by
    simpa [Fin.sum_univ_succ] using hx.2 g
  exact share_maximizes _ _ _ _ (hx.1 0 g) (hx.1 1 g) hs

/-- Apply exact subtype compatibility to the same selected maximizer and valuations. -/
theorem isEfficient_subtype :
    DirectMechanism.IsEfficient (environment.restrictOutcomes feasible)
      (mechanism.restrictOutcomes feasible outcome_feasible) :=
  isTotalValueMaximizingOn.isEfficient_subtype

/-- The agents have different highest-value goods. -/
def splitReports (i : Fin 2) : ℝ × ℝ := if i = 0 then (3, 1) else (1, 4)

/-- At the split reports, each agent receives the good with the same index. -/
theorem split_outcome :
    mechanism.outcome splitReports = fun i g ↦ if i = g then 1 else 0 := by
  funext i g
  fin_cases i <;> fin_cases g <;> norm_num [mechanism, share, coordinate, splitReports]

/-- The split award yields total value seven, the sum of the winners' per-good values. -/
theorem split_totalValue :
    environment.totalValue splitReports (mechanism.outcome splitReports) = 7 := by
  rw [totalValue_eq]
  norm_num [mechanism, share, coordinate, splitReports, Fin.sum_univ_succ]

/-- The model permits an agent to receive both goods. -/
theorem both_goods_to_first :
    mechanism.outcome (fun i ↦ if i = 0 then (3, 5) else (1, 2)) =
      fun i _ ↦ if i = 0 then 1 else 0 := by
  funext i g
  fin_cases i <;> fin_cases g <;> norm_num [mechanism, share, coordinate]

/-- Tied positive values favor agent zero; a good with two negative values is withheld. -/
theorem tie_and_negative_outcome :
    mechanism.outcome (fun _ ↦ (2, -1)) = fun i g ↦ if i = 0 ∧ g = 0 then 1 else 0 := by
  funext i g
  fin_cases i <;> fin_cases g <;> norm_num [mechanism, share, coordinate]

/-- Individual unit bounds do not prevent double-awarding each good. -/
theorem double_awards_infeasible :
    (∀ _ _ : Fin 2, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
      (fun _ _ : Fin 2 ↦ (1 : ℝ)) ∉ feasible := by
  norm_num [feasible]

/-- Withholding both goods is feasible, but strictly worse at the split profile. -/
theorem zero_feasible_but_suboptimal :
    (fun _ _ : Fin 2 ↦ (0 : ℝ)) ∈ feasible ∧
      environment.totalValue splitReports (fun _ _ ↦ 0) <
        environment.totalValue splitReports (mechanism.outcome splitReports) := by
  constructor
  · simp [feasible]
  · rw [split_totalValue, totalValue_eq]
    norm_num

/-- Feasibility alone cannot certify a rule that withholds everything at the split profile. -/
theorem zero_selection_not_maximizing
    (M : DirectMechanism (Fin 2) (fun _ ↦ ℝ × ℝ) Allocation)
    (hzero : M.outcome splitReports = fun _ _ ↦ 0) :
    ¬ DirectMechanism.IsTotalValueMaximizingOn environment M feasible := by
  intro h
  have hle := h.totalValue_le splitReports (outcome_feasible splitReports)
  rw [split_totalValue, hzero, totalValue_eq] at hle
  norm_num at hle

end MathEconLib.Examples.Mechanism.TwoGoodEfficiency
