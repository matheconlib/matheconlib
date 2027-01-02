/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism
public import MathEconLibExamples.Mechanism.AffineMaximizer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Affine maximizers: dictatorship, efficiency and a zero-weight control

Exercise the affine-maximizer API on the unrestricted domain with two agents and three outcomes.

* Dictatorship is an affine maximizer and DSIC without transfers. Its outcome rule is then slice
  weakly monotone, and agent `1`'s report never changes the outcome.
* An efficient rule is an affine maximizer with unit weights, and its weighted Groves mechanism
  with these weights is its Groves mechanism.
* **Zero weights.** Agent `0`'s favorite outcomes are selected, and ties are broken against agent
  `1`. This rule maximizes agent `0`'s value, so it is an affine maximizer with weights `(1, 0)`
  and no constants. It is not slice weakly monotone, so no transfers make it DSIC. Hence
  `isDSIC_affineGroves` needs every weight to be positive.
-/

@[expose] public section

namespace MathEconLib.Tests.Mechanism.AffineMaximizer

open MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism
open MathEconLib.Mechanism.DirectMechanism.Quasilinear
open MathEconLib.Examples.Mechanism.AffineMaximizer

/-- Values on the unrestricted domain with two agents and three outcomes. -/
abbrev env : QuasilinearEnvironment (Fin 2) (fun _ ↦ Fin 3 → ℝ) (Fin 3) :=
  .ofPrivate fun _ t a ↦ t a

section Dictatorship

example : IsAffineMaximizer (dictator (I := Fin 2) (A := Fin 3) 0) :=
  isAffineMaximizer_dictator 0

example : IsDSIC env (dictatorship 0) := isDSIC_dictatorship 0

example : SliceWeaklyMonotone (fun (_ : Fin 2) (t : Fin 3 → ℝ) a ↦ t a) (dictator 0) :=
  (isDSIC_dictatorship (I := Fin 2) (A := Fin 3) 0).sliceWeaklyMonotone

/-- The dictator's strict favorite is selected, whatever agent `1` reports. -/
example (t : Fin 3 → ℝ) : dictator 0 ![![0, 0, 1], t] = 2 := by
  have h := isMaxOn_univ_iff.1 (isMaxOn_dictator (0 : Fin 2) ![![0, 0, 1], t]) 2
  generalize dictator 0 ![![0, 0, 1], t] = a at h
  fin_cases a <;> first | rfl | norm_num at h

end Dictatorship

section Efficiency

/-- Select a total-value maximizer. -/
noncomputable def efficientRule (v : Fin 2 → Fin 3 → ℝ) : Fin 3 :=
  favorite (env.totalValue v)

theorem isEfficient_efficientRule (h : Fin 2 → (Fin 2 → Fin 3 → ℝ) → ℝ) :
    IsEfficient env (groves env efficientRule h) :=
  fun v ↦ isMaxOn_favorite (env.totalValue v)

example (h : Fin 2 → (Fin 2 → Fin 3 → ℝ) → ℝ) : IsAffineMaximizer efficientRule :=
  (isEfficient_efficientRule h).isAffineMaximizer

example (h : Fin 2 → (Fin 2 → Fin 3 → ℝ) → ℝ) :
    affineGroves efficientRule 1 0 h = groves env efficientRule h :=
  affineGroves_one_zero

end Efficiency

section ZeroWeight

/-- Among agent `0`'s favorite outcomes there is one that agent `1` values least. -/
theorem exists_spiteful (v : Fin 2 → Fin 3 → ℝ) :
    ∃ a, IsMaxOn (v 0) Set.univ a ∧ ∀ b, IsMaxOn (v 0) Set.univ b → v 1 a ≤ v 1 b := by
  classical
  obtain ⟨m, hm⟩ := Finite.exists_max (v 0)
  have hS : (Finset.univ.filter fun b ↦ IsMaxOn (v 0) Set.univ b).Nonempty :=
    ⟨m, by simpa [isMaxOn_univ_iff] using hm⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image _ (v 1) hS
  exact ⟨a, (Finset.mem_filter.1 ha).2, fun b hb ↦ hmin b (by simpa using hb)⟩

/-- Select one of agent `0`'s favorite outcomes that agent `1` values least. -/
noncomputable def spiteful (v : Fin 2 → Fin 3 → ℝ) : Fin 3 :=
  (exists_spiteful v).choose

theorem isMaxOn_spiteful (v : Fin 2 → Fin 3 → ℝ) : IsMaxOn (v 0) Set.univ (spiteful v) :=
  (exists_spiteful v).choose_spec.1

theorem spiteful_le (v : Fin 2 → Fin 3 → ℝ) {b : Fin 3} (hb : IsMaxOn (v 0) Set.univ b) :
    v 1 (spiteful v) ≤ v 1 b :=
  (exists_spiteful v).choose_spec.2 b hb

/-- The rule maximizes the weighted welfare with weights `(1, 0)` and no constants. -/
theorem isAffineMaximizer_spiteful : IsAffineMaximizer spiteful := by
  refine ⟨Pi.single 0 1, 0, Pi.single_nonneg.2 zero_le_one, by simp, fun v ↦ ?_⟩
  simpa only [affineWelfare_single] using isMaxOn_spiteful v

/-- Agent `0` is indifferent between outcomes `0` and `1` and likes both better than `2`. -/
def tie : Fin 3 → ℝ := ![1, 1, 0]

private theorem isMaxOn_tie (t : Fin 3 → ℝ) (b : Fin 3) (hb : b ≠ 2) :
    IsMaxOn (![tie, t] 0) Set.univ b := by
  refine isMaxOn_univ_iff.2 fun x ↦ ?_
  fin_cases b <;> fin_cases x <;> simp_all [tie]

private theorem spiteful_tie (t : Fin 3 → ℝ) (c : Fin 3) (hc : c ≠ 2)
    (hlt : ∀ b, b ≠ 2 → b ≠ c → t c < t b) : spiteful ![tie, t] = c := by
  have hmax := isMaxOn_univ_iff.1 (isMaxOn_spiteful ![tie, t]) 0
  have hle := spiteful_le ![tie, t] (isMaxOn_tie t c hc)
  generalize spiteful ![tie, t] = a at hmax hle
  by_contra hne
  have ha : a ≠ 2 := by
    rintro rfl
    norm_num [tie] at hmax
  exact absurd hle (not_le.2 (by simpa using hlt a ha hne))

/-- At an agent-`0` tie, agent `1` reporting a preference for `0` gets outcome `1`. -/
theorem spiteful_tie_left : spiteful ![tie, ![1, 0, 0]] = 1 :=
  spiteful_tie _ 1 (by decide) fun b hb hb1 ↦ by fin_cases b <;> simp_all

/-- At an agent-`0` tie, agent `1` reporting a preference for `1` gets outcome `0`. -/
theorem spiteful_tie_right : spiteful ![tie, ![0, 1, 0]] = 0 :=
  spiteful_tie _ 0 (by decide) fun b hb hb0 ↦ by fin_cases b <;> simp_all

private theorem update_tie (s t : Fin 3 → ℝ) : Function.update ![tie, s] 1 t = ![tie, t] := by
  funext j
  fin_cases j <;> rfl

/-- Agent `1`'s misreport losses around the two-cycle of these reports sum to `-2`. -/
theorem not_sliceWeaklyMonotone_spiteful :
    ¬ SliceWeaklyMonotone (fun (_ : Fin 2) (t : Fin 3 → ℝ) a ↦ t a) spiteful := by
  intro h
  have := h 1 ![tie, 0] ![1, 0, 0] ![0, 1, 0]
  simp only [misreportLoss, update_tie, spiteful_tie_left, spiteful_tie_right] at this
  norm_num at this

/-- **Zero weights.** No transfers make the zero-weight affine maximizer DSIC. -/
theorem not_exists_isDSIC_spiteful :
    ¬ ∃ τ : Fin 2 → (Fin 2 → Fin 3 → ℝ) → ℝ, IsDSIC env ⟨spiteful, τ⟩ :=
  fun ⟨_, hτ⟩ ↦ not_sliceWeaklyMonotone_spiteful hτ.sliceWeaklyMonotone

/-- In particular, weighted Groves transfers with the rule's own weights `(1, 0)` fail. -/
example (C : Fin 3 → ℝ) (h : Fin 2 → (Fin 2 → Fin 3 → ℝ) → ℝ) :
    ¬ IsDSIC env (affineGroves spiteful (Pi.single 0 1) C h) :=
  fun hM ↦ not_exists_isDSIC_spiteful ⟨_, hM⟩

end ZeroWeight

section WeightedVCG

example : IsAffineMaximizer weightedRule := isAffineMaximizer_weightedRule

example : IsDSIC env weightedVCG := isDSIC_weightedVCG

/-- The constants decide the all-zero profile, and each agent's transfer divides the selected
outcome's constant by its weight. -/
example : weightedRule 0 = 2 ∧ weightedVCG.transfer 0 0 = 2 ∧ weightedVCG.transfer 1 0 = 1 :=
  ⟨weightedRule_zero, transfer_weightedVCG_zero⟩

end WeightedVCG

end MathEconLib.Tests.Mechanism.AffineMaximizer

end
