/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.CausalInference.GrossFlow
import MathEconLib.Probability.FinDist.SupportedCoupling
import Mathlib.Tactic.NormNum

/-!
# Compatibility of randomized arm shares with monotone treatment receipt

A trial assigns encouragement by a fair coin. In the control arm, half the population receives
dose zero and half receives dose two. In the encouragement arm, half receives dose one and half
receives dose two.

The encouragement law stochastically dominates the control law, so an ordered coupling gives a
population in which nobody decreases their dose. Random assignment and consistency then give the
specified observed dose shares in both arms. This establishes compatibility with monotone receipt
from the arm shares. The proof makes no assumption on how receipt is paired across arms in the
population that originally generated the shares.
-/

-- The example is anonymous, and its model is local to this file.
set_option linter.privateModule false

open MathEconLib MathEconLib.CausalInference MathEconLib.Probability

namespace MathEconLib.Examples.CausalInference.OrderedTreatmentCompatibility

private noncomputable def control : FinDist (Fin 3) :=
  (FinDist.uniform : FinDist Bool).map fun b ↦ if b then 2 else 0

private noncomputable def encouraged : FinDist (Fin 3) :=
  (FinDist.uniform : FinDist Bool).map fun b ↦ if b then 2 else 1

/-- Each response type records the dose it would receive in each arm. -/
private def dose : PotentialResponse Bool (Fin 3 × Fin 3) (Fin 3)
  | false, x => x.1
  | true, x => x.2

/-- Pair a draw from the response-type population with an independent fair assignment. -/
private noncomputable def experiment (μ : FinDist (Fin 3 × Fin 3)) :
    FinDist (Bool × (Fin 3 × Fin 3)) := by
  let π : FinDist Bool := FinDist.uniform
  refine ⟨fun x ↦ π.pmf x.1 * μ.pmf x.2, fun x ↦ mul_nonneg (π.nonneg x.1) (μ.nonneg x.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, μ.sum_one, mul_one, π.sum_one]

/-- An ordered response-type population reproduces every observed dose share in both arms. -/
example : ∃ μ : FinDist (Fin 3 × Fin 3),
    (∀ k, PotentialResponse.NoExit dose {x | 0 < μ.pmf x} (Set.Ici k) false true) ∧
    ∀ (z : Bool) (a : Fin 3),
      (experiment μ).probEvent {x | x.1 = z ∧ dose x.1 x.2 = a} /
        (experiment μ).probEvent {x | x.1 = z} = (if z then encouraged else control).pmf a := by
  let : MeasurableSpace (Fin 3) := ⊤
  have hdom : StochasticLE control.toMeasure encouraged.toMeasure := by
    rw [FinDist.stochasticLE_toMeasure_iff_expect_le]
    intro u hu
    rw [control, encouraged, FinDist.expect_map, FinDist.expect_map]
    exact FinDist.expect_mono _ _ _ fun b ↦ hu (by cases b <;> decide)
  obtain ⟨μ, hcontrol, hencouraged, hord⟩ :=
    FinDist.stochasticLE_toMeasure_iff_exists_coupling.1 hdom
  refine ⟨μ, PotentialResponse.forall_noExit_Ici_iff.2 (fun x hx ↦ hord x.1 x.2 hx), ?_⟩
  intro z a
  have hz : 0 < (FinDist.uniform : FinDist Bool).pmf z := by
    norm_num [FinDist.uniform_pmf]
  have hshare := PotentialResponse.probEvent_observed_div_eq
    (P := experiment μ) (D := dose) (t := fun x ↦ dose x.1 x.2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hz ({a} : Set (Fin 3))
  simp only [Set.mem_singleton_iff] at hshare
  rw [hshare, ← FinDist.map_pmf_eq_probEvent]
  cases z
  · exact congrArg (fun p : FinDist (Fin 3) ↦ p.pmf a) hcontrol
  · exact congrArg (fun p : FinDist (Fin 3) ↦ p.pmf a) hencouraged

end MathEconLib.Examples.CausalInference.OrderedTreatmentCompatibility
