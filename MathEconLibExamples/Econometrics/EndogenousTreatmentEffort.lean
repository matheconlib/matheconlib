/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.CausalInference.Compliance
public import MathEconLib.ComparativeStatics.Topkis
public import MathEconLibExamples.Econometrics.LATE

/-!
# Treatment uptake with preparation effort

A person chooses whether to participate in a program. Participants can prepare at no cost.
Preparation pays 1 without encouragement and 3 with encouragement. Participation costs either
1 or 3, depending on the person's type. People participate when the optimized payoffs tie.

Partial maximization over preparation preserves supermodularity. Increasing differences of
the resulting values make treatment monotone in encouragement. The low-cost type always
participates and the high-cost type participates only with encouragement, at a tie.
The treatment comparison supplies no defiers in the finite IV model. Instrument independence
comes from randomization. Together they identify the first stage as the probability of a
complier.

## References

Donald M. Topkis (1998), *Supermodularity and Complementarity*, Princeton University Press,
Section 2.7.2, Theorem 2.7.6. [DOI: 10.1515/9781400822539](https://doi.org/10.1515/9781400822539).

Guido W. Imbens and Joshua D. Angrist (1994), *Identification and Estimation of Local Average
Treatment Effects*, *Econometrica* **62**(2), 467–475.
[DOI: 10.2307/2951620](https://doi.org/10.2307/2951620). This example supplies the
monotonicity condition for the finite binary model.
-/

@[expose] public section

open MathEconLib.CausalInference MathEconLib.ComparativeStatics

namespace MathEconLib.Examples.Econometrics.EndogenousTreatmentEffort

/-- Payoff at a preparation decision and a treatment-encouragement pair. High-cost types pay 3
to participate and low-cost types pay 1. -/
def payoff (highCost : Bool) (p : Bool × (Bool × Bool)) : ℤ :=
  (p.1.toNat : ℤ) * (if p.2.2 then 3 else 1) - (if highCost then 3 else 1) * (p.2.1.toNat : ℤ)

/-- The preparation menu at a treatment-encouragement pair. Only participants can prepare. -/
def effortMenu (t : Bool × Bool) : Set Bool := Set.Iic t.1

/-- A participant's optimal payoff includes preparation, which is strictly beneficial. -/
def optimized (highCost : Bool) (t : Bool × Bool) : ℤ := payoff highCost (t.1, t)

private theorem effortMenu_sublattice :
    IsSublattice {p : Bool × (Bool × Bool) | p.1 ∈ effortMenu p.2} := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq
    change p.1 ⊔ q.1 ≤ p.2.1 ⊔ q.2.1
    exact sup_le_sup hp hq
  · intro p hp q hq
    change p.1 ⊓ q.1 ≤ p.2.1 ⊓ q.2.1
    exact inf_le_inf hp hq

private theorem payoff_supermodular (highCost : Bool) (p q : Bool × (Bool × Bool)) :
    payoff highCost p + payoff highCost q ≤
      payoff highCost (p ⊔ q) + payoff highCost (p ⊓ q) := by
  rcases p with ⟨x, d, z⟩
  rcases q with ⟨x', d', z'⟩
  cases highCost <;> cases x <;> cases d <;> cases z <;> cases x' <;> cases d' <;>
    cases z' <;> decide

private theorem optimized_isGreatest (highCost : Bool) (t : Bool × Bool) :
    IsGreatest ((fun x ↦ payoff highCost (x, t)) '' effortMenu t) (optimized highCost t) := by
  constructor
  · exact ⟨t.1, Set.mem_Iic.mpr le_rfl, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases t with ⟨d, z⟩
    change x ≤ d at hx
    cases highCost <;> cases x <;> cases d <;> cases z <;>
      first | decide | exact False.elim ((show ¬ (true ≤ false) by decide) hx)

/-- Encouragement raises the payoff advantage of participation after optimizing preparation. -/
theorem optimized_increasingDifferences (highCost : Bool) {d d' z z' : Bool}
    (hd : d ≤ d') (hz : z ≤ z') :
    optimized highCost (d', z) + optimized highCost (d, z') ≤
      optimized highCost (d', z') + optimized highCost (d, z) :=
  increasingDifferences_of_supermodular_prod
    (supermodular_of_isGreatest_image effortMenu_sublattice
      (fun p q _ _ ↦ payoff_supermodular highCost p q) (optimized_isGreatest highCost)) hd hz

/-- A person participates whenever its optimized payoff weakly beats staying out. -/
def treatment : PotentialResponse Bool Bool Bool :=
  fun z highCost ↦ decide (optimized highCost (false, z) ≤ optimized highCost (true, z))

/-- Increasing differences and a fixed rule of participating at ties make uptake monotone. -/
theorem treatment_monotone (highCost : Bool) : Monotone fun z ↦ treatment z highCost := by
  intro z z' hz
  simp only [Bool.le_iff_imp, treatment, decide_eq_true_eq]
  intro h
  apply le_of_add_le_add_right (a := optimized highCost (false, z))
  calc
    optimized highCost (false, z') + optimized highCost (false, z) =
        optimized highCost (false, z) + optimized highCost (false, z') := add_comm ..
    _ ≤ optimized highCost (true, z) + optimized highCost (false, z') := add_le_add_left h _
    _ ≤ optimized highCost (true, z') + optimized highCost (false, z) :=
      optimized_increasingDifferences highCost (by decide) hz

/-- Switching on encouragement never moves a person out of treatment. -/
theorem treatment_noExit : PotentialResponse.NoExit treatment Set.univ {true} false true := by
  intro highCost _ h
  simp only [Set.mem_singleton_iff] at h ⊢
  exact Bool.le_iff_imp.mp (treatment_monotone highCost (by decide : false ≤ true)) h

/-- The high-cost type is a complier and joins the program at an encouraged tie. -/
theorem highCost_complier :
    optimized true (false, true) = optimized true (true, true) ∧
      treatment false true = false ∧ treatment true true = true := by decide

/-- The low-cost type always joins the program, including at the unencouraged tie. -/
theorem lowCost_alwaysTaker :
    optimized false (false, false) = optimized false (true, false) ∧
      treatment false false = true ∧ treatment true false = true := by decide

/-- The high-cost type would still stay out if unable to prepare under encouragement. -/
theorem highCost_noPreparation :
    payoff true (false, (true, true)) < payoff true (false, (false, true)) := by decide

/-- A uniformly randomized binary instrument with two equally likely cost types and potential
outcome equal to the treatment indicator. -/
noncomputable def experiment : BinaryIVPotentialOutcomes (Bool × Bool) :=
  BinaryIVPotentialOutcomes.randomized Bool treatment
    (fun d _ ↦ BinaryIVPotentialOutcomes.boolIndicator d)

/-- The choice comparison supplies the no-defiers premise on the experiment's positive support. -/
theorem experiment_noDefiers : experiment.NoDefiers := by
  intro ω _ h
  change treatment false ω.2 = true at h
  change treatment true ω.2 = true
  simpa only [Set.mem_singleton_iff] using treatment_noExit ω.2 (Set.mem_univ _) h

/-- The independent instrument comes from the experiment's random assignment. -/
theorem experiment_instrumentIndependent : experiment.InstrumentIndependent :=
  BinaryIVPotentialOutcomes.randomized_instrumentIndependent treatment
    (fun d _ ↦ BinaryIVPotentialOutcomes.boolIndicator d)

/-- The randomized experiment's first stage equals its probability of compliers. -/
theorem experiment_firstStage :
    experiment.toBinaryInstrumentData.firstStage =
      experiment.law.probEvent experiment.compliers :=
  experiment.firstStage_eq_probEvent_compliers
    experiment_instrumentIndependent experiment_noDefiers

end MathEconLib.Examples.Econometrics.EndogenousTreatmentEffort
