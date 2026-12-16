/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

public import MathEconLib.Epistemic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Agreement and disagreement on a four-state grid

The states `0, 1, 2, 3` form a two-by-two grid. The row agent learns whether the state is below
`2`, so its information partition is `{{0, 1}, {2, 3}}`. The column agent learns the parity of
the state, so its partition is `{{0, 2}, {1, 3}}`. A prior is given by a weight on each state.
The weights need not sum to one: a posterior is a ratio.

## A posterior profile that is not common knowledge

Under the uniform prior and for `E = {0, 1, 3}`, at the state `0` the row agent is certain of `E`
and the column agent gives it probability `1/2`. Aumann's theorem shows that this posterior
profile `(1, 1/2)` is not common knowledge at `0`, and the approximate agreement theorem shows
that it is not common `9/10`-belief there.

At `p = 1/2`, the singleton `{0}` witnesses common belief of the same posterior profile. The
gap is exactly `1 - p`, attaining Neeman's bound.

These statements are about this particular profile. They do not say that the fact of
disagreement cannot be common knowledge: if one agent observes whether an event of probability
strictly between zero and one occurred and the other learns nothing, the agents disagree at
every state, so their disagreement is common knowledge, while no single posterior profile is.

## The modular theorem with distinct priors

Take `G = {0, 3}`, the diagonal of the grid. Under the uniform prior the row agent reports `1/2`
at every state. A column agent with weights `(2, 1, 2, 1)` also reports `1/2` at every state.
The two priors differ, but they give `G` the same posterior on the common-knowledge cell, which
is the hypothesis of `aumann_agreement`, and the theorem applies.

With weights `(3, 1, 1, 3)` the column agent reports `3/4` at every state. The posterior profile
`(1/2, 3/4)` is then common knowledge at every state although the reports differ.
`aumann_agreement` locates the failure: the two priors give `G` different posteriors on the
common-knowledge cell.
-/

@[expose] public section

open MeasureTheory Setoid MathEconLib.Epistemic
open scoped ENNReal NNReal

namespace MathEconLib.Epistemic.FourStateExample

/-! ### The model -/

/-- The measure on the four states that gives the state `i` the weight `w i`. -/
noncomputable def weighted (w : Fin 4 → ℝ≥0) : Measure (Fin 4) := ∑ i, w i • Measure.dirac i

instance (w : Fin 4 → ℝ≥0) : IsFiniteMeasure (weighted w) := by
  unfold weighted
  infer_instance

open Classical in
/-- The measure of a set of states is the sum of the weights of its states. -/
theorem weighted_apply (w : Fin 4 → ℝ≥0) (s : Set (Fin 4)) :
    weighted w s = ((∑ i, if i ∈ s then w i else 0 : ℝ≥0) : ℝ≥0∞) := by
  rw [weighted, FunLike.coe_sum, Finset.sum_apply, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply]
  split_ifs <;> simp [ENNReal.smul_def]

/-- Every partition of the four states is measurable. -/
theorem measurable (P : Partitions (Fin 4)) : P.Measurable := fun _ _ ↦ .of_discrete

/-- If every state has positive weight, every part of every partition has positive measure. -/
theorem weighted_pos {w : Fin 4 → ℝ≥0} (hw : ∀ i, w i ≠ 0) (P : Partitions (Fin 4)) :
    ∀ s ∈ P, 0 < weighted w s := by
  intro s hs
  obtain ⟨a, ha⟩ := nonempty_of_mem_partition P.isPartition hs
  rw [pos_iff_ne_zero, weighted_apply, ENNReal.coe_ne_zero]
  intro h
  exact hw a (by simpa [ha] using Finset.sum_eq_zero_iff.1 h a (Finset.mem_univ a))

/-- The row agent learns whether the state is below `2`. -/
noncomputable abbrev rows : Partitions (Fin 4) :=
  Partition.orderIso _ (ker fun i : Fin 4 ↦ i.val / 2)

/-- The column agent learns the parity of the state. -/
noncomputable abbrev columns : Partitions (Fin 4) :=
  Partition.orderIso _ (ker fun i : Fin 4 ↦ i.val % 2)

open Classical in
/-- A posterior in the weighted model, from sums of weights: for an agent who observes `f`, the
posterior of `S` at `ω` is `q` if the weight of the states of `S` with the same observation as
`ω` is `q` times the weight of all states with that observation, and the latter is not zero. -/
theorem posterior_weighted (f : Fin 4 → ℕ) (w : Fin 4 → ℝ≥0) (S : Set (Fin 4)) (ω : Fin 4)
    {q : ℝ≥0} (hpos : ∑ i, (if f i = f ω then w i else 0) ≠ 0)
    (h : ∑ i, (if i ∈ S ∧ f i = f ω then w i else 0) =
      q * ∑ i, if f i = f ω then w i else 0) :
    posterior (Partition.orderIso _ (ker f)) (weighted w) S ω = q := by
  rw [posterior, Partitions.partOf_orderIso, weighted_apply, weighted_apply]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ker_def]
  rw [h, ENNReal.coe_mul,
    ENNReal.mul_div_cancel_right (by exact_mod_cast hpos) ENNReal.coe_ne_top]

/-- The uniform prior. -/
noncomputable abbrev uniform : Measure (Fin 4) := weighted ![1, 1, 1, 1]

/-- Every part of every partition has positive probability under the uniform prior. -/
theorem uniform_pos (P : Partitions (Fin 4)) : ∀ s ∈ P, 0 < uniform s :=
  weighted_pos (fun i ↦ by fin_cases i <;> simp) P

/-! ### A posterior profile that is not common knowledge -/

/-- The event `{0, 1, 3}`. -/
abbrev E : Set (Fin 4) := {0, 1, 3}

/-- At the state `0`, the row agent is certain of `E`. -/
theorem posterior_rows_zero : posterior rows uniform E 0 = 1 := by
  simpa using posterior_weighted (fun i ↦ i.val / 2) ![1, 1, 1, 1] E 0 (q := 1)
    (by simp [Fin.sum_univ_four]) (by simp [Fin.sum_univ_four])

/-- At the state `0`, the column agent gives `E` probability `1/2`. -/
theorem posterior_columns_zero : posterior columns uniform E 0 = 1 / 2 := by
  simpa using posterior_weighted (fun i ↦ i.val % 2) ![1, 1, 1, 1] E 0 (q := 1 / 2)
    (by simp [Fin.sum_univ_four]) (by simp [Fin.sum_univ_four]; norm_num)

/-- **Application of Aumann's theorem.** At the state `0` the agents' posteriors of `E` are `1`
and `1/2`, and this posterior profile is not common knowledge there. -/
theorem posteriorProfile_not_commonKnowledge :
    posterior rows uniform E 0 ≠ posterior columns uniform E 0 ∧
      ¬(rows ⊔ columns).partOf 0 ⊆
        {ω | posterior rows uniform E ω = 1 ∧ posterior columns uniform E ω = 1 / 2} := by
  have hne : (1 : ℝ≥0∞) ≠ 1 / 2 := (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).ne'
  refine ⟨by rw [posterior_rows_zero, posterior_columns_zero]; exact hne, fun h ↦ hne ?_⟩
  exact aumann_agreement_of_commonPrior (measurable rows) (measurable columns)
    (uniform_pos rows) (uniform_pos columns) .of_discrete 0 h

/-- **Application of approximate agreement.** The posterior profile `(1, 1/2)` of `E` is not
common `9/10`-belief at the state `0`: the two posteriors differ by `1/2 > 2 * (1 - 9/10)`. -/
theorem posteriorProfile_not_commonBelief :
    ¬IsCommonBeliefAt ![rows, columns] uniform (9 / 10)
      {ω | ∀ i, posterior (![rows, columns] i) uniform E ω = ![1, 1 / 2] i} 0 := by
  intro h
  have := abs_toReal_sub_le_of_isCommonBeliefAt (fun i ↦ measurable _)
    (fun i ↦ uniform_pos _) .of_discrete 0 (by norm_num) h 0 1
  norm_num [ENNReal.toReal_div] at this

/-- At `p = 1/2`, the posterior profile `(1, 1/2)` is common `p`-belief and the gap equals
Neeman's bound. Both agents give the witness `{0}` probability `1/2` at state `0`. -/
theorem posteriorProfile_attains_neeman_bound :
    IsCommonBeliefAt ![rows, columns] uniform (1 / 2)
        {ω | ∀ i, posterior (![rows, columns] i) uniform E ω = ![1, 1 / 2] i} 0 ∧
      |(posterior rows uniform E 0).toReal - (posterior columns uniform E 0).toReal| =
        1 - (1 / 2 : ℝ≥0∞).toReal := by
  have hreport (i : Fin 2) : posterior (![rows, columns] i) uniform E 0 = ![1, 1 / 2] i := by
    fin_cases i
    · exact posterior_rows_zero
    · exact posterior_columns_zero
  have hhalf (i : Fin 2) : posterior (![rows, columns] i) uniform {0} 0 = 1 / 2 := by
    fin_cases i
    · simpa using posterior_weighted (fun i ↦ i.val / 2) ![1, 1, 1, 1] {0} 0 (q := 1 / 2)
        (by simp [Fin.sum_univ_four]) (by simp [Fin.sum_univ_four]; norm_num)
    · simpa using posterior_weighted (fun i ↦ i.val % 2) ![1, 1, 1, 1] {0} 0 (q := 1 / 2)
        (by simp [Fin.sum_univ_four]) (by simp [Fin.sum_univ_four]; norm_num)
  refine ⟨⟨{0}, rfl, fun i ω hω ↦ ?_, fun i ω hω ↦ ?_⟩, ?_⟩
  · obtain rfl : ω = 0 := hω
    exact (hhalf i).ge
  · obtain rfl : ω = 0 := hω
    exact (hhalf i).ge.trans (posterior_mono fun ω' hω' ↦ by
      obtain rfl : ω' = 0 := hω'
      exact hreport)
  · rw [posterior_rows_zero, posterior_columns_zero]
    norm_num [ENNReal.toReal_div]

/-! ### The modular theorem with distinct priors -/

/-- The diagonal event `{0, 3}`. -/
abbrev G : Set (Fin 4) := {0, 3}

/-- A column agent's prior under which its posterior of `G` is `1/2` at every state. -/
noncomputable abbrev balanced : Measure (Fin 4) := weighted ![2, 1, 2, 1]

/-- A column agent's prior under which its posterior of `G` is `3/4` at every state. -/
noncomputable abbrev skewed : Measure (Fin 4) := weighted ![3, 1, 1, 3]

/-- Every part of every partition has positive measure under `balanced`. -/
theorem balanced_pos (P : Partitions (Fin 4)) : ∀ s ∈ P, 0 < balanced s :=
  weighted_pos (fun i ↦ by fin_cases i <;> simp) P

/-- Every part of every partition has positive measure under `skewed`. -/
theorem skewed_pos (P : Partitions (Fin 4)) : ∀ s ∈ P, 0 < skewed s :=
  weighted_pos (fun i ↦ by fin_cases i <;> simp) P

/-- Under the uniform prior, the row agent's posterior of `G` is `1/2` at every state. -/
theorem posterior_rows_uniform (ω : Fin 4) : posterior rows uniform G ω = 1 / 2 := by
  have := posterior_weighted (fun i ↦ i.val / 2) ![1, 1, 1, 1] G ω (q := 1 / 2)
    (by fin_cases ω <;> simp [Fin.sum_univ_four])
    (by fin_cases ω <;> simp [Fin.sum_univ_four] <;> norm_num)
  simpa using this

/-- Under the prior `balanced`, the column agent's posterior of `G` is `1/2` at every state. -/
theorem posterior_columns_balanced (ω : Fin 4) : posterior columns balanced G ω = 1 / 2 := by
  have := posterior_weighted (fun i ↦ i.val % 2) ![2, 1, 2, 1] G ω (q := 1 / 2)
    (by fin_cases ω <;> simp [Fin.sum_univ_four])
    (by fin_cases ω <;> simp [Fin.sum_univ_four] <;> norm_num)
  simpa using this

/-- Under the prior `skewed`, the column agent's posterior of `G` is `3/4` at every state. -/
theorem posterior_columns_skewed (ω : Fin 4) : posterior columns skewed G ω = 3 / 4 := by
  have := posterior_weighted (fun i ↦ i.val % 2) ![3, 1, 1, 3] G ω (q := 3 / 4)
    (by fin_cases ω <;> simp [Fin.sum_univ_four])
    (by fin_cases ω <;> simp [Fin.sum_univ_four] <;> norm_num)
  simpa using this

/-- The priors `uniform` and `balanced` are different measures. -/
theorem uniform_ne_balanced : uniform ≠ balanced := by
  intro h
  have := congrArg (fun μ : Measure (Fin 4) ↦ μ {0}) h
  simp only [weighted_apply] at this
  norm_num [Fin.sum_univ_four] at this

/-- The priors `uniform` and `balanced` give `G` the same posterior on the common-knowledge
cell at every state. This is the hypothesis `hcoarse` of `aumann_agreement`. -/
theorem posterior_sup_uniform_eq_balanced (ω : Fin 4) :
    posterior (rows ⊔ columns) uniform G ω = posterior (rows ⊔ columns) balanced G ω := by
  rw [posterior_eq_of_le (measurable rows) (uniform_pos rows) le_sup_left
      .of_discrete ω fun ω' _ ↦ posterior_rows_uniform ω',
    posterior_eq_of_le (measurable columns) (balanced_pos columns) le_sup_right
      .of_discrete ω fun ω' _ ↦ posterior_columns_balanced ω']

/-- **Application of the modular agreement theorem.** The row agent has the uniform prior and
the column agent the different prior `balanced`. Any posterior profile of `G` that is common
knowledge at a state has equal entries. -/
theorem agreement_of_distinct_priors (ω : Fin 4) {p₁ p₂ : ℝ≥0∞}
    (h : (rows ⊔ columns).partOf ω ⊆
      {ω' | posterior rows uniform G ω' = p₁ ∧ posterior columns balanced G ω' = p₂}) :
    p₁ = p₂ :=
  aumann_agreement (measurable rows) (measurable columns) (uniform_pos rows)
    (balanced_pos columns) .of_discrete ω h (posterior_sup_uniform_eq_balanced ω)

/-- With the column prior `skewed`, the posterior profile `(1/2, 3/4)` of `G` is common knowledge
at every state. -/
theorem posteriorProfile_commonKnowledge (ω : Fin 4) :
    (rows ⊔ columns).partOf ω ⊆
      {ω' | posterior rows uniform G ω' = 1 / 2 ∧ posterior columns skewed G ω' = 3 / 4} :=
  fun ω' _ ↦ ⟨posterior_rows_uniform ω', posterior_columns_skewed ω'⟩

/-- **The failed hypothesis.** With the column prior `skewed`, the common-knowledge posterior
profile `(1/2, 3/4)` has unequal entries, so by `aumann_agreement` the two priors give `G`
different posteriors on the common-knowledge cell. -/
theorem posterior_sup_uniform_ne_skewed (ω : Fin 4) :
    posterior (rows ⊔ columns) uniform G ω ≠ posterior (rows ⊔ columns) skewed G ω := by
  intro hcoarse
  have h := aumann_agreement (measurable rows) (measurable columns)
    (uniform_pos rows) (skewed_pos columns) .of_discrete ω
    (posteriorProfile_commonKnowledge ω) hcoarse
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h
  norm_num at h

end MathEconLib.Epistemic.FourStateExample
