/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
public import MathEconLib.Probability.FinDist.OverlapCertificate
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The reciprocal overlap ledger for finite distributions

This file is the *local* (per-index) layer above the static restricted-overlap
certificate for a finite distribution. The static layer is the division-free
second-moment inequality

`(Σᵢ wᵢ Pr(Eᵢ))² ≤ Pr(⋃ᵢ Eᵢ) · Σᵢⱼ wᵢwⱼ Pr(Eᵢ ∩ Eⱼ)`,

the classical Chung–Erdős / second-moment bound, proved in
`MathEconLib.Probability.FinDist.OverlapCertificate` as
`FinDist.sq_sum_mul_probEvent_le` (with the division form
`FinDist.sq_sum_mul_probEvent_div_le`). The static file landed on the fork
while this file was being written, so the ledger layer *imports* the static
certificate and consumes it through that theorem; the only place the static
layer is used is `FinDist.globalSecondMoment_le_probEvent_iUnion_of_static`.
The ledger layer sharpens the static bound by keeping one overlap budget per
index instead of a single global budget.

Fix a finite distribution `d`, a finite family of events `E : ι → Set α`, and
nonnegative weights `w : ι → ℝ`. Write `Z a = Σᵢ wᵢ 1_{Eᵢ}(a)` for the weighted
event count at outcome `a`, `pᵢ = Pr(Eᵢ)` for the event probabilities, and
`rᵢ = Σⱼ wⱼ Pr(Eᵢ ∩ Eⱼ)` for the *overlap row* of index `i`. The key identity is

`Pr(Z > 0) = Σᵢ wᵢ E[1_{Eᵢ} / Z]`,

where the summand at outcomes with `Z a = 0` is read with the convention
`0⁻¹ = 0`; terms with `pᵢ = 0` or `wᵢ = 0` contribute zero. Cauchy–Schwarz per
index, `pᵢ² ≤ rᵢ · E[1_{Eᵢ} / Z]`, then gives the *reciprocal ledger bound*

`Pr(Z > 0) ≥ Σᵢ wᵢ pᵢ² / rᵢ`

(terms with `rᵢ = 0` contribute zero, since then `pᵢ = 0` whenever `wᵢ > 0`).
By Titu's lemma (Sedrakyan), the ledger bound always dominates the global
second-moment bound `(Σᵢ wᵢ pᵢ)² / Σᵢ wᵢ rᵢ` obtained from the static
inequality, and the domination is strict in general: the two-cluster witness in
this file has ledger bound `1` against a global bound of `9 / 10`.

This is classical union-bound / second-moment mathematics. The contribution of
this file is not a new probability inequality; it is the reusable
restricted-row interface — per-index overlap rows instead of one global energy —
packaged against `FinDist.expect` and `FinDist.probEvent`, with an economic
client (imperfect targeting / program coverage) proved in-package.

## Main definitions

* `FinDist.setInd`: The `{0, 1}`-valued indicator of a set of outcomes.
* `FinDist.eventCount`: The weighted event count `Z`.
* `FinDist.overlapRow`: The overlap row `rᵢ`.
* `FinDist.recipExpect`: The reciprocal term `E[1_{Eᵢ} / Z]`.
* `FinDist.reciprocalLedger`: The ledger bound `Σᵢ wᵢ pᵢ² / rᵢ`.
* `FinDist.globalSecondMoment`: The global bound `(Σᵢ wᵢ pᵢ)² / Σᵢ wᵢ rᵢ`.

## Main statements

* `FinDist.probEvent_eventCount_pos_eq_sum`: The identity
  `Pr(Z > 0) = Σᵢ wᵢ E[1_{Eᵢ} / Z]`.
* `FinDist.reciprocalLedger_le_probEvent_eventCount_pos`: The ledger bound.
* `FinDist.globalSecondMoment_le_reciprocalLedger`: Domination over the
  global second-moment bound.
* `FinDist.probEvent_iUnion_ge_sum_sq_div_overlap`: Program coverage client.
* `FinDist.twoCluster_globalSecondMoment_lt_reciprocalLedger`: Strictness.
* `FinDist.signedWeights_counterexample`: Nonnegativity of the weights is
  load-bearing; with a signed weight both the identity and the bound fail.

## Tags

probability, finite distributions, second moment, overlap, coverage
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability

namespace FinDist

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-! ### Indicators and the weighted event count -/

/-- The `{0, 1}`-valued indicator of a set of outcomes. -/
noncomputable def setInd (e : Set α) [DecidablePred (· ∈ e)] (a : α) : ℝ :=
  if a ∈ e then 1 else 0

lemma setInd_apply (e : Set α) [DecidablePred (· ∈ e)] (a : α) :
    setInd e a = if a ∈ e then 1 else 0 := rfl

lemma setInd_nonneg (e : Set α) [DecidablePred (· ∈ e)] (a : α) : 0 ≤ setInd e a := by
  rw [setInd_apply]
  split_ifs <;> norm_num

lemma setInd_of_mem {e : Set α} [DecidablePred (· ∈ e)] {a : α} (h : a ∈ e) :
    setInd e a = 1 := by
  rw [setInd_apply, if_pos h]

lemma setInd_of_notMem {e : Set α} [DecidablePred (· ∈ e)] {a : α} (h : a ∉ e) :
    setInd e a = 0 := by
  rw [setInd_apply, if_neg h]

lemma setInd_sq (e : Set α) [DecidablePred (· ∈ e)] (a : α) :
    setInd e a ^ 2 = setInd e a := by
  rw [setInd_apply]
  split_ifs <;> norm_num

lemma setInd_inter (e f : Set α) [DecidablePred (· ∈ e)] [DecidablePred (· ∈ f)]
    (a : α) :
    setInd (e ∩ f) a = setInd e a * setInd f a := by
  rw [setInd_apply, setInd_apply, setInd_apply]
  by_cases he : a ∈ e <;> by_cases hf : a ∈ f <;> simp [he, hf, Set.mem_inter_iff]

/-- The weighted event count `Z a = Σᵢ wᵢ 1_{Eᵢ}(a)`: how much intervention
weight outcome `a` receives from the family `E` with weights `w`. -/
noncomputable def eventCount (E : ι → Set α) [∀ i, DecidablePred (· ∈ E i)]
    (w : ι → ℝ) (a : α) : ℝ :=
  ∑ i, w i * setInd (E i) a

lemma eventCount_nonneg {E : ι → Set α} [∀ i, DecidablePred (· ∈ E i)] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (a : α) :
    0 ≤ eventCount E w a :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (setInd_nonneg _ _)

/-- At an outcome in `E i`, the weighted count is at least `w i`. -/
lemma le_eventCount {E : ι → Set α} [∀ i, DecidablePred (· ∈ E i)] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : ι) {a : α} (ha : a ∈ E i) : w i ≤ eventCount E w a := by
  have hterm : w i * setInd (E i) a = w i := by rw [setInd_of_mem ha, mul_one]
  calc w i = ∑ j ∈ {i}, w j * setInd (E j) a := by rw [Finset.sum_singleton, hterm]
    _ ≤ ∑ j, w j * setInd (E j) a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ ↦ mul_nonneg (hw j) (setInd_nonneg _ _))

/-! ### Overlap rows, reciprocal terms, and the two bounds -/

/-- The overlap row of index `i`: `rᵢ = Σⱼ wⱼ Pr(Eᵢ ∩ Eⱼ)`, the total weighted
overlap of event `i` with the whole family. -/
noncomputable def overlapRow (d : FinDist α) (E : ι → Set α)
    [∀ i, DecidablePred (· ∈ E i)]
    (w : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, w j * d.probEvent (E i ∩ E j)

lemma overlapRow_nonneg {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) : 0 ≤ overlapRow d E w i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (probEvent_nonneg _ _)

/-- The reciprocal term `E[1_{Eᵢ} / Z]`, with the convention `0⁻¹ = 0` at
outcomes where the weighted count vanishes. -/
noncomputable def recipExpect (d : FinDist α) (E : ι → Set α)
    [∀ i, DecidablePred (· ∈ E i)] (w : ι → ℝ) (i : ι) : ℝ :=
  d.expect ((E i).indicator fun a ↦ (eventCount E w a)⁻¹)

lemma recipExpect_nonneg {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (i : ι) : 0 ≤ recipExpect d E w i := by
  apply expect_nonneg
  intro a
  rw [Set.indicator_apply]
  split_ifs with ha
  · exact inv_nonneg.mpr (eventCount_nonneg hw a)
  · exact le_refl 0

/-- The reciprocal ledger bound `Σᵢ wᵢ pᵢ² / rᵢ`. Terms with `rᵢ = 0`
contribute `0` (division by zero in `ℝ`); this is consistent, because
`wᵢ > 0` and `rᵢ = 0` force `pᵢ = 0`. -/
noncomputable def reciprocalLedger (d : FinDist α) (E : ι → Set α)
    [∀ i, DecidablePred (· ∈ E i)]
    (w : ι → ℝ) : ℝ :=
  ∑ i, w i * (d.probEvent (E i)) ^ 2 / overlapRow d E w i

/-- The global second-moment bound `(Σᵢ wᵢ pᵢ)² / Σᵢ wᵢ rᵢ`: the single
number the static overlap inequality assigns to the whole family. -/
noncomputable def globalSecondMoment (d : FinDist α) (E : ι → Set α)
    [∀ i, DecidablePred (· ∈ E i)]
    (w : ι → ℝ) : ℝ :=
  (∑ i, w i * d.probEvent (E i)) ^ 2 / ∑ i, w i * overlapRow d E w i

/-! ### Sum identifications -/

lemma probEvent_eq_sum_setInd (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] :
    d.probEvent e = ∑ a, d.pmf a * setInd e a := by
  rw [probEvent_eq_sum_ite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [setInd_apply]
  split_ifs with ha <;> simp [ha]

lemma overlapRow_eq_sum {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)]
    {w : ι → ℝ} (i : ι) :
    overlapRow d E w i
      = ∑ a, d.pmf a * setInd (E i) a * eventCount E w a := by
  calc overlapRow d E w i
      = ∑ j, w j * ∑ a, d.pmf a * setInd (E i ∩ E j) a := by
        unfold overlapRow
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [probEvent_eq_sum_setInd]
    _ = ∑ a, ∑ j, w j * (d.pmf a * setInd (E i ∩ E j) a) := Finset.sum_comm
    _ = ∑ a, d.pmf a * setInd (E i) a * eventCount E w a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        show (∑ j, w j * (d.pmf a * setInd (E i ∩ E j) a))
          = d.pmf a * setInd (E i) a * ∑ j, w j * setInd (E j) a
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [setInd_inter]
        ring

lemma recipExpect_eq_sum {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)] {w : ι → ℝ} (i : ι) :
    recipExpect d E w i
      = ∑ a, d.pmf a * setInd (E i) a * (eventCount E w a)⁻¹ := by
  unfold recipExpect
  rw [expect_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Set.indicator_apply, setInd_apply]
  split_ifs with ha <;> simp [ha, smul_eq_mul]

/-! ### (a) The identity -/

/-- **(a) The reciprocal identity:** the probability that the weighted count is
positive is the weighted sum of the reciprocal terms. Terms with `pᵢ = 0` or
`wᵢ = 0` contribute zero; outcomes with `Z a = 0` contribute zero to every
reciprocal term by the convention `0⁻¹ = 0`. -/
theorem probEvent_eventCount_pos_eq_sum {d : FinDist α} {E : ι → Set α} {w : ι → ℝ}
    [∀ i, DecidablePred (· ∈ E i)]
    [DecidablePred (· ∈ {a | 0 < eventCount E w a})]
    (hw : ∀ i, 0 ≤ w i) :
    d.probEvent {a | 0 < eventCount E w a} = ∑ i, w i * recipExpect d E w i := by
  have hterm : ∀ a : α, (∑ i, w i * (d.pmf a * setInd (E i) a * (eventCount E w a)⁻¹))
      = d.pmf a * setInd {a | 0 < eventCount E w a} a := by
    intro a
    calc (∑ i, w i * (d.pmf a * setInd (E i) a * (eventCount E w a)⁻¹))
        = ∑ i, (d.pmf a * (eventCount E w a)⁻¹) * (w i * setInd (E i) a) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (d.pmf a * (eventCount E w a)⁻¹) * ∑ i, w i * setInd (E i) a :=
          Finset.mul_sum.symm
      _ = d.pmf a * setInd {a | 0 < eventCount E w a} a := by
          show (d.pmf a * (eventCount E w a)⁻¹) * eventCount E w a
            = d.pmf a * setInd {a | 0 < eventCount E w a} a
          by_cases hZ : eventCount E w a = 0
          · rw [hZ, setInd_apply]
            simp
          · have hpos : 0 < eventCount E w a :=
              lt_of_le_of_ne (eventCount_nonneg hw a) (Ne.symm hZ)
            rw [setInd_apply, if_pos (show a ∈ {a | 0 < eventCount E w a} from hpos),
              mul_one, mul_assoc, inv_mul_cancel₀ hZ, mul_one]
  rw [probEvent_eq_sum_setInd]
  simp_rw [recipExpect_eq_sum, Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (hterm a).symm

/-! ### Per-index Cauchy–Schwarz -/

/-- Per-index Cauchy–Schwarz: `pᵢ² ≤ rᵢ · E[1_{Eᵢ} / Z]`.

The proof needs `wᵢ > 0`: at outcomes of `Eᵢ` the count `Z` is then at least
`wᵢ`, hence positive, so `Z · Z⁻¹ = 1` there and the pointwise estimate
`(pmf · 1_{Eᵢ})² ≤ (pmf · 1_{Eᵢ} · Z) · (pmf · 1_{Eᵢ} · Z⁻¹)` holds. -/
lemma prob_sq_le_overlapRow_mul_recipExpect {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {i : ι} (hwi : 0 < w i) :
    (d.probEvent (E i)) ^ 2 ≤ overlapRow d E w i * recipExpect d E w i := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a ↦ d.pmf a * setInd (E i) a)
    (f := fun a ↦ d.pmf a * setInd (E i) a * eventCount E w a)
    (g := fun a ↦ d.pmf a * setInd (E i) a * (eventCount E w a)⁻¹)
    (fun a _ ↦ mul_nonneg (mul_nonneg (d.nonneg a) (setInd_nonneg _ _))
      (eventCount_nonneg hw a))
    (fun a _ ↦ mul_nonneg (mul_nonneg (d.nonneg a) (setInd_nonneg _ _))
      (inv_nonneg.mpr (eventCount_nonneg hw a)))
    (fun a _ ↦ by
      show (d.pmf a * setInd (E i) a) ^ 2
        ≤ (d.pmf a * setInd (E i) a * eventCount E w a)
          * (d.pmf a * setInd (E i) a * (eventCount E w a)⁻¹)
      by_cases ha : a ∈ E i
      · have hZ : eventCount E w a ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le hwi (le_eventCount hw i ha))
        have h1 : (d.pmf a * setInd (E i) a * eventCount E w a)
            * (d.pmf a * setInd (E i) a * (eventCount E w a)⁻¹) = (d.pmf a) ^ 2 := by
          rw [setInd_of_mem ha]
          have e : (d.pmf a * 1 * eventCount E w a)
              * (d.pmf a * 1 * (eventCount E w a)⁻¹)
              = (d.pmf a) ^ 2 * (eventCount E w a * (eventCount E w a)⁻¹) := by ring
          rw [e, mul_inv_cancel₀ hZ, mul_one]
        rw [h1, setInd_of_mem ha]
        simp
      · rw [setInd_of_notMem ha]
        simp)
  rwa [← probEvent_eq_sum_setInd, ← overlapRow_eq_sum, ← recipExpect_eq_sum] at h

/-- One ledger term is dominated by the corresponding identity term:
`wᵢ pᵢ² / rᵢ ≤ wᵢ E[1_{Eᵢ} / Z]`. The cases `wᵢ = 0` (both sides `0`) and
`rᵢ = 0` (which forces `pᵢ = 0`, so the guarded quotient is `0`) are handled
explicitly. -/
lemma reciprocalLedger_term_le {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    w i * (d.probEvent (E i)) ^ 2 / overlapRow d E w i
      ≤ w i * recipExpect d E w i := by
  by_cases hwi : w i = 0
  · simp [hwi]
  · have hwi' : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
    by_cases hr : overlapRow d E w i = 0
    · have hp : d.probEvent (E i) = 0 := by
        have h2 := prob_sq_le_overlapRow_mul_recipExpect hw hwi'
        rw [hr, zero_mul] at h2
        have h3 : (d.probEvent (E i)) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
        exact (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h3
      have hq : 0 ≤ w i * recipExpect d E w i :=
        mul_nonneg (hw i) (recipExpect_nonneg hw i)
      simpa [hp, hr] using hq
    · have hr' : 0 < overlapRow d E w i :=
        lt_of_le_of_ne (overlapRow_nonneg hw i) (Ne.symm hr)
      have hcs := prob_sq_le_overlapRow_mul_recipExpect hw hwi'
      have hdiv : (d.probEvent (E i)) ^ 2 / overlapRow d E w i
          ≤ recipExpect d E w i := by
        rw [div_le_iff₀ hr']
        exact le_trans hcs (le_of_eq (mul_comm _ _))
      exact mul_le_mul_of_nonneg_left hdiv (hw i)

/-! ### (b) The reciprocal-ledger bound -/

/-- **(b) The reciprocal-ledger bound.** `Pr(Z > 0) ≥ Σᵢ wᵢ pᵢ² / rᵢ`:
sum the per-index estimate `reciprocalLedger_term_le` and rewrite the total
with the identity (a). -/
theorem reciprocalLedger_le_probEvent_eventCount_pos {d : FinDist α} {E : ι → Set α}
    {w : ι → ℝ} [∀ i, DecidablePred (· ∈ E i)]
    [DecidablePred (· ∈ {a | 0 < eventCount E w a})]
    (hw : ∀ i, 0 ≤ w i) :
    reciprocalLedger d E w ≤ d.probEvent {a | 0 < eventCount E w a} := by
  rw [probEvent_eventCount_pos_eq_sum hw]
  unfold reciprocalLedger
  exact Finset.sum_le_sum fun i _ ↦ reciprocalLedger_term_le hw i

/-! ### (c) Domination over the global second-moment bound -/

/-- **(c) Domination.** The reciprocal ledger always dominates the global
second-moment bound `globalSecondMoment` built from the static inequality.

Proof: Titu's lemma (`Finset.sq_sum_div_le_sum_sq_div`) applied on the support
`{i | 0 < wᵢ, 0 < rᵢ}` to the pairs `(wᵢpᵢ, wᵢrᵢ)`, using
`(wᵢpᵢ)² / (wᵢrᵢ) = wᵢpᵢ² / rᵢ`. Off the support every term vanishes: if
`rᵢ = 0` and `wᵢ > 0` then `pᵢ = 0` by per-index Cauchy–Schwarz. If the total
row mass `Σᵢ wᵢrᵢ` is `0`, the global bound is `0` and domination is
nonnegativity of the ledger. -/
theorem globalSecondMoment_le_reciprocalLedger {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    globalSecondMoment d E w ≤ reciprocalLedger d E w := by
  have hmem : ∀ i, i ∈ Finset.univ.filter (fun i ↦ 0 < w i ∧ 0 < overlapRow d E w i)
      ↔ 0 < w i ∧ 0 < overlapRow d E w i := fun i ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnotS : ∀ i, i ∉ Finset.univ.filter (fun i ↦ 0 < w i ∧ 0 < overlapRow d E w i)
      → w i = 0 ∨ overlapRow d E w i = 0 := by
    intro i hi
    have hni : ¬ (0 < w i ∧ 0 < overlapRow d E w i) := fun h ↦ hi ((hmem i).mpr h)
    by_cases hwi : w i = 0
    · exact Or.inl hwi
    · have hwi' : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
      have hr : ¬ 0 < overlapRow d E w i := fun hr ↦ hni ⟨hwi', hr⟩
      exact Or.inr (le_antisymm (le_of_not_gt hr) (overlapRow_nonneg hw i))
  have hterm0 : ∀ i, w i = 0 ∨ overlapRow d E w i = 0 →
      w i * (d.probEvent (E i)) ^ 2 / overlapRow d E w i = 0
        ∧ w i * d.probEvent (E i) = 0 := by
    intro i hi
    rcases hi with h | h
    · simp [h]
    · by_cases hwi : w i = 0
      · simp [hwi]
      · have hwi' : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
        have h2 := prob_sq_le_overlapRow_mul_recipExpect hw hwi'
        rw [h, zero_mul] at h2
        have h3 : (d.probEvent (E i)) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
        have hp : d.probEvent (E i) = 0 :=
          (pow_eq_zero_iff (show (2 : ℕ) ≠ 0 by norm_num)).mp h3
        simp [hp, h]
  have hledger : reciprocalLedger d E w
      = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < w i ∧ 0 < overlapRow d E w i),
        (w i * d.probEvent (E i)) ^ 2 / (w i * overlapRow d E w i) := by
    have h1 : reciprocalLedger d E w
        = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < w i ∧ 0 < overlapRow d E w i),
          w i * (d.probEvent (E i)) ^ 2 / overlapRow d E w i := by
      unfold reciprocalLedger
      exact (Finset.sum_subset (Finset.filter_subset _ _)
        (fun i _ hi ↦ (hterm0 i (hnotS i hi)).1)).symm
    rw [h1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hwi : w i ≠ 0 := ne_of_gt ((hmem i).mp hi).1
    have hr : overlapRow d E w i ≠ 0 := ne_of_gt ((hmem i).mp hi).2
    field_simp
    ring
  have hnum : (∑ i, w i * d.probEvent (E i))
      = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < w i ∧ 0 < overlapRow d E w i),
        w i * d.probEvent (E i) :=
    (Finset.sum_subset (Finset.filter_subset _ _)
      (fun i _ hi ↦ (hterm0 i (hnotS i hi)).2)).symm
  have hden : (∑ i, w i * overlapRow d E w i)
      = ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < w i ∧ 0 < overlapRow d E w i),
        w i * overlapRow d E w i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi ↦ ?_)).symm
    rcases hnotS i hi with h | h <;> simp [h]
  by_cases hD : ∑ i, w i * overlapRow d E w i = 0
  · have hnn : 0 ≤ reciprocalLedger d E w := by
      unfold reciprocalLedger
      exact Finset.sum_nonneg fun i _ ↦
        div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (overlapRow_nonneg hw i)
    unfold globalSecondMoment
    rw [hD, div_zero]
    exact hnn
  · have htitu := Finset.sq_sum_div_le_sum_sq_div
      (Finset.univ.filter (fun i ↦ 0 < w i ∧ 0 < overlapRow d E w i))
      (fun i ↦ w i * d.probEvent (E i))
      (g := fun i ↦ w i * overlapRow d E w i)
      (fun i hi ↦ mul_pos ((hmem i).mp hi).1 ((hmem i).mp hi).2)
    rw [← hnum, ← hden] at htitu
    rw [hledger]
    unfold globalSecondMoment
    exact htitu

/-! ### Consuming the static certificate, and the assembled chain -/

/-- The ledger's row mass is the static inequality's double sum. -/
lemma sum_weighted_overlapRow (d : FinDist α) (E : ι → Set α)
    [∀ i, DecidablePred (· ∈ E i)]
    (w : ι → ℝ) :
    ∑ i, w i * overlapRow d E w i
      = ∑ i, ∑ j, w i * w j * d.probEvent (E i ∩ E j) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold overlapRow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Consuming the **static restricted-overlap certificate** — the division-free
second-moment inequality of `MathEconLib.Probability.FinDist.OverlapCertificate`
(Chung–Erdős / second moment, classical), in its division form
`FinDist.sq_sum_mul_probEvent_div_le` at the full index set and `U = ⋃ᵢ Eᵢ`:
the global second-moment bound is a lower bound for coverage. The static
theorem needs no sign condition on the weights and no positivity hypothesis:
a zero overlap forces a zero first moment. -/
theorem globalSecondMoment_le_probEvent_iUnion_of_static {d : FinDist α} {E : ι → Set α}
    [∀ i, DecidablePred (· ∈ E i)]
    [DecidablePred (· ∈ ⋃ i, E i)] {w : ι → ℝ} :
    globalSecondMoment d E w ≤ d.probEvent (⋃ i, E i) := by
  have h := d.sq_sum_mul_probEvent_div_le Finset.univ E (⋃ i, E i)
    (fun i _ ↦ Set.subset_iUnion E i) w
  rw [← sum_weighted_overlapRow] at h
  unfold globalSecondMoment
  exact h

/-- The full chain, static-free: global bound `≤` reciprocal ledger `≤`
coverage probability, for nonnegative weights. -/
theorem globalSecondMoment_le_probEvent_eventCount_pos {d : FinDist α} {E : ι → Set α}
    {w : ι → ℝ} [∀ i, DecidablePred (· ∈ E i)]
    [DecidablePred (· ∈ {a | 0 < eventCount E w a})]
    (hw : ∀ i, 0 ≤ w i) :
    globalSecondMoment d E w ≤ d.probEvent {a | 0 < eventCount E w a} :=
  le_trans (globalSecondMoment_le_reciprocalLedger hw)
    (reciprocalLedger_le_probEvent_eventCount_pos hw)

/-! ### Client: program coverage (imperfect targeting) -/

/-- **Client — coverage / imperfect targeting.** A population is covered by
programs `Eᵢ` (household `a` is reached by program `i` iff `a ∈ Eᵢ`). With unit
weights, the ledger bound (b) gives the coverage lower bound
`Pr(⋃ᵢ Eᵢ) ≥ Σᵢ pᵢ² / Σⱼ Pr(Eᵢ ∩ Eⱼ)`: each program contributes its squared
reach divided by its total overlap row. Proved through the ledger, not
through the global bound. -/
theorem probEvent_iUnion_ge_sum_sq_div_overlap (d : FinDist α) (E : ι → Set α)
    [∀ i, DecidablePred (· ∈ E i)]
    [DecidablePred (· ∈ ⋃ i, E i)]
    [DecidablePred (· ∈ {a | 0 < eventCount E (fun _ ↦ (1 : ℝ)) a})] :
    ∑ i, (d.probEvent (E i)) ^ 2 / (∑ j, d.probEvent (E i ∩ E j))
      ≤ d.probEvent (⋃ i, E i) := by
  have hset : {a | 0 < eventCount E (fun _ ↦ (1 : ℝ)) a} = ⋃ i, E i := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    have hZ : eventCount E (fun _ ↦ (1 : ℝ)) a = ∑ i, setInd (E i) a := by
      unfold eventCount
      exact Finset.sum_congr rfl fun i _ ↦ one_mul _
    rw [hZ]
    constructor
    · intro h
      obtain ⟨i, -, hi⟩ :=
        (Finset.sum_pos_iff_of_nonneg (fun i _ ↦ setInd_nonneg _ _)).mp h
      refine ⟨i, ?_⟩
      by_contra hni
      rw [setInd_of_notMem hni] at hi
      exact (lt_irrefl (0 : ℝ) hi).elim
    · rintro ⟨i, hi⟩
      refine lt_of_lt_of_le ?_
        (Finset.single_le_sum (fun j _ ↦ setInd_nonneg _ _) (Finset.mem_univ i))
      rw [setInd_of_mem hi]
      norm_num
  have hb := reciprocalLedger_le_probEvent_eventCount_pos (d := d) (E := E)
    (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ le_refl (1 : ℝ))
  have hledger1 : reciprocalLedger d E (fun _ ↦ (1 : ℝ))
      = ∑ i, (d.probEvent (E i)) ^ 2 / (∑ j, d.probEvent (E i ∩ E j)) := by
    unfold reciprocalLedger overlapRow
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    show (1 : ℝ) * (d.probEvent (E i)) ^ 2
        / (∑ j, (1 : ℝ) * d.probEvent (E i ∩ E j))
      = (d.probEvent (E i)) ^ 2 / (∑ j, d.probEvent (E i ∩ E j))
    rw [one_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ one_mul _
  rw [← probEvent_congr (d := d) (s := {a | 0 < eventCount E (fun _ ↦ (1 : ℝ)) a})
    (t := ⋃ i, E i) (fun x ↦ by rw [hset])]
  rwa [hledger1] at hb

/-! ### (d) Strictness witness: two clusters -/

/-- The witness distribution: uniform on two outcomes. -/
noncomputable def witnessDist : FinDist (Fin 2) := FinDist.uniform

/-- The witness events: two copies of `{0}` (one cluster counted twice) and
one copy of `{1}` (a disjoint second cluster). -/
def witnessEvents : Fin 3 → Set (Fin 2) := ![{0}, {0}, {1}]

/-- The witness weights: all ones. -/
def witnessWeights : Fin 3 → ℝ := fun _ ↦ 1

open Classical in
/-- The ledger is exact on the witness: it evaluates to `1`. -/
theorem twoCluster_reciprocalLedger :
    reciprocalLedger witnessDist witnessEvents witnessWeights = 1 := by
  have h01 : ({0} ∩ {1} : Set (Fin 2)) = ∅ := by
    rw [Set.singleton_inter_eq_empty]
    simp
  have h10 : ({1} ∩ {0} : Set (Fin 2)) = ∅ := by
    rw [Set.inter_comm]
    exact h01
  simp [reciprocalLedger, overlapRow, witnessDist, witnessEvents, witnessWeights,
    Fin.sum_univ_three, Fin.sum_univ_two, probEvent_eq_sum_ite, h01, h10]
  norm_num

open Classical in
/-- The global bound on the witness: it evaluates to `9 / 10`. -/
theorem twoCluster_globalSecondMoment :
    globalSecondMoment witnessDist witnessEvents witnessWeights = 9 / 10 := by
  have h01 : ({0} ∩ {1} : Set (Fin 2)) = ∅ := by
    rw [Set.singleton_inter_eq_empty]
    simp
  have h10 : ({1} ∩ {0} : Set (Fin 2)) = ∅ := by
    rw [Set.inter_comm]
    exact h01
  simp [globalSecondMoment, overlapRow, witnessDist, witnessEvents, witnessWeights,
    Fin.sum_univ_three, Fin.sum_univ_two, probEvent_eq_sum_ite, h01, h10]
  norm_num

open Classical in
/-- **(d) Strictness.** On the two-cluster witness the reciprocal ledger
(`= 1`) is strictly larger than the global second-moment bound (`= 9 / 10`):
duplicated events in one cluster inflate every global row, while the ledger
charges each event only its own row. All values are exact rationals,
checked by `norm_num`. -/
theorem twoCluster_globalSecondMoment_lt_reciprocalLedger :
    globalSecondMoment witnessDist witnessEvents witnessWeights
      < reciprocalLedger witnessDist witnessEvents witnessWeights := by
  rw [twoCluster_globalSecondMoment, twoCluster_reciprocalLedger]
  norm_num

/-! ### Dropped-premise control: signed weights -/

open Classical in
/-- **Control — nonnegativity of the weights is load-bearing.** With a single
signed weight `w₀ = -1` on the certain event over `Fin 2`, the count is
`Z ≡ -1`, so `Pr(Z > 0) = 0`; but the identity's right side is `1` and the
ledger is `1` as well, so both the identity (a) and the bound (b) fail.

The step that breaks is the pointwise identity `Z · Z⁻¹ = 1_{Z > 0}`: at
`Z = -1` the left side is `1`, not `0`. (Per-index Cauchy–Schwarz also breaks:
it needs `rᵢ ≥ 0`.) -/
theorem signedWeights_counterexample :
    (FinDist.uniform : FinDist (Fin 2)).probEvent
        {a | 0 < eventCount (fun _ ↦ Set.univ) (fun _ ↦ (-1 : ℝ)) a} = 0
      ∧ reciprocalLedger (FinDist.uniform : FinDist (Fin 2))
          (fun _ ↦ Set.univ) (fun _ ↦ (-1 : ℝ)) = 1
      ∧ ∑ i, (fun _ ↦ (-1 : ℝ)) i
          * recipExpect (FinDist.uniform : FinDist (Fin 2))
            (fun _ ↦ Set.univ) (fun _ ↦ (-1 : ℝ)) i = 1 := by
  have hZ : ∀ a : Fin 2,
      eventCount (fun _ ↦ Set.univ) (fun _ ↦ (-1 : ℝ)) a = -1 := by
    intro a
    simp [eventCount, setInd, Fin.sum_univ_one]
  refine ⟨?_, ?_, ?_⟩
  · have hempty : {a : Fin 2 | 0 < eventCount (fun _ ↦ Set.univ)
        (fun _ ↦ (-1 : ℝ)) a} = ∅ := by
      ext a
      simp [hZ]
    rw [hempty]
    simp [probEvent_eq_sum_ite]
  · simp [reciprocalLedger, overlapRow, Fin.sum_univ_one, Fin.sum_univ_two,
      probEvent_eq_sum_ite]
    norm_num
  · simp [recipExpect, expect_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two, hZ]
    norm_num

end FinDist

end MathEconLib.Probability
