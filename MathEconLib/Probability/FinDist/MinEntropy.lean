/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Map
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Min-entropy of a finite distribution

The source API of anthropics/crypto-notes notes 000197/000198 (CC0-1.0):
a *source* is a distribution in which no outcome occurs with probability
above `2^{-k}`, and `k` is its min-entropy — the worst-case, single-guess
measure of randomness, as opposed to an average-case (Shannon) one.
Extractors in those notes are deterministic functions whose output is
close to uniform on every such source; this file builds the
MathEconLib side of that interface: the max-probability functional, the
min-entropy it induces, and the elementary bounds an extractor-style
statement would quantify over.

## Main definitions

* `FinDist.maxProb`: the largest probability mass of `d` — the success
  probability of the best single guess at a sample from `d`.
* `FinDist.minEntropy`: `-log (maxProb d)`, in nats.
* `FinDist.HasMinEntropy`: the note's source predicate, in bits:
  every outcome has mass at most `2^{-k}`.

## Main statements

* `FinDist.pmf_le_maxProb`, `FinDist.maxProb_pos`, `FinDist.maxProb_le_one`:
  the max-probability bounds, with the bound attained at a mode.
* `FinDist.hasMinEntropy_iff_maxProb`, `FinDist.hasMinEntropy_iff_minEntropy`:
  the source predicate in max-probability and in min-entropy form.
* `FinDist.maxProb_map`: a deterministic function cannot decrease the
  max probability (mass only merges), so `FinDist.minEntropy_map_le`:
  it cannot increase min-entropy either. The inequality is one-way —
  a constant map sends any source to a point mass.
* `FinDist.inv_card_support_le_maxProb`: the support bound
  `1 / |supp d| ≤ maxProb d`.
* Boundary values: `FinDist.maxProb_pure`, `FinDist.minEntropy_pure`
  (a point mass has min-entropy `0`) and `FinDist.maxProb_uniform`
  (the flat distribution on `α` has max probability `1 / |α|`).
-/

@[expose] public section

open Finset

namespace MathEconLib.Probability

namespace FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The largest probability mass of `d`: the success probability of the
best single guess at a sample from `d`. Defined as the maximum of the
(finite, nonempty) image of the pmf. -/
noncomputable def maxProb (d : FinDist α) : ℝ :=
  (Finset.univ.image d.pmf).max'
    (by
      obtain ⟨a, ha⟩ := d.exists_pmf_pos
      exact ⟨d.pmf a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)

/-- Every probability is at most the max probability. -/
lemma pmf_le_maxProb (d : FinDist α) (a : α) : d.pmf a ≤ d.maxProb :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

/-- The max probability is attained: some outcome — a mode — carries it. -/
lemma exists_isMode_maxProb (d : FinDist α) :
    ∃ a, d.IsMode a ∧ d.pmf a = d.maxProb := by
  obtain ⟨x, -, hmax⟩ := Finset.exists_max_image Finset.univ d.pmf
    (by
      obtain ⟨a, ha⟩ := d.exists_pmf_pos
      exact ⟨a, Finset.mem_univ a⟩)
  refine ⟨x, fun b ↦ hmax b (Finset.mem_univ b), le_antisymm (d.pmf_le_maxProb x) ?_⟩
  apply Finset.max'_le
  intro y hy
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
  exact hmax b (Finset.mem_univ b)

/-- The max probability is positive: some outcome has positive mass,
and the maximum is at least that mass. -/
lemma maxProb_pos (d : FinDist α) : 0 < d.maxProb := by
  obtain ⟨a, ha⟩ := d.exists_pmf_pos
  exact ha.trans_le (d.pmf_le_maxProb a)

/-- The max probability is at most one. -/
lemma maxProb_le_one (d : FinDist α) : d.maxProb ≤ 1 := by
  obtain ⟨a, -, ha⟩ := d.exists_isMode_maxProb
  rw [← ha]
  exact d.pmf_le_one a

/-- The min-entropy of `d`, in nats: `-log (maxProb d)`. Zero for a
point mass, `log |α|` for the flat distribution on `α`, and the
worst-case companion to any average-case entropy in the FinDist lane. -/
noncomputable def minEntropy (d : FinDist α) : ℝ :=
  -Real.log d.maxProb

/-- Min-entropy is nonnegative. -/
lemma minEntropy_nonneg (d : FinDist α) : 0 ≤ d.minEntropy :=
  neg_nonneg.mpr (Real.log_nonpos d.maxProb_pos.le d.maxProb_le_one)

/-- The source predicate of notes 000197/000198, in bits: no outcome
of `d` occurs with probability above `2^{-k}`. -/
def HasMinEntropy (d : FinDist α) (k : ℝ) : Prop :=
  ∀ a, d.pmf a ≤ (2 : ℝ) ^ (-k)

/-- The source predicate is a bound on the max probability. -/
lemma hasMinEntropy_iff_maxProb (d : FinDist α) (k : ℝ) :
    d.HasMinEntropy k ↔ d.maxProb ≤ (2 : ℝ) ^ (-k) := by
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := d.exists_isMode_maxProb
    rw [← ha]
    exact h a
  · intro h a
    exact (d.pmf_le_maxProb a).trans h

/-- The source predicate in min-entropy form: `d` is a `k`-source
(in bits) iff `k * log 2 ≤ minEntropy d` (in nats). -/
lemma hasMinEntropy_iff_minEntropy (d : FinDist α) (k : ℝ) :
    d.HasMinEntropy k ↔ k * Real.log 2 ≤ d.minEntropy := by
  rw [hasMinEntropy_iff_maxProb, minEntropy]
  constructor
  · intro h
    have hlog := Real.log_le_log d.maxProb_pos h
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    linarith
  · intro h
    have hlog : Real.log d.maxProb ≤ -k * Real.log 2 := by linarith
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hrw : (2 : ℝ) ^ (-k) = Real.exp (-k * Real.log 2) := by
      rw [Real.rpow_def_of_pos h2,
        show Real.log 2 * (-k) = -k * Real.log 2 from mul_comm _ _]
    rw [hrw]
    calc d.maxProb = Real.exp (Real.log d.maxProb) :=
          (Real.exp_log d.maxProb_pos).symm
      _ ≤ Real.exp (-k * Real.log 2) := Real.exp_le_exp.mpr hlog

/-- **Pushforward bound.** A deterministic function cannot decrease the
max probability: the fiber over the image of a mode carries at least
the mode's mass. Equivalently, deterministic processing cannot create
min-entropy — the direction every extractor statement must respect
(an extractor's output bound is a bound *below* this ceiling only
through closeness to uniform, never through the map alone). -/
lemma maxProb_le_maxProb_map [DecidableEq β] (d : FinDist α) (f : α → β) :
    d.maxProb ≤ (d.map f).maxProb := by
  obtain ⟨a, -, ha⟩ := d.exists_isMode_maxProb
  calc d.maxProb = d.pmf a := ha.symm
    _ ≤ (d.map f).pmf (f a) := by
        simp only [pmf_eq_coe, map_apply]
        exact Finset.single_le_sum (fun b _ ↦ d.nonneg b)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
    _ ≤ (d.map f).maxProb := (d.map f).pmf_le_maxProb (f a)

/-- Min-entropy does not increase under a deterministic function. -/
lemma minEntropy_map_le [DecidableEq β] (d : FinDist α) (f : α → β) :
    (d.map f).minEntropy ≤ d.minEntropy := by
  have h := d.maxProb_le_maxProb_map f
  have hlog : Real.log d.maxProb ≤ Real.log (d.map f).maxProb :=
    Real.log_le_log d.maxProb_pos h
  unfold minEntropy
  linarith

/-- The support bound: `1 / |supp d| ≤ maxProb d` — the total mass `1`
spread over the support cannot all lie below the maximum. In
min-entropy form: `minEntropy d ≤ log |supp d|`. -/
lemma inv_card_support_le_maxProb (d : FinDist α) :
    (d.support.card : ℝ)⁻¹ ≤ d.maxProb := by
  have hcard : (0 : ℝ) < d.support.card := by
    have hne : d.support.Nonempty := by
      obtain ⟨a, ha⟩ := d.exists_pmf_pos
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    exact_mod_cast Finset.card_pos.mpr hne
  rw [inv_eq_one_div, div_le_iff₀ hcard]
  calc (1 : ℝ) = ∑ a ∈ d.support, d.pmf a := d.sum_support_pmf.symm
    _ ≤ ∑ _a ∈ d.support, d.maxProb :=
        Finset.sum_le_sum fun a _ ↦ d.pmf_le_maxProb a
    _ = (d.support.card : ℝ) * d.maxProb := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = d.maxProb * (d.support.card : ℝ) := mul_comm _ _

/-- Boundary: a point mass has max probability `1`. -/
lemma maxProb_pure [DecidableEq α] (a : α) : (FinDist.pure a).maxProb = 1 := by
  apply le_antisymm (FinDist.pure a).maxProb_le_one
  have h := (FinDist.pure a).pmf_le_maxProb a
  rwa [pure_pmf, if_pos rfl] at h

/-- Boundary: a point mass has min-entropy `0` — it is a `k`-source
only for `k ≤ 0`. -/
lemma minEntropy_pure [DecidableEq α] (a : α) : (FinDist.pure a).minEntropy = 0 := by
  rw [minEntropy, maxProb_pure, Real.log_one, neg_zero]

/-- Boundary: the flat distribution is the extremal source — its max
probability is exactly the reciprocal of the number of outcomes. -/
lemma maxProb_uniform [Nonempty α] :
    (FinDist.uniform (α := α)).maxProb = (Fintype.card α : ℝ)⁻¹ := by
  apply le_antisymm
  · obtain ⟨a, -, ha⟩ := (FinDist.uniform (α := α)).exists_isMode_maxProb
    rw [← ha, uniform_pmf]
  · have h := (FinDist.uniform (α := α)).pmf_le_maxProb (Classical.arbitrary α)
    rwa [uniform_pmf] at h

end FinDist

end MathEconLib.Probability
