/-
Copyright (c) 2026 Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import MathEconLib.Statistics.RandomizationTest
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Inference with few clusters by changing signs

A study has a handful of clusters, such as states, schools, or villages, and one estimate
`x j` of the same effect `θ` from each cluster `j`. The estimates may have very different and
unknown precision, so a standard error computed from a few clusters is unreliable.

Suppose that changing the signs of any of the errors `x j - θ` does not change their joint law.
This holds if the estimates are independent across clusters and each is distributed symmetrically
around `θ`. Independence is not necessary: the errors may also share a random magnitude. Symmetry
of each estimate alone is not enough.

A candidate value `t` can be tested by comparing `|∑ j, (x j - t)|` with its value after every
change of signs, and the values that are not rejected form a confidence region. It covers `θ` with
probability at least `1 - α` in finite samples and needs neither a variance estimate nor many
clusters.

The region is informative only when the number of clusters `q` is large enough for the level. The
p-value is never below `2 / 2 ^ q`. If `α < 2 / 2 ^ q`, the region is the whole line whatever the
data. If `2 / 2 ^ q ≤ α`, the region is contained in the closed interval from the smallest to the
largest estimate. With at least two clusters, it equals that interval if also `α < 4 / 2 ^ q`. At
the 5% level, five clusters or fewer are never enough for this test, and with six the region is
exactly the closed range of the estimates.

The p-value has a simple form. For a candidate below the mean of the estimates, it is twice the
share of subsets of clusters, including the empty one, whose errors have a sum of at most zero. A
nonempty subset counts exactly when its average estimate is at most the candidate.

## Main definitions

* `pValue`: The share of sign changes with a statistic at least as large as the observed one.
* `region`: The values whose p-value exceeds `α`.

## Main statements

* `smulInvariantMeasure_pi`: Independent symmetric errors have a sign-invariant joint law.
* `measure_notMem_region_le`: The region misses `θ` with probability at most `α` whenever the
  joint law of the errors is sign-invariant.
* `measure_notMem_region_le_add`: The bound `α + δ` when no event is more likely under the joint law
  of the errors than under some sign-invariant law by more than `δ`.
* `measure_pi_notMem_region_le`: The same for independent estimates symmetric around `θ`.
* `region_eq_univ`, `region_subset_Icc`, and `region_eq_Icc`: The cases described above.
* `pValue_eq_of_sum_pos`, `pValue_eq_of_sum_neg`, and `pValue_eq_one`: The p-value in terms of sums
  over subsets of clusters, for a candidate below, above, and at the mean of the estimates.

## References

These are finite-sample results. The paper below shows that sign changes remain
asymptotically valid when the cluster estimates are only approximately symmetric, for example
asymptotically normal, as the clusters grow and their number stays fixed. That result is not
formalized here.

* Ivan A. Canay, Joseph P. Romano, and Azeem M. Shaikh (2017), "Randomization Tests Under an
  Approximate Symmetry Assumption", *Econometrica* 85(3), 1013-1030.
  [DOI: 10.3982/ECTA13081](https://doi.org/10.3982/ECTA13081).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathEconLib.Examples.Econometrics.SignChangeInference

variable {I : Type*} [Fintype I]

/-- The absolute sum of the errors. -/
def stat (e : I → ℝ) : ℝ := |∑ j, e j|

/-- The share of sign changes of `x j - t` whose absolute sum is at least the observed one. -/
def pValue (x : I → ℝ) (t : ℝ) : ℝ :=
  Nat.card {g : I → ℤˣ // stat (fun j ↦ x j - t) ≤ stat (g • fun j ↦ x j - t)} /
    2 ^ Fintype.card I

/-- The values that the sign-change test does not reject at level `α`. -/
def region (α : ℝ) (x : I → ℝ) : Set ℝ := {t | α < pValue x t}

/-! ### Coverage -/

omit [Fintype I] in
private theorem measurable_smul_apply (g : I → ℤˣ) (j : I) :
    Measurable fun e : I → ℝ ↦ (g • e) j := by
  simp only [Pi.smul_apply', Units.smul_def, zsmul_eq_mul]
  fun_prop

instance : MeasurableConstSMul (I → ℤˣ) (I → ℝ) :=
  ⟨fun g ↦ measurable_pi_iff.mpr (measurable_smul_apply g)⟩

omit [Fintype I] in
private theorem card_signs [Finite I] : Nat.card (I → ℤˣ) = 2 ^ Nat.card I := by
  simp [Nat.card_fun, Nat.card_eq_fintype_card]

/-- If each error has a law that is symmetric around zero and the errors are independent, their
joint law does not change with their signs. The laws may differ across clusters. -/
theorem smulInvariantMeasure_pi (ν : I → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (hν : ∀ j, (ν j).map (fun e ↦ -e) = ν j) :
    SMulInvariantMeasure (I → ℤˣ) (I → ℝ) (Measure.pi ν) := by
  refine ⟨fun g s hs ↦ ?_⟩
  have h : MeasurePreserving (fun e : I → ℝ ↦ g • e) (Measure.pi ν) (Measure.pi ν) := by
    refine measurePreserving_pi ν ν (f := fun j e ↦ g j • e) fun j ↦ ?_
    rcases Int.units_eq_one_or (g j) with hj | hj
    · simpa [hj, Function.id_def] using MeasurePreserving.id (ν j)
    · simpa [hj, Units.smul_def] using ⟨measurable_neg, hν j⟩
  exact h.measure_preimage hs.nullMeasurableSet

/-- If no event is more likely under the law of the errors `x j - θ` than under some sign-invariant
law by more than `δ`, the region misses `θ` with probability at most `α + δ`. -/
theorem measure_notMem_region_le_add (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] (θ : ℝ)
    (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν] [SMulInvariantMeasure (I → ℤˣ) (I → ℝ) ν]
    {α δ : ℝ} (hα : 0 ≤ α)
    (h : ∀ A, MeasurableSet A → (μ.map fun x j ↦ x j - θ).real A ≤ ν.real A + δ) :
    μ.real {x | θ ∉ region α x} ≤ α + δ := by
  have hδ : 0 ≤ δ := by simpa using h ∅ .empty
  have hr : Measurable fun (x : I → ℝ) j ↦ x j - θ := by fun_prop
  have : IsProbabilityMeasure (μ.map fun x j ↦ x j - θ) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr ‹_›
  have key := (Measure.le_map_apply hr.aemeasurable _).trans
    (Statistics.measure_card_orbit_tail_le_add (G := I → ℤˣ) (μ.map fun x j ↦ x j - θ) ν
      (T := stat) (by unfold stat; fun_prop) (ENNReal.ofReal α) (δ := ENNReal.ofReal δ)
      fun A hA ↦ by
        rw [← ofReal_measureReal, ← ofReal_measureReal (μ := ν),
          ← ENNReal.ofReal_add measureReal_nonneg hδ]
        exact ENNReal.ofReal_le_ofReal (h A hA))
  rw [← ENNReal.ofReal_add hα hδ] at key
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg hα hδ) (le_of_eq_of_le (congrArg μ ?_) key)
  ext x
  simp only [region, mem_ofPred_eq, not_lt, pValue, mem_preimage]
  rw [div_le_iff₀ (by positivity), card_signs, Nat.card_eq_fintype_card (α := I),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hα,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  push_cast
  rfl

/-- The region misses `θ` with probability at most `α` under every law of the estimates for which
the errors `x j - θ` have a sign-invariant joint law. -/
theorem measure_notMem_region_le (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ] (θ : ℝ)
    [SMulInvariantMeasure (I → ℤˣ) (I → ℝ) (μ.map fun x j ↦ x j - θ)] {α : ℝ} (hα : 0 ≤ α) :
    μ.real {x | θ ∉ region α x} ≤ α := by
  have : IsProbabilityMeasure (μ.map fun x j ↦ x j - θ) :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.aemeasurable (by fun_prop))).mpr ‹_›
  simpa using measure_notMem_region_le_add μ θ (μ.map fun x j ↦ x j - θ) hα (δ := 0) (by simp)

/-- Independent cluster estimates, each symmetric around `θ`: the region misses `θ` with
probability at most `α`. The laws may differ across clusters in any other way. -/
theorem measure_pi_notMem_region_le (ν : I → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (θ : ℝ)
    (hν : ∀ j, (ν j).map (fun y ↦ 2 * θ - y) = ν j) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi ν).real {x | θ ∉ region α x} ≤ α := by
  have hm (j : I) : Measurable fun y : ℝ ↦ y - θ := by fun_prop
  have (j : I) : IsProbabilityMeasure ((ν j).map fun y ↦ y - θ) :=
    (Measure.isProbabilityMeasure_map_iff (hm j).aemeasurable).mpr inferInstance
  have : SMulInvariantMeasure (I → ℤˣ) (I → ℝ) ((Measure.pi ν).map fun x j ↦ x j - θ) := by
    rw [Measure.pi_map_pi fun j ↦ (hm j).aemeasurable]
    refine smulInvariantMeasure_pi _ fun j ↦ ?_
    conv_rhs => rw [← hν j]
    rw [Measure.map_map measurable_neg (hm j), Measure.map_map (hm j) (by fun_prop)]
    congr 1
    ext y
    simp only [Function.comp_apply]
    ring
  exact measure_notMem_region_le _ θ hα

/-! ### How many clusters are needed -/

/-- For positive errors, only the two uniform sign changes keep the absolute sum from falling. -/
private theorem eq_one_or_neg_one_of_forall_pos {e : I → ℝ} (he : ∀ j, 0 < e j) {g : I → ℤˣ}
    (hg : stat e ≤ stat (g • e)) : g = 1 ∨ g = -1 := by
  have key (s : I → ℤˣ) (hs : ∑ j, e j ≤ ∑ j, (s • e) j) : s = 1 := by
    have hle (j : I) : (s • e) j ≤ e j := by
      rcases Int.units_eq_one_or (s j) with h | h
      · simp [h]
      · simpa [h, Units.smul_def] using (neg_lt_self (he j)).le
    have heq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp
      ((Finset.sum_le_sum fun j _ ↦ hle j).antisymm hs)
    funext j
    refine (Int.units_eq_one_or (s j)).resolve_right fun h ↦ ?_
    have := heq j (Finset.mem_univ j)
    simp only [Pi.smul_apply', h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
      one_smul] at this
    linarith [he j]
  rw [stat, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ (he j).le), stat, le_abs] at hg
  refine hg.imp (key g) fun h ↦ neg_eq_iff_eq_neg.mp (key (-g) (h.trans_eq ?_))
  simp [Units.smul_def, Finset.sum_neg_distrib]

private theorem stat_neg (e : I → ℝ) : stat ((-1 : I → ℤˣ) • e) = stat e := by
  simp [stat, Units.smul_def, Finset.sum_neg_distrib]

/-- Leaving all signs alone and changing all of them never lower the statistic, so the p-value is
at least `2 / 2 ^ q` with `q` clusters. -/
theorem two_div_le_pValue [Nonempty I] (x : I → ℝ) (t : ℝ) :
    2 / 2 ^ Fintype.card I ≤ pValue x t := by
  classical
  have h : 2 ≤ Nat.card {g : I → ℤˣ //
      stat (fun j ↦ x j - t) ≤ stat (g • fun j ↦ x j - t)} := by
    have hne : (1 : I → ℤˣ) ≠ -1 := fun h ↦ by
      have := congrFun h (Classical.arbitrary I)
      simp at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_pair hne]
    refine Finset.card_le_card fun g hg ↦ ?_
    rcases Finset.mem_insert.mp hg with rfl | hg
    · simp
    · rw [Finset.mem_singleton.mp hg]
      simp [stat_neg]
  unfold pValue
  gcongr
  exact_mod_cast h

/-- With too few clusters for the level, no value is ever rejected. -/
theorem region_eq_univ [Nonempty I] {α : ℝ} (hα : α < 2 / 2 ^ Fintype.card I) (x : I → ℝ) :
    region α x = univ :=
  eq_univ_of_forall fun t ↦ hα.trans_le (two_div_le_pValue x t)

/-- If all estimates are on the same side of `t`, the p-value is the smallest possible one. -/
theorem pValue_eq_of_forall_pos [Nonempty I] {x : I → ℝ} {t : ℝ}
    (h : (∀ j, t < x j) ∨ ∀ j, x j < t) : pValue x t = 2 / 2 ^ Fintype.card I := by
  classical
  refine le_antisymm ?_ (two_div_le_pValue x t)
  suffices Nat.card {g : I → ℤˣ //
      stat (fun j ↦ x j - t) ≤ stat (g • fun j ↦ x j - t)} ≤ 2 by
    unfold pValue
    gcongr
    exact_mod_cast this
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Finset.card_le_card fun g hg ↦ ?_).trans (Finset.card_le_two (a := 1) (b := -1))
  rw [Finset.mem_insert, Finset.mem_singleton]
  have hg := (Finset.mem_filter.mp hg).2
  rcases h with h | h
  · exact eq_one_or_neg_one_of_forall_pos (fun j ↦ sub_pos.mpr (h j)) hg
  · refine eq_one_or_neg_one_of_forall_pos (e := fun j ↦ t - x j) (fun j ↦ sub_pos.mpr (h j)) ?_
    have he : (fun j ↦ t - x j) = (-1 : I → ℤˣ) • fun j ↦ x j - t := by
      ext j
      simp [Units.smul_def]
    rwa [he, stat_neg, smul_comm, stat_neg]

/-- With enough clusters for the level, the region is contained in the closed interval from the
smallest to the largest estimate. -/
theorem region_subset_Icc [Nonempty I] {α : ℝ} (hα : 2 / 2 ^ Fintype.card I ≤ α) (x : I → ℝ) :
    region α x ⊆ Icc (⨅ j, x j) (⨆ j, x j) := by
  intro t ht
  by_contra hn
  refine (hα.trans_lt ht).ne' (pValue_eq_of_forall_pos ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hn
  exact hn.imp (fun h j ↦ h.trans_le (ciInf_le (finite_range x).bddBelow j))
    fun h j ↦ (le_ciSup (finite_range x).bddAbove j).trans_lt h

/-- Changing one sign adds minus twice that error to the sum. -/
private theorem sum_update_neg_smul [DecidableEq I] (e : I → ℝ) (j : I) :
    ∑ i, (Function.update (1 : I → ℤˣ) j (-1) • e) i = ∑ i, e i - 2 * e j := by
  have h (i : I) : (Function.update (1 : I → ℤˣ) j (-1) • e) i =
      e i - if i = j then 2 * e j else 0 := by
    by_cases hi : i = j
    · subst hi
      simp [Units.smul_def]
      ring
    · simp [hi]
  simp [h, Finset.sum_sub_distrib]

/-- If `t` lies between two estimates, some change of a single sign does not lower the statistic
either. With at least two clusters, the p-value is therefore at least `4 / 2 ^ q`. -/
theorem four_div_le_pValue [Nontrivial I] {x : I → ℝ} {t : ℝ} (hle : ∃ j, x j ≤ t)
    (hge : ∃ j, t ≤ x j) : 4 / 2 ^ Fintype.card I ≤ pValue x t := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, stat (fun i ↦ x i - t) ≤
      stat (Function.update (1 : I → ℤˣ) j (-1) • fun i ↦ x i - t) := by
    simp only [stat, sum_update_neg_smul]
    rcases le_total 0 (∑ i, (x i - t)) with h | h
    · obtain ⟨j, hj⟩ := hle
      exact ⟨j, abs_le_abs_of_nonneg h (by linarith)⟩
    · obtain ⟨j, hj⟩ := hge
      exact ⟨j, abs_le_abs_of_nonpos h (by linarith)⟩
  obtain ⟨k, hk⟩ := exists_ne j
  set f : I → ℤˣ := Function.update 1 j (-1)
  have hfj : f j = -1 := by simp [f]
  have hfk : f k = 1 := by simp [f, hk]
  have hcard : ({1, -1, f, -f} : Finset (I → ℤˣ)).card = 4 := by
    have h₁ : (1 : I → ℤˣ) ≠ -1 := fun h ↦ by simpa using congrFun h j
    have h₂ : (1 : I → ℤˣ) ≠ f := fun h ↦ by simpa [hfj] using congrFun h j
    have h₃ : (1 : I → ℤˣ) ≠ -f := fun h ↦ by simpa [hfk] using congrFun h k
    have h₄ : (-1 : I → ℤˣ) ≠ f := fun h ↦ by simpa [hfk] using congrFun h k
    have h₅ : (-1 : I → ℤˣ) ≠ -f := fun h ↦ by simpa [hfj] using congrFun h j
    have h₆ : f ≠ -f := fun h ↦ by simpa [hfk] using congrFun h k
    simp [h₁, h₂, h₃, h₄, h₅, h₆]
  have h : 4 ≤ Nat.card {g : I → ℤˣ //
      stat (fun i ↦ x i - t) ≤ stat (g • fun i ↦ x i - t)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hcard]
    refine Finset.card_le_card fun g hg ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rw [Finset.mem_filter_univ]
    rcases hg with rfl | rfl | rfl | rfl
    · simp
    · rw [stat_neg]
    · exact hj
    · rwa [← neg_one_mul, mul_smul, stat_neg]
  unfold pValue
  gcongr
  exact_mod_cast h

/-- For levels from `2 / 2 ^ q` up to but not including `4 / 2 ^ q`, the region is exactly the
closed interval from the smallest to the largest estimate. -/
theorem region_eq_Icc [Nontrivial I] {α : ℝ} (hα : 2 / 2 ^ Fintype.card I ≤ α)
    (hα' : α < 4 / 2 ^ Fintype.card I) (x : I → ℝ) :
    region α x = Icc (⨅ j, x j) (⨆ j, x j) := by
  refine (region_subset_Icc hα x).antisymm fun t ht ↦ hα'.trans_le (four_div_le_pValue ?_ ?_)
  · obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := x)
    exact ⟨j, hj.trans_le ht.1⟩
  · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := x)
    exact ⟨j, ht.2.trans_eq hj.symm⟩

/-! ### The p-value from sums over subsets -/

/-- Changing the signs in `A` lowers the sum by twice the sum over `A`. -/
private theorem sum_ite_smul [DecidableEq I] (e : I → ℝ) (A : Finset I) :
    ∑ j, ((fun j ↦ if j ∈ A then (-1 : ℤˣ) else 1) • e) j = ∑ j, e j - 2 * ∑ j ∈ A, e j := by
  have h (j : I) : ((fun j ↦ if j ∈ A then (-1 : ℤˣ) else 1) • e) j =
      e j - 2 * if j ∈ A then e j else 0 := by
    by_cases hj : j ∈ A
    · simp [hj, Units.smul_def]
      ring
    · simp [hj]
  simp [h, Finset.sum_sub_distrib, ← Finset.mul_sum]

open Finset in
private theorem card_signs_eq {e : I → ℝ} (he : 0 < ∑ j, e j) :
    Nat.card {g : I → ℤˣ // stat e ≤ stat (g • e)} =
      2 * #{A : Finset I | ∑ j ∈ A, e j ≤ 0} := by
  classical
  let f : Finset I → I → ℤˣ := fun A j ↦ if j ∈ A then -1 else 1
  have hf : Function.Bijective f := by
    refine ⟨fun A B h ↦ ?_, fun g ↦ ⟨({j | g j = -1} : Finset I), ?_⟩⟩
    · ext j
      have := congrFun h j
      by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp_all [f]
    · funext j
      rcases Int.units_eq_one_or (g j) with h | h <;> simp [f, h]
  have hiff (A : Finset I) : stat e ≤ stat (f A • e) ↔
      ∑ j ∈ A, e j ≤ 0 ∨ ∑ j ∈ Aᶜ, e j ≤ 0 := by
    have hc := sum_add_sum_compl A e
    rw [stat, stat, sum_ite_smul, abs_of_pos he, le_abs]
    constructor <;> rintro (h | h)
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  rw [← Nat.card_congr ((Equiv.ofBijective f hf).subtypeEquiv fun A ↦ (hiff A).symm),
    Nat.card_eq_fintype_card, Fintype.card_subtype, filter_or, card_union_of_disjoint, two_mul]
  · congr 1
    exact card_equiv (compl_involutive.toPerm compl) fun A ↦ by simp
  · refine disjoint_filter.mpr fun A _ h₁ h₂ ↦ ?_
    linarith [sum_add_sum_compl A e]

open Finset in
/-- For `t` below the mean of the estimates, the p-value is twice the share of subsets of clusters
whose errors have a sum of at most zero. The empty subset counts. -/
theorem pValue_eq_of_sum_pos {x : I → ℝ} {t : ℝ} (h : 0 < ∑ j, (x j - t)) :
    pValue x t = 2 * #{A : Finset I | ∑ j ∈ A, (x j - t) ≤ 0} / 2 ^ Fintype.card I := by
  rw [pValue, card_signs_eq h]
  push_cast
  rfl

open Finset in
/-- For `t` above the mean of the estimates, the p-value is twice the share of subsets of clusters
whose errors have a sum of at least zero. The empty subset counts. -/
theorem pValue_eq_of_sum_neg {x : I → ℝ} {t : ℝ} (h : ∑ j, (x j - t) < 0) :
    pValue x t = 2 * #{A : Finset I | 0 ≤ ∑ j ∈ A, (x j - t)} / 2 ^ Fintype.card I := by
  have hneg (e : I → ℝ) : stat (-e) = stat e := by simp [stat, sum_neg_distrib]
  have h' := card_signs_eq (e := -fun j ↦ x j - t) (by simpa only [Pi.neg_apply,
    sum_neg_distrib, neg_pos])
  simp only [smul_neg, hneg, Pi.neg_apply, sum_neg_distrib, neg_nonpos] at h'
  rw [pValue, h']
  push_cast
  rfl

/-- The p-value at the mean of the estimates is one. -/
theorem pValue_eq_one {x : I → ℝ} {t : ℝ} (h : ∑ j, (x j - t) = 0) : pValue x t = 1 := by
  have h' (g : I → ℤˣ) : stat (fun j ↦ x j - t) ≤ stat (g • fun j ↦ x j - t) := by
    rw [stat, h, abs_zero]
    exact abs_nonneg _
  rw [pValue, Nat.card_congr (Equiv.subtypeUnivEquiv h'), card_signs, Nat.card_eq_fintype_card]
  push_cast
  exact div_self (by positivity)

end MathEconLib.Examples.Econometrics.SignChangeInference
