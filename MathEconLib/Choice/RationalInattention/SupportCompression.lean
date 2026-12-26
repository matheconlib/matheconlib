/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Choice.RationalInattention.Optimality
public import MathEconLib.Choice.RationalInattention.Uniqueness
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith

/-!
# Compressing an optimal Shannon menu

The active score equalities place the exponential payoff columns on one
affine hyperplane. Every linear dependence therefore preserves total mass.
For arbitrary weights, orient a dependence to weakly decrease mass, then normalize.
This can only increase partition values on the prior support. This uses the partition and optimality
results of Victor H. Aguiar. See Caplin, Dean and Leahy (2019), Rational
Inattention, Optimal Consideration Sets, and Stochastic Choice.
-/

@[expose] public section
noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω J : Type*} [Fintype Ω] [Fintype J]
variable {μ : FinDist Ω} {u : Ω → J → ℝ} {m : FinDist J}

/-- Columns restricted to the actions used and states possible. -/
def activeColumn (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J)
    (j : m.support) (ω : μ.support) : ℝ := Real.exp (u ω j)

private lemma pos_mem {A : Type*} [Fintype A] {p : FinDist A} {a : A} :
    a ∈ p.support ↔ 0 < p.pmf a := by simp only [FinDist.support, Finset.mem_filter,
      Finset.mem_univ, true_and]

/-- An active dependence has zero sum. No extra mass coordinate is needed. -/
theorem dependence_sum_zero (hm : Certified μ u m) (c : m.support → ℝ)
    (hc : ∑ j, c j • activeColumn μ u m j = 0) : ∑ j, c j = 0 := by
  calc
    _ = ∑ j, c j * score μ u m j := Finset.sum_congr rfl fun j _ ↦ by
      rw [certified_active μ u m hm j (pos_mem.mp j.property), mul_one]
    _ = 0 := by
      simp only [score, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro ω _
      rcases (μ.nonneg ω).eq_or_lt with he | hp
      · simp only [← he, zero_mul, mul_zero, Finset.sum_const_zero]
      have e := congrFun hc ⟨ω, pos_mem.mpr hp⟩
      simp only [Finset.sum_apply, Pi.smul_apply, activeColumn, smul_eq_mul, Pi.zero_apply] at e
      calc
        _ = μ.pmf ω * (∑ j, c j * Real.exp (u ω j)) / partition m (u ω) := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [e, mul_zero, zero_div]

open Classical in
private lemma extend_sum {A : Type*} [Fintype A] (p : FinDist A)
    (c : p.support → ℝ) (v : A → ℝ) :
    (∑ a, (if h : a ∈ p.support then c ⟨a, h⟩ else 0) * v a) =
    ∑ i : p.support, c i * v i := by
  let f := fun a ↦ (if h : a ∈ p.support then c ⟨a, h⟩ else 0) * v a
  change ∑ a, f a = _
  rw [← Finset.sum_subset (Finset.subset_univ p.support)
    (show ∀ a ∈ Finset.univ, a ∉ p.support → f a = 0 from fun a _ h ↦ by simp [f, h]),
    Finset.sum_subtype p.support (fun _ ↦ Iff.rfl)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.property]

private lemma oriented (hd : ¬ LinearIndependent ℝ (activeColumn μ u m)) :
    ∃ c : m.support → ℝ, (∑ j, c j • activeColumn μ u m j) = 0 ∧
      0 ≤ ∑ j, c j ∧ ∃ i, c i ≠ 0 := by
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hd
  rcases le_total 0 (∑ j, c j) with h | h
  · exact ⟨c, hc, h, i, hi⟩
  refine ⟨fun j ↦ -c j, ?_, ?_, i, neg_ne_zero.mpr hi⟩
  · simp only [neg_smul, Finset.sum_neg_distrib, hc, neg_zero]
  · rw [Finset.sum_neg_distrib]; exact neg_nonneg.mpr h

/-- Move along an oriented dependence until a weight vanishes. Normalization
weakly increases every relevant partition, even without optimality. -/
theorem prune_partition (hd : ¬ LinearIndependent ℝ (activeColumn μ u m)) :
    ∃ n : FinDist J, (∀ ω, 0 < μ.pmf ω → partition m (u ω) ≤ partition n (u ω)) ∧
      n.support ⊂ m.support := by
  classical
  obtain ⟨c, hc, hs0, i, hi⟩ := oriented hd
  have hp : ∃ j, 0 < c j := by
    by_contra! h
    have hsum := (Finset.sum_nonpos (fun a _ ↦ h a)).antisymm hs0
    exact hi ((Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ h j)).mp hsum i (Finset.mem_univ _))
  obtain ⟨j, hj⟩ := hp
  have pos (a : m.support) : 0 < m.pmf a := pos_mem.mp a.property
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun a : m.support ↦ c a / m.pmf a) ⟨j, Finset.mem_univ _⟩
  let r := c k / m.pmf k
  have hr : 0 < r := (div_pos hj (pos j)).trans_le (hk j (Finset.mem_univ _))
  let d := fun a ↦ if h : a ∈ m.support then c ⟨a, h⟩ else 0
  have de (a : m.support) : d a = c a := by simp [d, a.property]
  have ds : ∑ a, d a = ∑ j, c j := by
    simpa only [d, mul_one] using extend_sum m c (fun _ ↦ 1)
  let w := fun a ↦ m.pmf a - d a / r
  have hw (a) : 0 ≤ w a := by
    apply sub_nonneg.mpr
    by_cases h : a ∈ m.support
    · let b : m.support := ⟨a, h⟩
      change d b / r ≤ m.pmf b
      rw [de, div_le_iff₀ hr, mul_comm]
      exact (div_le_iff₀ (pos b)).mp (hk b (Finset.mem_univ _))
    · simp [d, h]
  have conserved (ω : Ω) (hω : 0 < μ.pmf ω) :
      ∑ a, w a * Real.exp (u ω a) = partition m (u ω) := by
    have e := congrFun hc ⟨ω, pos_mem.mpr hω⟩
    simp only [Finset.sum_apply, Pi.smul_apply, activeColumn, smul_eq_mul, Pi.zero_apply] at e
    have ed : ∑ a, d a * Real.exp (u ω a) = 0 :=
      (extend_sum m c (fun a ↦ Real.exp (u ω a))).trans e
    change ∑ a, (m.pmf a - d a / r) * Real.exp (u ω a) = _
    simp only [sub_mul, div_mul_eq_mul_div, Finset.sum_sub_distrib, ← Finset.sum_div,
      ed, zero_div, sub_zero, partition]
  let mass := ∑ a, w a
  have le : mass ≤ 1 := by
    simp only [mass, w, Finset.sum_sub_distrib, ← Finset.sum_div, m.sum_one, ds]
    exact sub_le_self _ (div_nonneg hs0 hr.le)
  have lt : 0 < mass := by
    by_contra! h
    have hz : ∑ a, w a = 0 := le_antisymm h (Finset.sum_nonneg fun a _ ↦ hw a)
    obtain ⟨ω, hω⟩ := μ.exists_pmf_pos
    apply (partition_pos m (u ω)).ne'
    rw [← conserved ω hω]
    exact Finset.sum_eq_zero fun a ha ↦ by
      rw [(Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hw b)).mp hz a ha, zero_mul]
  let n : FinDist J := ⟨fun a ↦ w a / mass, fun a ↦ div_nonneg (hw a) lt.le,
    by rw [← Finset.sum_div]; exact div_self lt.ne'⟩
  have incl {a} (ha : a ∈ n.support) : 0 < w a :=
    (div_pos_iff_of_pos_right lt).mp (pos_mem.mp ha)
  refine ⟨n, ?_, ?_, ?_⟩
  · intro ω hω
    change _ ≤ ∑ a, w a / mass * Real.exp (u ω a)
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, conserved ω hω]
    exact (le_div_iff₀ lt).mpr (mul_le_of_le_one_right (partition_pos _ _).le le)
  · intro a ha
    by_contra h
    have hz := (m.nonneg a).eq_of_not_lt (mt pos_mem.mpr h)
    have hn : 0 < m.pmf a - d a / r := incl ha
    rw [← hz, show d a = 0 by simp [d, h], zero_div, sub_zero] at hn
    exact lt_irrefl _ hn
  · intro h
    have hn : 0 < m.pmf k - d k / r := incl (h k.property)
    have eq : d k / r = m.pmf k := by
      rw [de, div_eq_iff hr.ne', mul_comm]
      exact (div_mul_cancel₀ (c k) (pos k).ne').symm
    rw [eq, sub_self] at hn
    exact lt_irrefl _ hn

private lemma criterion_mono {n : FinDist J}
    (h : ∀ ω, 0 < μ.pmf ω → partition m (u ω) ≤ partition n (u ω)) :
    criterion μ u m ≤ criterion μ u n :=
  μ.expect_mono_of_support _ _ fun ω hω ↦ Real.log_le_log (partition_pos _ _) (h ω (pos_mem.mp hω))

/-- Pruning a certified marginal preserves optimality. -/
theorem prune_dependent (hm : Certified μ u m)
    (hd : ¬ LinearIndependent ℝ (activeColumn μ u m)) :
    ∃ n : FinDist J, Certified μ u n ∧ n.support ⊂ m.support := by
  obtain ⟨n, hn, hs⟩ := prune_partition hd
  exact ⟨n, (criterion_max_iff μ u n).mp fun a ↦
    (criterion_max_of_certified μ u m hm a).trans (criterion_mono hn), hs⟩

/-- Repeated pruning terminates with independent columns inside the original menu. -/
theorem compress_partition (μ : FinDist Ω) (u : Ω → J → ℝ) (m : FinDist J) :
    ∃ n : FinDist J, (∀ ω, 0 < μ.pmf ω → partition m (u ω) ≤ partition n (u ω)) ∧
      n.support ⊆ m.support ∧ LinearIndependent ℝ (activeColumn μ u n) := by
  by_cases hi : LinearIndependent ℝ (activeColumn μ u m)
  · exact ⟨m, fun _ _ ↦ le_rfl, Finset.Subset.refl _, hi⟩
  obtain ⟨p, hp, hs⟩ := prune_partition hi
  obtain ⟨n, hn, hnp, hn'⟩ := compress_partition μ u p
  exact ⟨n, fun ω hw ↦ (hp ω hw).trans (hn ω hw), hnp.trans hs.1, hn'⟩
termination_by m.support.card
decreasing_by exact Finset.card_lt_card hs

omit [Fintype Ω] in
private lemma row_support (n : FinDist J) (u : Ω → J → ℝ) :
    ∀ ω, (policy n u ω).support = n.support := by
  intro ω
  ext j
  rw [pos_mem, pos_mem]
  change 0 < n.pmf j * Real.exp (u ω j) / partition n (u ω) ↔ _
  rw [lt_div_iff₀ (partition_pos n _), zero_mul, mul_pos_iff_of_pos_right (Real.exp_pos _)]

/-- No optimality assumption is needed on the input policy. The returned
policy uses at most as many actions as there are possible states and weakly
improves net payoff at the same information price. -/
theorem compress_policy (μ : FinDist Ω) (u : Ω → J → ℝ) (p : Ω → FinDist J) :
    ∃ n : FinDist J, n.support ⊆ (μ.finMixture p).support ∧
      n.support.card ≤ μ.support.card ∧ net μ u p ≤ net μ u (policy n u) ∧
      ∀ ω, (policy n u ω).support = n.support := by
  obtain ⟨n, hn, hs, hi⟩ := compress_partition μ u (μ.finMixture p)
  refine ⟨n, hs, ?_, (net_le_criterion μ u p).trans
    ((criterion_mono hn).trans (criterion_le_policy μ u n)), row_support n u⟩
  simpa only [Module.finrank_pi, Fintype.card_coe] using hi.fintype_card_le_finrank

/-- A solver can compress before convergence. All action scores weakly
decrease, so the original uniform error tolerance remains valid even
against policies using discarded actions. -/
theorem compress_approx {δ : ℝ} (h : ∀ j, score μ u m j ≤ 1 + δ) :
    ∃ n : FinDist J, n.support ⊆ m.support ∧ n.support.card ≤ μ.support.card ∧
      (∀ j, score μ u n j ≤ score μ u m j) ∧
      ∀ p, net μ u p - net μ u (policy n u) ≤ δ := by
  obtain ⟨n, hn, hs, hi⟩ := compress_partition μ u m
  have le (j : J) : score μ u n j ≤ score μ u m j := by
    apply μ.expect_mono_of_support
    intro ω hw
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (partition_pos m _)
      (hn ω (pos_mem.mp hw))
  refine ⟨n, hs, ?_, le, policy_error_bound μ u n δ (fun j ↦ (le j).trans (h j))⟩
  simpa only [Module.finrank_pi, Fintype.card_coe] using hi.fintype_card_le_finrank

/-- A certified marginal can be pruned to the number of positive-prior states. -/
theorem compress_card (hm : Certified μ u m) :
    ∃ n : FinDist J, Certified μ u n ∧ n.support ⊆ m.support ∧
      n.support.card ≤ μ.support.card := by
  obtain ⟨n, hn, hs, hi⟩ := compress_partition μ u m
  refine ⟨n, (criterion_max_iff μ u n).mp (fun a ↦
    (criterion_max_of_certified μ u m hm a).trans (criterion_mono hn)), hs, ?_⟩
  simpa only [Module.finrank_pi, Fintype.card_coe] using hi.fintype_card_le_finrank

/-- The sparse policy uses exactly the same small set in every state, even
in rows that have zero prior probability. -/
theorem exists_sparse_optimal (μ : FinDist Ω) (u : Ω → J → ℝ) [Nonempty J] :
    ∃ p, Optimal μ u p ∧ (μ.finMixture p).support.card ≤ μ.support.card ∧
      ∀ ω, (p ω).support = (μ.finMixture p).support := by
  obtain ⟨m, hm⟩ := exists_certified μ u
  obtain ⟨n, hn, _, hc⟩ := compress_card hm
  refine ⟨policy n u, policy_optimal μ u n hn, ?_⟩
  rw [((certified_iff_fixed_and_entry μ u n).mp hn).1]
  exact ⟨hc, row_support n u⟩

private lemma sum_active (m n : FinDist J) (hs : n.support ⊆ m.support) (v : J → ℝ) :
    (∑ j : m.support, n.pmf j * Real.exp (v j)) = partition n v := by
  let f := fun j ↦ n.pmf j * Real.exp (v j)
  rw [← Finset.sum_subtype m.support (fun _ ↦ Iff.rfl) f]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ h
  have hz := (n.nonneg j).eq_of_not_lt (fun hp ↦ h (hs (pos_mem.mpr hp)))
  change n.pmf j * _ = _
  rw [← hz, zero_mul]

/-- Independence is an exact stopping rule for pruning inside the current
support. It need not give the smallest menu among unrelated supports. -/
theorem independent_iff_no_pruning (hm : Certified μ u m) :
    LinearIndependent ℝ (activeColumn μ u m) ↔
      ¬ ∃ n : FinDist J, Certified μ u n ∧ n.support ⊂ m.support := by
  refine ⟨?_, fun h ↦ by_contra fun hd ↦ h (prune_dependent hm hd)⟩
  rintro hi ⟨n, hn, hs⟩
  let c := fun j : m.support ↦ m.pmf j - n.pmf j
  have he : ∑ j, c j • activeColumn μ u m j = 0 := by
    funext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, activeColumn, c, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [sum_active m m (Finset.Subset.refl _), sum_active m n hs.1,
      (certified_iff_partition_eq μ u m n hm).mp hn ω (pos_mem.mp ω.property), sub_self]
  apply hs.2
  intro j hj
  have eq : m.pmf j - n.pmf j = 0 := Fintype.linearIndependent_iff.mp hi c he ⟨j, hj⟩
  exact pos_mem.mpr ((pos_mem.mp hj).trans_eq (sub_eq_zero.mp eq))

end MathEconLib.Choice.RI
