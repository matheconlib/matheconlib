/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import MathEconLib.Probability.FinDist.TotalVariation
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sharp finite mixture stability

The best nonnegative coefficient for the finite mixture map in L1 is half the maximum
pairwise L1 distance of its rows. This works for rectangular transition families,
with no positivity or stationarity assumption.

Taking row expectations multiplies the spread of a real-valued payoff by at most this coefficient.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
namespace MathEconLib.Probability.FinDist
variable {S T : Type*} [Fintype S] [Fintype T]

/-- A bound on all pairwise row gaps implies the same half-gap Lipschitz bound for mixtures.
The proof splits the signed input difference into equal positive and negative masses. -/
lemma sum_abs_finMixture_sub_le_of_row_pair_bound
    (μ ν : FinDist S) (P : S → FinDist T) {C : ℝ}
    (hP : ∀ i j, (∑ t, |(P i).pmf t - (P j).pmf t|) ≤ 2 * C) :
    (∑ t, |(finMixture μ P).pmf t - (finMixture ν P).pmf t|) ≤
      C * ∑ i, |μ.pmf i - ν.pmf i| := by
  let w (i : S) : ℝ := μ.pmf i - ν.pmf i
  let f (i : S) : ℝ := max (w i) 0
  let g (i : S) : ℝ := max (-w i) 0
  let m : ℝ := ∑ i, f i
  have hf (i : S) : 0 ≤ f i := le_max_right _ _
  have hg (i : S) : 0 ≤ g i := le_max_right _ _
  have hd (i : S) : w i = f i - g i := by
    by_cases h : 0 ≤ w i
    · have h' : -w i ≤ 0 := by linarith
      simp [f, g, max_eq_left h, max_eq_right h']
    · have h' : 0 ≤ -w i := by linarith
      simp [f, g, max_eq_left h', max_eq_right (le_of_not_ge h)]
  have ha (i : S) : |w i| = f i + g i := by
    by_cases h : 0 ≤ w i
    · have h' : -w i ≤ 0 := by linarith
      simp [f, g, max_eq_left h, max_eq_right h', abs_of_nonneg h]
    · have hn : w i ≤ 0 := le_of_not_ge h
      have h' : 0 ≤ -w i := by linarith
      simp [f, g, max_eq_left h', max_eq_right hn, abs_of_nonpos hn]
  have hsum : (∑ i, g i) = m := by
    have hz : (∑ i, w i) = 0 := by
      simp [w, Finset.sum_sub_distrib]
    simp only [hd, Finset.sum_sub_distrib] at hz
    exact (sub_eq_zero.mp hz).symm
  have hnorm : (∑ i, |w i|) = 2 * m := by
    simp only [ha, Finset.sum_add_distrib]
    rw [hsum]
    change m + m = 2 * m
    ring
  have hmix (t : T) :
      (finMixture μ P).pmf t - (finMixture ν P).pmf t =
        ∑ i, w i * (P i).pmf t := by
    simp only [finMixture_pmf, w, sub_mul, Finset.sum_sub_distrib]
  change _ ≤ C * ∑ i, |w i|
  rw [hnorm]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hf i : 0 ≤ m) with hm | hm
  · have hzero (i : S) : w i = 0 := by
      have hf' : f i ≤ m := Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)
      have hg' : g i ≤ ∑ j, g j :=
        Finset.single_le_sum (fun j _ ↦ hg j) (Finset.mem_univ i)
      rw [hsum] at hg'
      linarith [hd i, hf i, hg i]
    have hm0 : m = 0 := hm.symm
    simp only [hmix, hzero, zero_mul, Finset.sum_const_zero, abs_zero, hm0, mul_zero, le_refl]
  · let v (t : T) := (finMixture μ P).pmf t - (finMixture ν P).pmf t
    have hdouble (t : T) :
        m * v t = ∑ i, ∑ j, f i * g j * ((P i).pmf t - (P j).pmf t) := by
      rw [show v t = _ from hmix t]
      simp only [hd, sub_mul, Finset.sum_sub_distrib, mul_sub]
      rw [Finset.sum_comm (f := fun i j ↦ f i * g j * (P j).pmf t)]
      simp only [mul_assoc, ← Finset.mul_sum]
      congr 1 <;> simp only [← Finset.sum_mul, hsum, m] <;> rw [Finset.mul_sum];
        apply Finset.sum_congr rfl; intro i hi; ring
    have hweighted :
        (∑ t, |m * v t|) ≤ 2 * C * m * m := by
      calc
        _ ≤ ∑ t, ∑ i, ∑ j, f i * g j * |(P i).pmf t - (P j).pmf t| := by
          apply Finset.sum_le_sum
          intro t _
          rw [hdouble t]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          simpa only [abs_mul, abs_of_nonneg (hf i), abs_of_nonneg (hg _)] using
            (Finset.abs_sum_le_sum_abs
              (fun j ↦ f i * g j * ((P i).pmf t - (P j).pmf t)) Finset.univ)
        _ = ∑ i, ∑ j, f i * g j * (∑ t, |(P i).pmf t - (P j).pmf t|) := by
          rw [Finset.sum_comm]
          congr 1
          ext i
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, f i * g j * (2 * C) := by
          gcongr with i hi j hj
          exact hP i j
        _ = _ := by
          simp only [mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hsum, m]
          ring
    change (∑ t, |v t|) ≤ _
    have hm' : 0 < m := hm
    apply le_of_mul_le_mul_left _ hm'
    rw [show m * (C * (2 * m)) = 2 * C * m * m by ring]
    simpa only [abs_mul, abs_of_pos hm', ← Finset.mul_sum] using hweighted

/-- Mixture stability with coefficient C is equivalent to the row-pair bound 2C. -/
lemma sum_abs_finMixture_sub_le_iff_row_pair_bound (P : S → FinDist T) {C : ℝ}
    (hC : 0 ≤ C) :
    (∀ μ ν : FinDist S,
      (∑ t, |(finMixture μ P).pmf t - (finMixture ν P).pmf t|) ≤
        C * ∑ i, |μ.pmf i - ν.pmf i|) ↔
    ∀ i j, (∑ t, |(P i).pmf t - (P j).pmf t|) ≤ 2 * C := by
  classical
  constructor
  · intro h i j
    have hh := h (pure i) (pure j)
    rw [finMixture_pure_left, finMixture_pure_left] at hh
    have habs : (∑ s, |(pure i).pmf s - (pure j).pmf s|) ≤ 2 := by
      calc
        _ ≤ ∑ s, ((pure i).pmf s + (pure j).pmf s) := by
          apply Finset.sum_le_sum
          intro s _
          simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg ((pure i).nonneg s),
            abs_of_nonneg ((pure j).nonneg s)] using
              abs_sub_le ((pure i).pmf s) 0 ((pure j).pmf s)
        _ = 2 := by simp [Finset.sum_add_distrib]; ring
    exact hh.trans ((mul_le_mul_of_nonneg_left habs hC).trans_eq (mul_comm _ _))
  · exact fun h μ ν ↦ sum_abs_finMixture_sub_le_of_row_pair_bound μ ν P h

/-- Dobrushin's coefficient, the largest row total variation distance.
Diagonal pairs are included so a single row has coefficient zero. -/
noncomputable def dobrushin [Nonempty S] (P : S → FinDist T) : ℝ :=
  ((Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty
        (fun ij ↦ ∑ t, |(P ij.1).pmf t - (P ij.2).pmf t|) / 2)

/-- The coefficient is at most `c` iff every row pair has L1 distance at most `2 * c`. -/
theorem dobrushin_le_iff_row_pair_bound [Nonempty S] (P : S → FinDist T) (c : ℝ) :
    dobrushin P ≤ c ↔ ∀ i j, (∑ t, |(P i).pmf t - (P j).pmf t|) ≤ 2 * c := by
  unfold dobrushin
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Finset.sup'_le_iff]
  constructor
  · intro h i j
    exact (h (i, j) (Finset.mem_univ _)).trans_eq (mul_comm _ _)
  · rintro h ⟨i, j⟩ _
    exact (h i j).trans_eq (mul_comm _ _)

/-- The Dobrushin coefficient is the largest total variation distance between two rows. -/
theorem dobrushin_eq_sup'_tv [Nonempty S] (P : S → FinDist T) :
    dobrushin P = (Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty
      (fun ij ↦ tv (P ij.1) (P ij.2)) := by
  apply le_antisymm
  · refine (dobrushin_le_iff_row_pair_bound P _).2 fun i j ↦ ?_
    have h := Finset.le_sup' (fun ij : S × S ↦ tv (P ij.1) (P ij.2))
      (Finset.mem_univ (i, j))
    change (∑ t, |(P i).pmf t - (P j).pmf t|) / 2 ≤ _ at h
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
  · apply Finset.sup'_le
    intro ij _
    have h := (dobrushin_le_iff_row_pair_bound P _).1 le_rfl ij.1 ij.2
    unfold tv
    linarith

/-- The maximum half-L1 distance of a row pair is the least nonnegative Lipschitz
coefficient for the finite mixture map, including singleton source types. -/
theorem isLeast_finMixture_lipschitz_rowDiameter [Nonempty S] (P : S → FinDist T) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ μ ν : FinDist S,
      (∑ t, |(finMixture μ P).pmf t - (finMixture ν P).pmf t|) ≤
        C * ∑ i, |μ.pmf i - ν.pmf i|}
      (dobrushin P) := by
  classical
  let f (ij : S × S) : ℝ := ∑ t, |(P ij.1).pmf t - (P ij.2).pmf t|
  let M := (Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty f
  change IsLeast _ (M / 2)
  have hrow (ij : S × S) : f ij ≤ M := Finset.le_sup' f (Finset.mem_univ ij)
  let i : S := Classical.choice ‹Nonempty S›
  have hM : 0 ≤ M := (Finset.sum_nonneg fun t _ ↦ abs_nonneg _ : 0 ≤ f (i, i)).trans
    (hrow (i, i))
  have hC : 0 ≤ M / 2 := by positivity
  refine ⟨⟨hC, (sum_abs_finMixture_sub_le_iff_row_pair_bound P hC).mpr ?_⟩, ?_⟩
  · intro i j
    exact (hrow (i, j)).trans_eq (by ring)
  · intro C h
    rcases (show 0 ≤ C ∧ _ from h) with ⟨h0, hc⟩
    have hP := (sum_abs_finMixture_sub_le_iff_row_pair_bound P h0).mp hc
    have hb : M ≤ 2 * C := Finset.sup'_le _ _ (fun ij _ ↦ hP ij.1 ij.2)
    linarith

/-- A single source state admits no variation in input weights. -/
theorem dobrushin_eq_zero_of_subsingleton [Nonempty S] [Subsingleton S] (P : S → FinDist T) :
    dobrushin P = 0 := by
  refine le_antisymm ?_ (isLeast_finMixture_lipschitz_rowDiameter P).1.1
  unfold dobrushin
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  apply Finset.sup'_le
  intro ij _
  simp [Subsingleton.elim ij.1 ij.2]

/-- Point masses on a maximizing pair attain the bound, even for identical rows. -/
theorem exists_pure_finMixture_eq_dobrushin [Nonempty S] [DecidableEq S] (P : S → FinDist T) :
    ∃ i j : S, (∑ t, |(P i).pmf t - (P j).pmf t|) = 2 * dobrushin P ∧
      (∑ t, |(finMixture (pure i) P).pmf t - (finMixture (pure j) P).pmf t|) =
        dobrushin P * ∑ s, |(pure i).pmf s - (pure j).pmf s| := by
  obtain ⟨⟨i, j⟩, _, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := S × S))
    (fun ij ↦ ∑ t, |(P ij.1).pmf t - (P ij.2).pmf t|)
  have hmax : (∑ t, |(P i).pmf t - (P j).pmf t|) = 2 * dobrushin P := by
    unfold dobrushin
    rw [h]
    ring
  refine ⟨i, j, hmax, ?_⟩
  rw [finMixture_pure_left, finMixture_pure_left]
  by_cases hij : i = j
  · simp [hij]
  have hdist : (∑ s, |(pure i).pmf s - (pure j).pmf s|) = 2 := by
    calc
      _ = ∑ s, ((pure i).pmf s + (pure j).pmf s) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hi : i = s
        · subst s
          simp [Ne.symm hij]
        · rw [pure_pmf_of_ne hi, zero_sub, abs_neg, abs_of_nonneg ((pure j).nonneg s),
            zero_add]
      _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
  rw [hdist, hmax, mul_comm]

/-- The absolute difference in expected payoffs is bounded by the total variation distance
between the laws times the spread of the payoff. -/
theorem abs_expect_sub_expect_le_mul_diam (p q : FinDist T) (f : T → ℝ) :
    |p.expect f - q.expect f| ≤ p.tv q * Metric.diam (Set.range f) := by
  apply abs_expect_sub_le_tv_mul_of_span_le
  intro x y
  apply (le_abs_self _).trans
  rw [← Real.dist_eq]
  exact Metric.dist_le_diam_of_mem (Set.finite_range f).isBounded
    (Set.mem_range_self x) (Set.mem_range_self y)

/-- Taking expectations under a family of finite transition laws contracts payoff spread by at
most the maximum row-pair total variation distance. The row and outcome types may differ. -/
theorem diam_range_expect_le_dobrushin_mul_diam [Nonempty S] (P : S → FinDist T) (f : T → ℝ) :
    Metric.diam (Set.range fun i ↦ (P i).expect f) ≤ dobrushin P * Metric.diam (Set.range f) := by
  have hrow (i j : S) : (P i).tv (P j) ≤ dobrushin P := by
    rw [dobrushin_eq_sup'_tv]
    exact Finset.le_sup' (fun ij : S × S ↦ (P ij.1).tv (P ij.2)) (Finset.mem_univ (i, j))
  apply Metric.diam_le_of_forall_dist_le_of_nonempty (Set.range_nonempty _)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [Real.dist_eq]
  exact (abs_expect_sub_expect_le_mul_diam (P i) (P j) f).trans
    (mul_le_mul_of_nonneg_right (hrow i j) Metric.diam_nonneg)

end MathEconLib.Probability.FinDist
