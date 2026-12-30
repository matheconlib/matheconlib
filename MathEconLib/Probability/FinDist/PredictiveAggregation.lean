/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Coupling
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Sharp one-step predictive defect of finite state aggregation

Two initial laws may agree on a public report while differing on hidden
states. The largest next-report TV discrepancy is the largest TV distance
between projected transition rows from the same report fibre. Pure starts
attain the bound.

This is the quantitative distribution-level complement to the exact
`LumpsTo` criterion in #1443 and controlled aggregation proposal #1148.
It does not introduce a competing exact quotient interface, reward
operator, policy, or probability carrier. The TV mixture estimate used
locally is private; the broader finite mixture API is being developed in
#480. Surjectivity is not required: empty report fibres simply carry
zero mass.

## References

J. G. Kemeny and J. L. Snell (1960), *Finite Markov Chains*, Chapter 6:
classical strong lumpability criterion.
R. Givan, T. Dean and M. Greig (2003), *Equivalence notions and model
minimization in Markov decision processes*, Artificial Intelligence
147, 163–223. No novelty claim.
-/

@[expose] public section

open BigOperators
namespace MathEconLib.Probability.FinDist

variable {S C I : Type*} [Fintype S] [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- Private common-weight TV bound, used only for the fibrewise argument.
A null row requires no bound. -/
private theorem mixture_tv_of_live_rows [Fintype I] (w : FinDist I)
    (R T : I → FinDist C) (ε : ℝ)
    (h : ∀ i, 0 < w.pmf i → (R i).tv (T i) ≤ ε) :
    (w.finMixture R).tv (w.finMixture T) ≤ ε := by
  have hrow (c : C) :
      |(w.finMixture R).pmf c - (w.finMixture T).pmf c| ≤
        ∑ i, w.pmf i * |(R i).pmf c - (T i).pmf c| := by
    rw [finMixture_pmf, finMixture_pmf, ← Finset.sum_sub_distrib]
    calc
      _ = |∑ i, w.pmf i * ((R i).pmf c - (T i).pmf c)| := by simp only [mul_sub]
      _ ≤ ∑ i, |w.pmf i * ((R i).pmf c - (T i).pmf c)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (w.nonneg i)]
  have hbound : (w.finMixture R).tv (w.finMixture T) ≤
      w.expect (fun i ↦ (R i).tv (T i)) := by
    unfold tv
    calc
      _ ≤ (∑ c, ∑ i, w.pmf i * |(R i).pmf c - (T i).pmf c|) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hrow c) (by norm_num)
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_div, expect_eq_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, smul_eq_mul, mul_div_assoc]
  refine hbound.trans ?_
  calc
    _ ≤ w.expect (fun _ ↦ ε) := by
      apply w.expect_mono_of_support
      intro i hi
      exact h i (by simpa [support] using hi)
    _ = ε := w.expect_const _

omit [DecidableEq C] in
/-- Two mixtures of a common family obey the largest live pair distance. -/
private theorem two_fibre_mixtures_tv (u v : FinDist S) (R : S → FinDist C)
    (ε : ℝ) (h : ∀ s t, 0 < u.pmf s → 0 < v.pmf t → (R s).tv (R t) ≤ ε) :
    (u.finMixture R).tv (v.finMixture R) ≤ ε := by
  have hh (s : S) (hs : 0 < u.pmf s) : (R s).tv (v.finMixture R) ≤ ε := by
    rw [← finMixture_const v (R s)]
    exact mixture_tv_of_live_rows v (fun _ ↦ R s) R ε (fun t ht ↦ h s t hs ht)
  rw [← finMixture_const u (v.finMixture R)]
  exact mixture_tv_of_live_rows u R (fun _ ↦ v.finMixture R) ε hh

/-- Projecting a mixture is mixing the projected rows. This is a private
specialization of the existing finite-mixture associativity. -/
private theorem project_mixture (q : S → C) (μ : FinDist S) (P : S → FinDist S) :
    (μ.finMixture P).map q = μ.finMixture (fun s ↦ (P s).map q) := by
  simp only [map_eq_finMixture, finMixture_assoc]

private noncomputable def fibrePost (q : S → C) (μ : FinDist S) (c : C) : FinDist S :=
  μ.conditionalOnOrSelf {s | q s = c}

private theorem fibre_mass (q : S → C) (μ : FinDist S) (c : C) (s : S) :
    (μ.map q).pmf c * (fibrePost q μ c).pmf s =
      if q s = c then μ.pmf s else 0 := by
  rw [map_pmf_eq_probEvent]
  exact μ.probEvent_mul_conditionalOnOrSelf_apply {s | q s = c} s

private theorem fibre_live (q : S → C) (μ : FinDist S) (c : C) (s : S)
    (hc : 0 < (μ.map q).pmf c) (hs : 0 < (fibrePost q μ c).pmf s) : q s = c := by
  by_contra hn
  have h := fibre_mass q μ c s
  rw [ite_eq_right hn] at h
  exact (mul_pos hc hs).ne' h

private theorem fibre_recompose (q : S → C) (μ : FinDist S) :
    (μ.map q).finMixture (fibrePost q μ) = μ := by
  apply FinDist.ext
  intro s
  simp only [finMixture_pmf, fibre_mass]
  simp

open Classical in
private theorem project_pure (q : S → C) (s : S) :
    (FinDist.pure s).map q = FinDist.pure (q s) := by
  rw [map_eq_finMixture, finMixture_pure_left]

/-- Sharp all-start-law predictive defect: checking just pairs of fine
states with the same report is sufficient and necessary for a uniform TV
bound on the next public law of all equal-report initial laws. -/
theorem same_report_predictive_defect_iff (q : S → C) (P : S → FinDist S) (ε : ℝ) :
    (∀ μ ν : FinDist S, μ.map q = ν.map q →
      ((μ.finMixture P).map q).tv ((ν.finMixture P).map q) ≤ ε) ↔
      ∀ s t, q s = q t → ((P s).map q).tv ((P t).map q) ≤ ε := by
  constructor
  · intro h s t hst
    classical
    have hh : (FinDist.pure s).map q = (FinDist.pure t).map q := by
      rw [project_pure, project_pure, hst]
    simpa only [finMixture_pure_left] using h (FinDist.pure s) (FinDist.pure t) hh
  · intro h μ ν he
    let R : S → FinDist C := fun s ↦ (P s).map q
    have hm (d : FinDist S) : (d.finMixture P).map q =
        (d.map q).finMixture (fun c ↦ (fibrePost q d c).finMixture R) := by
      rw [project_mixture, ← finMixture_assoc, fibre_recompose]
    rw [hm μ, hm ν, ← he]
    apply mixture_tv_of_live_rows
    intro c hc
    apply two_fibre_mixtures_tv
    intro s t hs ht
    exact h s t ((fibre_live q μ c s hc hs).trans
      (fibre_live q ν c t (he ▸ hc) ht).symm)

/-- The sharp predictive TV defect is actually attained by two pure starts
in a common fibre. This includes a single-state or single-fibre model. -/
theorem same_report_predictive_defect_attained [Nonempty S]
    (q : S → C) (P : S → FinDist S) :
    ∃ s t, q s = q t ∧
      IsGreatest {v : ℝ | ∃ μ ν : FinDist S, μ.map q = ν.map q ∧
        ((μ.finMixture P).map q).tv ((ν.finMixture P).map q) = v}
        (((P s).map q).tv ((P t).map q)) := by
  classical
  let pairs : Finset (S × S) := Finset.univ.filter (fun p ↦ q p.1 = q p.2)
  let value : S × S → ℝ := fun p ↦ ((P p.1).map q).tv ((P p.2).map q)
  have hpair : pairs.Nonempty := ⟨(Classical.choice ‹Nonempty S›, Classical.choice ‹Nonempty S›),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image pairs value hpair
  have he : q p.1 = q p.2 := (Finset.mem_filter.mp hp).2
  refine ⟨p.1, p.2, he, ?_, ?_⟩
  · refine ⟨FinDist.pure p.1, FinDist.pure p.2, ?_, ?_⟩
    · rw [project_pure, project_pure, he]
    · rw [finMixture_pure_left, finMixture_pure_left]
  · rintro _ ⟨μ,ν,hμν,rfl⟩
    apply (same_report_predictive_defect_iff q P (value p)).2 _ μ ν hμν
    intro s t hst
    exact hmax (s,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hst⟩)

end MathEconLib.Probability.FinDist
