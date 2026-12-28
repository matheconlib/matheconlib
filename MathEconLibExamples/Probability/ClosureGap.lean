/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLibExamples.Probability.Survival
public import MathEconLib.ForMathlib.MeasureTheory.CommonMartingaleMeasure
public import MathEconLib.ForMathlib.MeasureTheory.WeakStarConvergence
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith

/-!
# A strict distinction between two closures of finite trading gains

For the survival contract at integer dates, every finite sum of event-restricted
increments can be valued by all sufficiently late horizon laws. Each such law
dominates half the reference probability. Hence the norm closure of the bounded
payoffs dominated by those gains contains no nonzero nonnegative payoff.

The weak-star closure, however, contains a sure payment of one half. Short the contract
at date zero and close out at date `n`. These bounded gains converge to one half on
every path. The discrepancy concerns the two closures of the same elementary trading
space. A model allowing general stochastic integrals would have a different trading space.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MathEconLib.Examples.Survival

variable (P : Measure ℕ) [IsProbabilityMeasure P]

/-- Finite linear combinations of trades in the survival contract at integer dates. -/
noncomputable def gains : Submodule ℝ (Lp ℝ ∞ P) :=
  Submodule.span ℝ (history.elementaryIncrements (fun _ : Unit ↦ price P) P)

private theorem integrable_payoff (g : Lp ℝ ∞ P) : Integrable (fun ω ↦ g ω) P :=
  (Lp.memLp g).integrable (by simp)

private theorem late_price_zero (hp : ∀ n, P {n} ≠ 0) {g : Lp ℝ ∞ P} (hg : g ∈ gains P) :
    ∀ᶠ N in atTop, (∫ ω, g ω ∂P) + g N = 0 := by
  unfold gains at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨_, s, t, hst, A, hA, he⟩ := hg
    filter_upwards [eventually_ge_atTop t] with N hN
    let X (_ : Unit) (n : ℕ) := price P (min n N)
    have hm : ∀ j, Martingale (X j) history (horizonLaw P N) := fun _ ↦ martingale P N
    have hb (j : Unit) (n) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖X j n ω‖ ≤ C :=
      ⟨1, ae_of_all _ (price_bound P _)⟩
    have he' : g ∈ history.elementaryIncrements X P := by
      refine ⟨(), s, t, hst, A, hA, ?_⟩
      simpa only [X, min_eq_left hN, min_eq_left (hst.trans hN)] using he
    have hz := (martingale_iff_integral_elementaryIncrements_eq_zero (equivalent P hp N).1
      (fun j ↦ (hm j).1) hb).mp hm _ he'
    rw [horizonLaw, integral_smul_measure, integral_add_measure (integrable_payoff P g)
      (integrable_dirac (by simp)), integral_dirac, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with N hN hN'
    have he := Lp.coeFn_add x y
    rw [integral_congr_ae he, ae_iff_of_countable.mp he N (hp N)]
    simp only [Pi.add_apply, integral_add (integrable_payoff P x) (integrable_payoff P y)]
    linarith
  | smul a x _ hx =>
    filter_upwards [hx] with N hN
    have he := Lp.coeFn_smul a x
    rw [integral_congr_ae he, ae_iff_of_countable.mp he N (hp N)]
    simp only [Pi.smul_apply, integral_smul, ← smul_add, hN, smul_zero]

/-- **Uniform limits do not give a free positive payoff.** Every positive bounded claim
in the norm closure of the dominated gains vanishes. -/
theorem eq_zero_of_mem_normClosure (hp : ∀ n, P {n} ≠ 0) (f : Lp ℝ ∞ P) (hf : 0 ≤ f)
    (h : f ∈ closure {x | ∃ g ∈ gains P, x ≤ g}) : f = 0 := by
  have hfn := (Lp.coeFn_nonneg f).mpr hf
  have hi := integrable_payoff P f
  have he : ∫ ω, f ω ∂P = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne (integral_nonneg_of_ae hfn) (Ne.symm hn)
    let ε := (∫ ω, f ω ∂P) / 3
    obtain ⟨x, ⟨g, hg, hx⟩, hd⟩ := Metric.mem_closure_iff.mp h ε (by unfold ε; positivity)
    have hle : ∀ᵐ ω ∂P, f ω ≤ g ω + ε := by
      have hb : ∀ᵐ ω ∂P, ‖(f - x) ω‖ ≤ ‖f - x‖ := by
        simpa only [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp (f - x))
      filter_upwards [hb, Lp.coeFn_sub f x, (Lp.coeFn_le _ _).mpr hx] with ω hω he h'
      rw [dist_eq_norm] at hd
      rw [he, Pi.sub_apply, Real.norm_eq_abs] at hω
      linarith [le_abs_self (f ω - x ω)]
    have hμ := integral_mono_ae hi ((integrable_payoff P g).add (integrable_const ε)) hle
    simp only [Pi.add_apply] at hμ
    rw [integral_add (integrable_payoff P g) (integrable_const ε)] at hμ
    simp only [integral_const, probReal_univ, one_smul] at hμ
    obtain ⟨N, hN⟩ := (late_price_zero P hp hg).exists
    have hN' : 0 ≤ f N := ae_iff_of_countable.mp hfn N (hp N)
    have hN'' : f N ≤ g N + ε := ae_iff_of_countable.mp hle N (hp N)
    unfold ε at *
    linarith
  exact Lp.ext (((integral_eq_zero_iff_of_nonneg_ae hfn hi).mp he).trans
    (Lp.coeFn_zero ℝ ∞ P).symm)

/-- **The weak-star closure contains a sure gain.** The finite strategy that sells one
contract at date zero and buys it back at date `n` pays `1/2 - price P n ω`. The bound
on prices makes this sequence uniformly bounded, and each path eventually pays `1/2`. -/
theorem half_mem_weakStarClosure :
    Lp.const ∞ P (1 / 2 : ℝ) ∈ Lp.weakStarClosure (gains P : Set (Lp ℝ ∞ P)) := by
  let y (n : ℕ) := price P 0 - price P n
  have hs (n : ℕ) : MemLp (price P n) ∞ P :=
    memLp_top_of_bound ((stronglyAdapted P n).mono (history.le _)).aestronglyMeasurable 1
      (ae_of_all _ (price_bound P n))
  have hy (n) : MemLp (y n) ∞ P := (hs 0).sub (hs n)
  let u (n) := (hy n).toLp (y n)
  have he (n) : u n =ᵐ[P] y n := (hy n).coeFn_toLp
  have hu (n) : u n ∈ gains P := by
    apply (gains P).neg_mem_iff.mp
    refine Submodule.subset_span ⟨(), 0, n, Nat.zero_le _, Set.univ, MeasurableSet.univ, ?_⟩
    filter_upwards [Lp.coeFn_neg (u n), he n] with ω hn heq
    rw [hn, Pi.neg_apply, heq]
    simp [y]
  refine Lp.mem_weakStarClosure_of_bounded_convergence hu (B := 2) ?_ ?_
  · intro n
    filter_upwards [he n] with ω hω
    rw [hω]
    exact (norm_sub_le _ _).trans (by linarith [price_bound P 0 ω, price_bound P n ω])
  · have hc : Lp.const ∞ P (1 / 2 : ℝ) =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) :=
      Lp.coeFn_const ∞ P _
    filter_upwards [ae_all_iff.mpr he, hc] with ω heω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ω] with n hn
    rw [heω, hω]
    simp [y, price, hn.not_ge, measureReal_def, one_div, one_add_one_eq_two]

/-- The weak-star no-free-lunch test fails for the very same elementary increments. -/
theorem fails_weakStar_test :
    ¬∀ f : Lp ℝ ∞ P, 0 ≤ f → f ∈ Lp.weakStarClosure
      {x | ∃ g ∈ gains P, x ≤ g} → f = 0 := by
  intro h
  have hX : ∀ _ : Unit, StronglyAdapted history (price P) := fun _ ↦ stronglyAdapted P
  have hb (_ : Unit) (n : ℕ) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖price P n ω‖ ≤ C :=
    ⟨1, ae_of_all _ (price_bound P n)⟩
  obtain ⟨Q, hQ, _, _, hm⟩ :=
    (exists_equivalent_martingale_iff_weakStarClosure (X := fun _ : Unit ↦ price P) hX hb).mpr h
  exact no_common_law P Q (hm ())

/-- Even a sequence of random localizations cannot give a single local martingale
probability for this bounded process over the whole nonnegative real line. -/
theorem no_common_local_law (Q : Measure ℕ) [IsProbabilityMeasure Q] :
    ¬ProbabilityTheory.Locally (fun Y ↦ Martingale Y clockHistory Q) clockHistory
      (clockPrice P) Q := by
  intro hl
  apply no_common_clock_law P Q
  have ha : StronglyAdapted clockHistory (clockPrice P) :=
    fun t ↦ stronglyAdapted P ⌊t⌋₊
  exact hl.martingale_of_dominated ha fun _ ↦
    ⟨fun _ ↦ 1, integrable_const _, ae_of_all _ fun ω t _ ↦ price_bound P ⌊t⌋₊ ω⟩

end MathEconLib.Examples.Survival
