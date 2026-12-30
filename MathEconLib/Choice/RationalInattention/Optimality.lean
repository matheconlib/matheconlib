/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Criterion
public import MathEconLib.Choice.RationalInattention.Information

/-!
# Global Shannon optimality and endogenous consideration sets

For each policy use its own marginal to bound its value by the reduced objective.
Conversely the policy induced by any weights earns at least the corresponding reduced
value. Thus `optimal_iff_reduced` is a global equivalence. The score test in `optimal_iff`
keeps the inequality on unused actions. The weaker fixed point is insufficient.

## References

Filip Matějka and Alisdair McKay (2015), *Rational Inattention to Discrete Choices:
A New Foundation for the Multinomial Logit Model*, American Economic Review 105(1), 272–298.
[DOI](https://doi.org/10.1257/aer.20130047). See Theorem 1 and Lemma 2 in the
[author version](https://home.cerge-ei.cz/matejka/logit_fm_am.pdf). We take finite payoff states.

Andrew Caplin, Mark Dean and John Leahy (2019), *Rational Inattention, Optimal Consideration Sets,
and Stochastic Choice*, Review of Economic Studies 86(3), 1061–1094.
[DOI](https://doi.org/10.1093/restud/rdy037). We study the finite Shannon case.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω J : Type*} [Fintype Ω] [Fintype J]
variable (μ : FinDist Ω) (u : Ω → J → ℝ)

/-- The unconditional policy shares equal the starting masses times their scores. -/
theorem marginal_policy (m : FinDist J) (j : J) :
    (μ.finMixture (policy m u)).pmf j = m.pmf j * score μ u m j := by
  rw [FinDist.finMixture_pmf]
  simp only [policy, tilt, score, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  change μ.pmf ω * (m.pmf j * Real.exp (u ω j) / partition m (u ω)) = _
  ring

/-- Self-consistency imposes unit scores on positive-weight actions. It leaves other
scores unrestricted. -/
theorem fixed_iff_active (m : FinDist J) :
    μ.finMixture (policy m u) = m ↔ ∀ j, 0 < m.pmf j → score μ u m j = 1 := by
  constructor
  · intro h j hj
    have he := marginal_policy μ u m j
    rw [h] at he
    apply mul_left_cancel₀ hj.ne'
    simpa only [mul_one] using he.symm
  · intro h
    apply FinDist.ext
    intro j
    rw [marginal_policy]
    rcases (m.nonneg j).eq_or_lt with he | hp
    · rw [← he, zero_mul]
    · rw [h j hp, mul_one]

/-- The score bound binds on every action with positive mass. -/
theorem certified_active (m : FinDist J) (hc : Certified μ u m) :
    ∀ j, 0 < m.pmf j → score μ u m j = 1 := by
  have he : m.expect (score μ u m) = 1 := by
    have hs := (μ.finMixture (policy m u)).sum_one
    simp_rw [marginal_policy] at hs
    simpa only [FinDist.expect_eq_sum, smul_eq_mul] using hs
  have hz : m.expect (fun j ↦ 1 - score μ u m j) = 0 := by
    rw [FinDist.expect_sub, FinDist.expect_const, he, sub_self]
  intro j hj
  have h := (expect_zero_mass m _ (fun i _ ↦ sub_nonneg.mpr (hc i))).mp hz j hj
  exact (sub_eq_zero.mp h).symm

/-- The fixed point alone tests only active products. Check unused products separately. -/
theorem certified_iff_fixed_and_entry (m : FinDist J) :
    Certified μ u m ↔ μ.finMixture (policy m u) = m ∧
      ∀ j, m.pmf j = 0 → score μ u m j ≤ 1 := by
  constructor
  · exact fun hc ↦ ⟨(fixed_iff_active μ u m).mpr (certified_active μ u m hc), fun j _ ↦ hc j⟩
  · rintro ⟨h, he⟩ j
    rcases (m.nonneg j).eq_or_lt with hz | hp
    · exact he j hz.symm
    · exact ((fixed_iff_active μ u m).mp h j hp).le

/-- The tilted policy exceeds the starting criterion by the KL of its new marginal. -/
theorem policy_gain (m : FinDist J) :
    net μ u (policy m u) - criterion μ u m = kl (μ.finMixture (policy m u)) m := by
  have hd : Dominated (μ.finMixture (policy m u)) m := by
    intro j hj
    by_contra h
    rw [marginal_policy, le_antisymm (not_lt.mp h) (m.nonneg j), zero_mul] at hj
    exact lt_irrefl _ hj
  have e := decomposition μ u (policy m u) m hd
  have hz : ∀ p : FinDist J, kl p p = 0 := fun p ↦ by simp [kl]
  simp only [hz, FinDist.expect_const] at e
  linarith

/-- A tilt earns at least the reduced value of its starting weights. -/
theorem criterion_le_policy (m : FinDist J) :
    criterion μ u m ≤ net μ u (policy m u) := by
  rw [← sub_nonneg, policy_gain]
  apply kl_nonneg_of_dom
  intro j hj
  by_contra h
  rw [marginal_policy, le_antisymm (not_lt.mp h) (m.nonneg j), zero_mul] at hj
  exact lt_irrefl _ hj

/-- Matějka–McKay reduction. Conditional probabilities only matter at positive prior mass. -/
theorem optimal_iff_reduced (p : Ω → FinDist J) :
    Optimal μ u p ↔
      (∀ ω, 0 < μ.pmf ω → p ω = policy (μ.finMixture p) u ω) ∧
      ∀ m, criterion μ u m ≤ criterion μ u (μ.finMixture p) := by
  constructor
  · intro hp
    have h : ∀ m, criterion μ u m ≤ net μ u p :=
      fun m ↦ (criterion_le_policy μ u m).trans (hp _)
    exact ⟨(net_eq_iff μ u p).mp (le_antisymm (net_le_criterion μ u p) (h _)),
      fun m ↦ (h m).trans (net_le_criterion μ u p)⟩
  · rintro ⟨hp, hm⟩ r
    rw [(net_eq_iff μ u p).mpr hp]
    exact (net_le_criterion μ u r).trans (hm _)

/-- Test a proposed choice rule directly. Includes all unchosen alternatives. -/
theorem optimal_iff (p : Ω → FinDist J) :
    Optimal μ u p ↔
      (∀ ω, 0 < μ.pmf ω → p ω = policy (μ.finMixture p) u ω) ∧
      Certified μ u (μ.finMixture p) := by
  rw [optimal_iff_reduced, criterion_max_iff]

/-- Tilting certified weights constructs an optimal direct policy. -/
theorem policy_optimal (m : FinDist J) (hc : Certified μ u m) :
    Optimal μ u (policy m u) := by
  rw [optimal_iff, ((certified_iff_fixed_and_entry μ u m).mp hc).1]
  exact ⟨fun _ _ ↦ rfl, hc⟩

/-- Error bound for any candidate default, even before it is a fixed point. -/
theorem policy_error_bound (m : FinDist J) (δ : ℝ) (h : ∀ j, score μ u m j ≤ 1 + δ)
    (r : Ω → FinDist J) : net μ u r - net μ u (policy m u) ≤ δ := by
  have hh := (μ.finMixture r).expect_mono (score μ u m) (fun _ ↦ 1 + δ) h
  rw [FinDist.expect_const] at hh
  linarith only [hh, criterion_gap_le μ u m (μ.finMixture r), net_le_criterion μ u r,
    criterion_le_policy μ u m]

/-- The continuous reduced objective attains a maximum on the nonempty finite simplex. -/
theorem exists_certified [Nonempty J] : ∃ m, Certified μ u m := by
  have h : Continuous (criterion μ u) := by
    unfold criterion FinDist.expect
    refine continuous_finsetSum _ fun ω _ ↦ ?_
    have hZ : Continuous (fun m : FinDist J ↦ partition m (u ω)) := by
      unfold partition
      refine continuous_finsetSum _ fun j _ ↦ ?_
      have hm : Continuous (fun m : FinDist J ↦ m.pmf) := continuous_subtype_val
      exact ((continuous_apply j).comp hm).mul (continuous_const (y := Real.exp (u ω j)))
    exact (hZ.log (fun m ↦ (partition_pos m (u ω)).ne')).const_smul (μ.pmf ω)
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuousOn
  exact ⟨m, (criterion_max_iff μ u m).mp fun n ↦ hm (Set.mem_univ n)⟩

/-- A nonempty finite menu admits an optimal policy, even if some states have zero mass. -/
theorem exists_optimal [Nonempty J] : ∃ p, Optimal μ u p := by
  obtain ⟨m, h⟩ := exists_certified μ u
  exact ⟨_, policy_optimal μ u m h⟩

end MathEconLib.Choice.RI
