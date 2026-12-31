/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.Probability.FinDist.ConditionalExpect
public import MathEconLib.Welfare.Representation

/-!
# Common decisions after public information

Individual conditional payoff optima need not be simultaneously attainable by a shared action.
For a finite partition, the exact test is the intersection of individual maximizing sets on
each positive-probability report. We also give a payoff-vector simulation theorem for stochastic
garbling with randomized continuation policies. It preserves all agents' payoffs together,
without claiming that everyone's individual optimum is attained.
-/

@[expose] public section

namespace MathEconLib.Welfare.PublicInformation

open MathEconLib.Preferences MathEconLib.Probability
open scoped BigOperators

variable {I Ω R A : Type*} [Fintype Ω] [Fintype R] [DecidableEq R]

/-- Probability of a report. -/
noncomputable def mass (prior : FinDist Ω) (signal : Ω → R) (r : R) : ℝ :=
  prior.probEvent {ω | signal ω = r}

/-- The agent's conditional utility; the totalized value at null cells is immaterial. -/
noncomputable def cellUtility (prior : FinDist Ω) (signal : Ω → R)
    (u : I → Ω → A → ℝ) (i : I) (r : R) (a : A) : ℝ :=
  (prior.conditionalOnOrSelf {ω | signal ω = r}).expect (fun ω ↦ u i ω a)

/-- Ex ante utility of an action policy after the public report. -/
noncomputable def policyValue (prior : FinDist Ω) (signal : Ω → R)
    (u : I → Ω → A → ℝ) (i : I) (policy : R → A) : ℝ :=
  ∑ r, mass prior signal r * cellUtility prior signal u i r (policy r)

/-- Each agent's reportwise benchmark is realized by an individual maximizing policy. -/
def IndividualOptima (prior : FinDist Ω) (signal : Ω → R)
    (u : I → Ω → A → ℝ) (F : Set A) (best : I → R → A) : Prop :=
  ∀ i r, best i r ∈ Choice.maximizers
    (Preference.ofUtility (cellUtility prior signal u i r)) F

omit [Fintype R] in
/-- Each individual benchmark exists on a finite nonempty feasible action set. -/
theorem individualOptima_exists (prior : FinDist Ω) (signal : Ω → R)
    (u : I → Ω → A → ℝ) {F : Set A} (hF : F.Finite) (hne : F.Nonempty) :
    ∃ best, IndividualOptima prior signal u F best := by
  classical
  have h (i : I) (r : R) := Choice.maximizers_nonempty_of_finite
    (CompletePreference.ofUtility (cellUtility prior signal u i r)) hF hne
  choose best hb using h
  exact ⟨best, hb⟩

/-- The report-weighted expectation equals ordinary prior expectation of the policy payoff. -/
theorem policyValue_eq_expect (prior : FinDist Ω) (signal : Ω → R)
    (u : I → Ω → A → ℝ) (i : I) (policy : R → A) :
    policyValue prior signal u i policy = prior.expect (fun ω ↦ u i ω (policy (signal ω))) := by
  classical
  unfold policyValue mass cellUtility
  simp_rw [← smul_eq_mul, FinDist.probEvent_smul_expect_conditionalOnOrSelf]
  simp_rw [FinDist.expect_eq_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← Finset.mul_sum]
  congr 1
  change (∑ r, if signal ω = r then u i ω (policy r) else 0) = _
  simp

/-- Each feasible common policy has nonnegative regret relative to an individual benchmark. -/
theorem regret_nonneg (prior : FinDist Ω) (signal : Ω → R) (u : I → Ω → A → ℝ)
    {F : Set A} {best : I → R → A} (hb : IndividualOptima prior signal u F best)
    (i : I) (policy : R → A) (hp : ∀ r, policy r ∈ F) :
    policyValue prior signal u i policy ≤ policyValue prior signal u i (best i) := by
  unfold policyValue
  apply Finset.sum_le_sum
  intro r _
  have h := (Choice.mem_maximizers
    (Preference.ofUtility (cellUtility prior signal u i r))).mp (hb i r)
  exact mul_le_mul_of_nonneg_left (h.2 _ (hp r)) (prior.probEvent_nonneg _)

/-- Zero ex ante regret is equivalent to individual optimality on each
positive-probability report. Null reports are deliberately unconstrained. -/
theorem regret_zero_iff (prior : FinDist Ω) (signal : Ω → R) (u : I → Ω → A → ℝ)
    {F : Set A} {best : I → R → A} (hb : IndividualOptima prior signal u F best)
    (i : I) (policy : R → A) (hp : ∀ r, policy r ∈ F) :
    policyValue prior signal u i policy = policyValue prior signal u i (best i) ↔
      ∀ r, 0 < mass prior signal r → policy r ∈ Choice.maximizers
        (Preference.ofUtility (cellUtility prior signal u i r)) F := by
  classical
  let g (r : R) := mass prior signal r *
    (cellUtility prior signal u i r (best i r) - cellUtility prior signal u i r (policy r))
  have hbest (r : R) (a : A) (ha : a ∈ F) :
      cellUtility prior signal u i r a ≤ cellUtility prior signal u i r (best i r) :=
    ((Choice.mem_maximizers (Preference.ofUtility (cellUtility prior signal u i r))).mp
      (hb i r)).2 a ha
  have hg (r : R) : 0 ≤ g r :=
    mul_nonneg (prior.probEvent_nonneg _) (sub_nonneg.mpr (hbest r _ (hp r)))
  have hsum : ∑ r, g r =
      policyValue prior signal u i (best i) - policyValue prior signal u i policy := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, policyValue]
  constructor
  · intro he r hr
    have hs : ∑ r, g r = 0 := by rw [hsum, he, sub_self]
    have hz : g r = 0 :=
      le_antisymm (hs ▸ Finset.single_le_sum (fun t _ ↦ hg t) (Finset.mem_univ r)) (hg r)
    have hdiff : cellUtility prior signal u i r (best i r) -
        cellUtility prior signal u i r (policy r) = 0 :=
      (mul_eq_zero.mp hz).resolve_left hr.ne'
    refine (Choice.mem_maximizers
      (Preference.ofUtility (cellUtility prior signal u i r))).mpr ⟨hp r, fun a ha ↦ ?_⟩
    change cellUtility prior signal u i r a ≤ cellUtility prior signal u i r (policy r)
    rw [← sub_eq_zero.mp hdiff]
    exact hbest r a ha
  · intro h
    have hs : ∑ r, g r = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : 0 < mass prior signal r
      · have hmax := (Choice.mem_maximizers
          (Preference.ofUtility (cellUtility prior signal u i r))).mp (h r hr)
        have hrev : cellUtility prior signal u i r (best i r) ≤
          cellUtility prior signal u i r (policy r) := hmax.2 _ ((hb i r).1)
        have he : cellUtility prior signal u i r (best i r) =
            cellUtility prior signal u i r (policy r) :=
          le_antisymm hrev (hbest r _ (hp r))
        simp [g, he]
      · have hz : mass prior signal r = 0 :=
          le_antisymm (le_of_not_gt hr) (prior.probEvent_nonneg _)
        simp [g, hz]
    rw [hsum] at hs
    exact (sub_eq_zero.mp hs).symm

/-- A common policy attains every individual benchmark if and only if every
positive report admits one action common to all individual maximizing sets. -/
theorem simultaneous_optima_iff (prior : FinDist Ω) (signal : Ω → R)
    (u : I → Ω → A → ℝ) {F : Set A} (hne : F.Nonempty)
    {best : I → R → A} (hb : IndividualOptima prior signal u F best) :
    (∃ policy : R → A, (∀ r, policy r ∈ F) ∧
      ∀ i, policyValue prior signal u i policy = policyValue prior signal u i (best i)) ↔
    ∀ r, 0 < mass prior signal r → ∃ a ∈ F, ∀ i,
      a ∈ Choice.maximizers (Preference.ofUtility (cellUtility prior signal u i r)) F := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ r hr
    exact ⟨p r, hp r, fun i ↦ (regret_zero_iff prior signal u hb i p hp).mp (h i) r hr⟩
  · intro h
    obtain ⟨a₀, ha₀⟩ := hne
    let p : R → A := fun r ↦ if hr : 0 < mass prior signal r then
      Classical.choose (h r hr) else a₀
    have hp (r : R) : p r ∈ F := by
      by_cases hr : 0 < mass prior signal r
      · simpa only [p, dite_eq_left hr] using (Classical.choose_spec (h r hr)).1
      · simpa only [p, dite_eq_right hr] using ha₀
    refine ⟨p, hp, fun i ↦ (regret_zero_iff prior signal u hb i p hp).mpr ?_⟩
    intro r hr
    simpa only [p, dite_eq_left hr] using (Classical.choose_spec (h r hr)).2 i

/-- Any deterministic coarse report policy is replicated by its fine-report composition. -/
theorem policyValue_refines {S : Type*} [Fintype S] [DecidableEq S]
    (prior : FinDist Ω) (fine : Ω → R) (coarse : Ω → S) (forget : R → S)
    (h : ∀ ω, coarse ω = forget (fine ω)) (u : I → Ω → A → ℝ)
    (policy : S → A) (i : I) :
    policyValue prior fine u i (policy ∘ forget) = policyValue prior coarse u i policy := by
  simp only [policyValue_eq_expect, Function.comp_apply, h]

section Stochastic

variable [Fintype A]

/-- Ex ante utility under a stochastic experiment and randomized action policy. -/
noncomputable def kernelValue (prior : FinDist Ω) (experiment : Ω → FinDist R)
    (u : I → Ω → A → ℝ) (i : I) (policy : R → FinDist A) : ℝ :=
  prior.expect (fun ω ↦ (FinDist.finMixture (experiment ω) policy).expect (u i ω))

omit [DecidableEq R] in
/-- A stochastic garbling can be simulated using randomization after the fine report.
The same simulated policy preserves the payoff of every agent, not merely a scalar objective. -/
theorem kernelValue_garbling {S : Type*} [Fintype S]
    (prior : FinDist Ω) (fine : Ω → FinDist R) (garble : R → FinDist S)
    (u : I → Ω → A → ℝ) (policy : S → FinDist A) (i : I) :
    kernelValue prior
        fine u i (fun r ↦ FinDist.finMixture (garble r) policy) =
      kernelValue prior (fun ω ↦ FinDist.finMixture (fine ω) garble) u i policy := by
  unfold kernelValue
  simp_rw [← FinDist.finMixture_assoc]

omit [Fintype R] [DecidableEq R] in
/-- Mixing coarse feasible action policies cannot introduce an action outside the common menu. -/
theorem garbling_feasible {S : Type*} [Fintype S] (garble : R → FinDist S)
    (policy : S → FinDist A) (F : Set A)
    (h : ∀ s a, a ∉ F → (policy s).pmf a = 0) :
    ∀ r a, a ∉ F → (FinDist.finMixture (garble r) policy).pmf a = 0 := by
  intro r a ha
  rw [FinDist.finMixture_pmf]
  exact Finset.sum_eq_zero (fun s _ ↦ by rw [h s a ha, mul_zero])

end Stochastic
end MathEconLib.Welfare.PublicInformation
