/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.DeferredAcceptanceComputable
public import MathEconLib.Probability.FinDist.ConditionalOn

/-!
# Stable matching under finite public information

A fixed matching is robust if it is classically stable in every positive-mass
market. A public report may select one such matching per information cell.
For stochastic experiments, stability is required at all supported
state/report pairs. Garbling cannot create feasibility: a robust policy for
a garbled experiment yields a deterministic policy for the finer experiment.

Uses the existing marriage market and finite distributions. These are ex post
stability constraints, not interim blocking, Bayesian incentives, or a
cardinal value-of-information theorem.
-/

@[expose] public section

namespace MathEconLib.Matching.MarriageMarket.InformationStability

open MathEconLib.Probability

variable {Ω M W R S : Type*} [Fintype Ω]

/-- A common matching is stable in every state having positive prior mass. -/
def PooledStable (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (μ : M ≃. W) : Prop :=
  ∀ ω, 0 < prior.pmf ω → (markets ω).IsStableMatching μ

/-- A fixed matching is stable on the positive-mass states of one report. -/
def CellStable (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (signal : Ω → R) (r : R) (μ : M ≃. W) : Prop :=
  ∀ ω, 0 < prior.pmf ω → signal ω = r → (markets ω).IsStableMatching μ

/-- A deterministic public signal can choose a matching after the report. -/
def ReportStable (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (signal : Ω → R) (policy : R → M ≃. W) : Prop :=
  ∀ ω, 0 < prior.pmf ω → (markets ω).IsStableMatching (policy (signal ω))

/-- Support inclusion preserves pooled stability. The actual positive
probabilities do not matter for this ex post test. -/
theorem pooledStable_of_support_subset (markets : Ω → MarriageMarket M W)
    (p q : FinDist Ω) {μ : M ≃. W}
    (hs : ∀ ω, 0 < q.pmf ω → 0 < p.pmf ω)
    (h : PooledStable markets p μ) : PooledStable markets q μ :=
  fun ω hω => h ω (hs ω hω)

/-- A pooled stable matching can simply be retained after any public report. -/
theorem pooledStable_reportStable (markets : Ω → MarriageMarket M W)
    (prior : FinDist Ω) (signal : Ω → R) {μ : M ≃. W}
    (h : PooledStable markets prior μ) : ReportStable markets prior signal (fun _ => μ) :=
  h

/-- The supported state/report pairs characterize reportwise stability. -/
theorem reportStable_iff_cells (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (signal : Ω → R) (policy : R → M ≃. W) :
    ReportStable markets prior signal policy ↔
      ∀ r, CellStable markets prior signal r (policy r) := by
  constructor
  · intro h r ω hp he
    rw [← he]
    exact h ω hp
  · intro h ω hp
    exact h (signal ω) ω hp rfl

/-- Exact feasibility test: choose one common stable matching in each
report cell. Unreached reports impose no constraints. -/
theorem exists_reportStable_iff (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (signal : Ω → R) :
    (∃ policy, ReportStable markets prior signal policy) ↔
      ∀ r, ∃ μ, CellStable markets prior signal r μ := by
  constructor
  · rintro ⟨policy, h⟩ r
    exact ⟨policy r, (reportStable_iff_cells markets prior signal policy).mp h r⟩
  · intro h
    classical
    choose policy hp using h
    exact ⟨policy, (reportStable_iff_cells markets prior signal policy).mpr hp⟩

/-- A deterministic refinement can simulate the coarser report policy. -/
theorem reportStable_refines (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (fine : Ω → R) (coarse : Ω → S) (forget : R → S) (policy : S → M ≃. W)
    (hrefine : ∀ ω, coarse ω = forget (fine ω))
    (h : ReportStable markets prior coarse policy) :
    ReportStable markets prior fine (policy ∘ forget) := by
  intro ω hp
  change (markets ω).IsStableMatching (policy (forget (fine ω)))
  rw [← hrefine ω]
  exact h ω hp

/-- Positive-mass conditioning retains exactly the positive-mass states
inside the conditioning event. Uses the native finite conditional law. -/
theorem conditional_positive_iff (prior : FinDist Ω) (E : Set Ω)
    [DecidablePred (· ∈ E)] (hpos : 0 < prior.probEvent E) (ω : Ω) :
    0 < (prior.conditionalOn E hpos).pmf ω ↔ ω ∈ E ∧ 0 < prior.pmf ω := by
  change 0 < (prior.conditionalOn E hpos) ω ↔ _
  rw [prior.conditionalOn_apply, prior.condProb_eq_ite]
  by_cases hE : ω ∈ E
  · rw [ite_eq_left ⟨hE, hpos⟩, and_iff_right hE]
    exact div_pos_iff_of_pos_right hpos
  · rw [ite_eq_right (fun h => hE h.1)]
    simp [hE]

/-- Robust stability on a posterior cell is precisely the restriction of
the original ex post constraints to that event. -/
theorem pooledStable_conditional_iff (markets : Ω → MarriageMarket M W)
    (prior : FinDist Ω) (E : Set Ω) [DecidablePred (· ∈ E)]
    (hpos : 0 < prior.probEvent E) (μ : M ≃. W) :
    PooledStable markets (prior.conditionalOn E hpos) μ ↔
      ∀ ω ∈ E, 0 < prior.pmf ω → (markets ω).IsStableMatching μ := by
  constructor
  · intro h ω hE hp
    exact h ω ((conditional_positive_iff prior E hpos ω).mpr ⟨hE, hp⟩)
  · intro h ω hp
    obtain ⟨hE, hprior⟩ := (conditional_positive_iff prior E hpos ω).mp hp
    exact h ω hE hprior

/-- Conditioning changes probabilities but cannot invalidate a pooled
stable assignment. -/
theorem pooledStable_conditional (markets : Ω → MarriageMarket M W)
    (prior : FinDist Ω) (E : Set Ω) [DecidablePred (· ∈ E)]
    (hpos : 0 < prior.probEvent E) (μ : M ≃. W)
    (h : PooledStable markets prior μ) :
    PooledStable markets (prior.conditionalOn E hpos) μ :=
  (pooledStable_conditional_iff markets prior E hpos μ).mpr (fun ω _ hp => h ω hp)

/-- Stable policies exist exactly when every positive-mass conditional
report law admits a pooled stable matching. No assumption is made on
reports of zero probability. -/
theorem exists_reportStable_iff_conditional (markets : Ω → MarriageMarket M W)
    (prior : FinDist Ω) [DecidableEq R] (signal : Ω → R) :
    (∃ policy, ReportStable markets prior signal policy) ↔
      ∀ r (hr : 0 < prior.probEvent {ω | signal ω = r}), ∃ μ,
        PooledStable markets (prior.conditionalOn {ω | signal ω = r} hr) μ := by
  constructor
  · rintro ⟨policy, h⟩ r hr
    exact ⟨policy r, (pooledStable_conditional_iff markets prior _ hr _).mpr
      (fun ω hcell hp => by
        change signal ω = r at hcell
        rw [← hcell]
        exact h ω hp)⟩
  · intro h
    classical
    let policy : R → M ≃. W := fun r =>
      if hr : 0 < prior.probEvent {ω | signal ω = r} then Classical.choose (h r hr) else ⊥
    refine ⟨policy, fun ω hp => ?_⟩
    have hr : 0 < prior.probEvent {w | signal w = signal ω} :=
      hp.trans_le (prior.pmf_le_probEvent {w | signal w = signal ω}
        (show ω ∈ {w | signal w = signal ω} from rfl))
    have hpost := Classical.choose_spec (h (signal ω) hr)
    have hcell := (pooledStable_conditional_iff markets prior _ hr _).mp hpost ω rfl hp
    simpa only [policy, dite_eq_left hr] using hcell

section Stochastic

variable [Fintype R] [Fintype S]

/-- An experiment is a native finite conditional signal law. A policy is
robust at every supported state-report pair, not only in expectation. -/
def KernelStable (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (experiment : Ω → FinDist R) (policy : R → M ≃. W) : Prop :=
  ∀ ω, 0 < prior.pmf ω → ∀ r, 0 < (experiment ω).pmf r →
    (markets ω).IsStableMatching (policy r)

/-- Feasibility is monotone under finite stochastic garbling. A finer
policy can be chosen deterministic by choosing a positive garbled report
for each fine report. This uses the actual finite mixture kernel. -/
theorem exists_kernelStable_of_garbling (markets : Ω → MarriageMarket M W)
    (prior : FinDist Ω) (fine : Ω → FinDist R) (garble : R → FinDist S)
    (h : ∃ policy, KernelStable markets prior
      (fun ω => FinDist.finMixture (fine ω) garble) policy) :
    ∃ policy, KernelStable markets prior fine policy := by
  classical
  obtain ⟨policy, hp⟩ := h
  choose pick hpos using (fun r => (garble r).exists_pmf_pos)
  refine ⟨policy ∘ pick, fun ω hω r hr => ?_⟩
  apply hp ω hω (pick r)
  rw [FinDist.finMixture_pmf]
  exact (mul_pos hr (hpos r)).trans_le
    (Finset.single_le_sum (fun j _ => mul_nonneg ((fine ω).nonneg j)
      ((garble j).nonneg (pick r))) (Finset.mem_univ r))

end Stochastic

/-- Deterministic observations are the pure-kernel specialization. -/
theorem pure_kernelStable_iff [Fintype R] [DecidableEq R]
    (markets : Ω → MarriageMarket M W) (prior : FinDist Ω)
    (signal : Ω → R) (policy : R → M ≃. W) :
    KernelStable markets prior (fun ω => FinDist.pure (signal ω)) policy ↔
      ReportStable markets prior signal policy := by
  constructor
  · intro h ω hp
    exact h ω hp (signal ω) (by rw [FinDist.pure_pmf_self]; exact zero_lt_one)
  · intro h ω hp r hr
    have he : signal ω = r := by
      by_contra hne
      rw [FinDist.pure_pmf_of_ne hne] at hr
      exact (lt_irrefl _ hr)
    subst r
    exact h ω hp

/-- Full revelation has a robust policy given by the actual existing
Gale–Shapley algorithm, rather than an abstract matching selector. -/
theorem revealed_galeShapley [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (markets : Ω → MarriageMarket M W) (prior : FinDist Ω) :
    ReportStable markets prior id (fun ω => (markets ω).galeShapleyComputable) :=
  fun ω _ => (markets ω).stable_galeShapleyComputable

end MathEconLib.Matching.MarriageMarket.InformationStability
