/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Mechanism.Core.SolutionConcepts
public import MathEconLib.Probability.FinDist.ConditionalExpect
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Refining information before reporting in a fixed direct mechanism

An agent may observe only a signal of the true type profile before making a report.
The other agents' reports and the mechanism are held fixed as functions of the state.
A finer deterministic signal can implement every coarse reporting policy. The exact
utility improvement decomposes into weighted conditional gains from changing one
report per signal cell. Under dominant-strategy truthfulness, a signal revealing
the agent's own true type attains the fully informed upper bound.

This is a fixed-mechanism decision problem, not a change in equilibrium, mechanism
design or a revenue comparison. Values may be interdependent if native DSIC holds.

## References

* David Blackwell (1953), *Equivalent Comparisons of Experiments*.
* William Vickrey (1961), *Counterspeculation, Auctions, and Competitive Sealed Tenders*.
-/

@[expose] public section

open MathEconLib.Probability
open BigOperators

namespace MathEconLib.Mechanism.DirectMechanism.ReportRefinement

variable {I : Type*} {T : I → Type*} {O : Type*} [DecidableEq I]
variable {Ω : Type*} [Fintype Ω] {S F : Type*}
variable (E : QuasilinearEnvironment I T O) (M : DirectMechanism I T O) (i : I)
variable (truth reports : Ω → Profile T) (d : FinDist Ω)

/-- Statewise utility from replacing the agent's report, keeping all other reports fixed. -/
def reportUtility (ω : Ω) (t : T i) : ℝ :=
  E.utility M i (truth ω) (Function.update (reports ω) i t)

/-- The expected utility of a deterministic reporting policy, evaluated under the common
prior without changing the allocation or transfer rules. -/
noncomputable def policyValue (signal : Ω → S) (policy : S → T i) : ℝ :=
  d.expect fun ω ↦ reportUtility E M i truth reports ω (policy (signal ω))

/-- Ignore the extra information by applying the coarse reporting policy to the garbled
fine signal. -/
def liftPolicy {R : Type*} (garble : F → S) (policy : S → R) : F → R :=
  policy ∘ garble

/-- The lifted policy exactly preserves utility under deterministic garbling. -/
theorem value_lift (fine : Ω → F) (garble : F → S) (policy : S → T i) :
    policyValue E M i truth reports d fine (liftPolicy garble policy) =
      policyValue E M i truth reports d (garble ∘ fine) policy :=
  rfl

/-- A finite report menu and finite signal set admit an expected-utility maximizing policy. -/
theorem exists_optimalPolicy [Finite S] [Finite (T i)] [Nonempty (T i)] (signal : Ω → S) :
    ∃ π : S → T i, IsMaxOn (policyValue E M i truth reports d signal) Set.univ π := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (T i) := Fintype.ofFinite (T i)
  obtain ⟨π, _, hπ⟩ := Finset.exists_max_image (Finset.univ : Finset (S → T i))
    (policyValue E M i truth reports d signal) Finset.univ_nonempty
  refine ⟨π, ?_⟩
  rw [isMaxOn_iff]
  exact fun a _ ↦ hπ a (Finset.mem_univ a)

/-- The optimal policy under a refined signal earns at least as much as every coarse policy.
No incentive assumption is needed for this policy-set inclusion. -/
theorem coarse_le_refined (fine : Ω → F) (garble : F → S)
    (π : S → T i) {σ : F → T i}
    (hσ : IsMaxOn (policyValue E M i truth reports d fine) Set.univ σ) :
    policyValue E M i truth reports d (garble ∘ fine) π ≤
      policyValue E M i truth reports d fine σ := by
  rw [← value_lift E M i truth reports d fine garble π]
  exact (isMaxOn_iff.mp hσ) _ (Set.mem_univ _)

section Cells

variable [DecidableEq F]

/-- Gain from changing the report to `t` on exactly one fine signal cell, weighted by that
cell's prior mass. Null cells make zero contribution. -/
noncomputable def cellGain (fine : Ω → F) (π : F → T i) (z : F) (t : T i) : ℝ :=
  d.expect fun ω ↦ if fine ω = z then
    reportUtility E M i truth reports ω t - reportUtility E M i truth reports ω (π z)
    else 0

/-- The cell gain is precisely event mass times the conditional gain under MEL's totalized
conditional expectation, including zero-mass cells. -/
theorem cellGain_eq_conditional (fine : Ω → F) (π : F → T i) (z : F) (t : T i) :
    cellGain E M i truth reports d fine π z t =
      d.probEvent {ω | fine ω = z} *
      (d.conditionalOnOrSelf {ω | fine ω = z}).expect
        (fun ω ↦ reportUtility E M i truth reports ω t -
          reportUtility E M i truth reports ω (π z)) := by
  simpa only [cellGain, Set.mem_ofPred_eq, smul_eq_mul] using
    (d.probEvent_smul_expect_conditionalOnOrSelf {ω | fine ω = z}
      (fun ω ↦ reportUtility E M i truth reports ω t -
        reportUtility E M i truth reports ω (π z))).symm

/-- A null fine signal cell has no utility value, regardless of the totalized conditional
law on that cell. -/
theorem cellGain_zero_of_null (fine : Ω → F) (π : F → T i) (z : F) (t : T i)
    (h : d.probEvent {ω | fine ω = z} = 0) :
    cellGain E M i truth reports d fine π z t = 0 := by
  rw [cellGain_eq_conditional, h, zero_mul]

/-- Replacing exactly one signal-contingent report realizes its cell gain. -/
theorem value_update (fine : Ω → F) (π : F → T i) (z : F) (t : T i) :
    policyValue E M i truth reports d fine (Function.update π z t) -
      policyValue E M i truth reports d fine π = cellGain E M i truth reports d fine π z t := by
  unfold policyValue cellGain
  rw [← FinDist.expect_sub]
  congr 1
  funext ω
  by_cases h : fine ω = z
  · simp [h]
  · simp [h]

/-- The change from any fine reporting policy to another is exactly the sum of their
cellwise report-replacement gains. -/
theorem value_gap_eq_sum [Fintype F] (fine : Ω → F) (π σ : F → T i) :
    policyValue E M i truth reports d fine σ - policyValue E M i truth reports d fine π =
      ∑ z, cellGain E M i truth reports d fine π z (σ z) := by
  unfold policyValue cellGain
  rw [← FinDist.expect_sub]
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_eq_single (fine ω)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- A strictly improving fine reporting policy exists exactly when a single cell admits
a strictly positive weighted reporting gain. -/
theorem improves_iff [Finite F] (fine : Ω → F) (π : F → T i) :
    (∃ σ : F → T i, policyValue E M i truth reports d fine π <
      policyValue E M i truth reports d fine σ) ↔
      ∃ z t, 0 < cellGain E M i truth reports d fine π z t := by
  let _ : Fintype F := Fintype.ofFinite F
  constructor
  · rintro ⟨σ, hσ⟩
    by_contra! hn
    have hsum : ∑ z, cellGain E M i truth reports d fine π z (σ z) ≤ 0 :=
      Finset.sum_nonpos fun z _ ↦ hn z (σ z)
    rw [← value_gap_eq_sum E M i truth reports d fine π σ] at hsum
    linarith
  · rintro ⟨z, t, ht⟩
    refine ⟨Function.update π z t, ?_⟩
    rw [← value_update E M i truth reports d fine π z t] at ht
    linarith

/-- Characterize the strict value of finer information in terms of one alternative report on
one fine cell of the coarse policy's lift. When the coarse policy maximizes expected
utility, this is exactly strict improvement over optimal coarse utility. -/
theorem refinement_strict_iff [Finite F] (fine : Ω → F) (garble : F → S)
    (π : S → T i) {σ : F → T i}
    (hσ : IsMaxOn (policyValue E M i truth reports d fine) Set.univ σ) :
    policyValue E M i truth reports d (garble ∘ fine) π <
      policyValue E M i truth reports d fine σ ↔
      ∃ z t, 0 < cellGain E M i truth reports d fine (liftPolicy garble π) z t := by
  rw [← value_lift E M i truth reports d fine garble π]
  rw [← improves_iff E M i truth reports d fine (liftPolicy garble π)]
  constructor
  · intro h
    exact ⟨σ, h⟩
  · rintro ⟨τ, hτ⟩
    exact hτ.trans_le ((isMaxOn_iff.mp hσ) τ (Set.mem_univ τ))

end Cells

/-- In a DSIC mechanism, every signal-dependent report has expected utility at most the
fully informed truthful report, even if other agents' reports differ from their true types. -/
theorem value_le_truthful (hM : DirectMechanism.IsDSIC E M)
    (signal : Ω → S) (π : S → T i) :
    policyValue E M i truth reports d signal π ≤
      policyValue E M i truth reports d (fun ω ↦ truth ω i) id := by
  unfold policyValue
  refine d.expect_mono _ _ fun ω ↦ ?_
  have h := hM i (truth ω) (Function.update (reports ω) i (π (signal ω)))
  simpa only [reportUtility, id_eq, Function.update_idem] using h

/-- If the refined signal reveals the agent's own type, the truthful report policy attains
the fully informed bound and is optimal. No revelation of other agents' types is needed. -/
theorem truthful_optimal (hM : DirectMechanism.IsDSIC E M)
    (fine : Ω → F) (reveal : F → T i)
    (hreveal : ∀ ω, reveal (fine ω) = truth ω i) :
    IsMaxOn (policyValue E M i truth reports d fine) Set.univ reveal := by
  rw [isMaxOn_iff]
  intro π _
  have heq : policyValue E M i truth reports d fine reveal =
      policyValue E M i truth reports d (fun ω ↦ truth ω i) id := by
    unfold policyValue
    congr 1
    funext ω
    simp only [hreveal, id_eq]
  rw [heq]
  exact value_le_truthful E M i truth reports d hM fine π

end MathEconLib.Mechanism.DirectMechanism.ReportRefinement
end
