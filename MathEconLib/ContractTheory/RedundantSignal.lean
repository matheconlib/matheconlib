/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.HiddenAction
public import MathEconLib.Decision.CertaintyEquivalent
public import MathEconLib.Probability.FinDist.Map

/-!
# Removing a redundant wage signal

The principal observes output and a signal whose conditional law given output is common to
all efforts. Paying a certainty equivalent for each output preserves the agent's entire
utility function over efforts. A risk-neutral principal saves exactly the expected conditional
risk premium. Strict savings require a positive premium at some output reached by the effort.

Rows are supplied even for outputs impossible under a particular effort. No conditioning
on null events or finite enumeration of efforts is needed.

## References

* Mas-Colell, Whinston and Green (1995), *Microeconomic Theory*, §14.B, pp. 487–488.
* Related independent-signal results by the KrepsFoundations contributors in
  LeanEconomics/LeanMicroeconomics, MWGPrincipalAgent/Signal.lean. This finite proof uses
  MathEconLib's mixture and certainty-equivalent lemmas.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.ContractTheory.HiddenAction

variable {A X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : A → FinDist X) (Q : X → FinDist Y)

/-- Joint observation law with an effort-independent signal row at each output. -/
noncomputable def jointSignal (a : A) : FinDist (X × Y) :=
  (P a).finMixture fun x ↦ (Q x).map (Prod.mk x)

/-- The joint observation law draws the output under effort `a` and then the signal from
the row for that output. -/
theorem jointSignal_eq_jointLaw (a : A) : jointSignal P Q a = FinDist.jointLaw (P a) Q := by
  apply FinDist.ext
  rintro ⟨x, y⟩
  rw [jointSignal, FinDist.finMixture_pmf, FinDist.jointLaw_pmf, Finset.sum_eq_single x]
  · simp [FinDist.map_apply, Finset.filter_eq']
  · intro x' _ hx'
    simp [FinDist.map_apply, hx']
  · simp

/-- Evaluate a joint payment by first averaging within output rows. -/
theorem expect_jointSignal (a : A) (w : X × Y → ℝ) :
    (jointSignal P Q a).expect w = (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x)) := by
  rw [jointSignal_eq_jointLaw]
  exact FinDist.expect_jointLaw (P a) Q w

variable {u : ℝ → ℝ} {I : Set ℝ} {w : X × Y → ℝ} {t : X → ℝ}

/-- One row replacement works simultaneously for every effort and cost function. -/
theorem agentUtility_jointSignal (c : A → ℝ)
    (ht : ∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) :
    agentUtility P u c t = agentUtility (jointSignal P Q) u c w := by
  funext a
  rw [agentUtility, agentUtility, expect_jointSignal]
  exact congrArg (· - c a) (congrArg (P a).expect (funext fun x ↦ (ht x).2))

/-- Expected wage savings are the expected row risk premium. -/
theorem jointSignal_savings (a : A) (w : X × Y → ℝ) (t : X → ℝ) :
    (jointSignal P Q a).expect w - (P a).expect t =
      (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x) - t x) := by
  rw [expect_jointSignal, FinDist.expect_sub]

/-- With weak savings in every row, strict savings occur exactly when some output
of positive probability has a strictly positive wage reduction. -/
theorem jointSignal_strict_savings_iff (a : A)
    (hle : ∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) :
    (P a).expect t < (jointSignal P Q a).expect w ↔
      ∃ x, 0 < (P a).pmf x ∧ t x < (Q x).expect (w ∘ Prod.mk x) := by
  rw [expect_jointSignal]
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge ((P a).expect_mono_of_support _ _ fun x hx ↦
      hn x (Finset.mem_filter.mp hx).2)
  · rintro ⟨x, hx, h⟩
    simp only [FinDist.expect_eq_sum, smul_eq_mul]
    exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) ((P a).nonneg i))
      ⟨x, Finset.mem_univ _, mul_lt_mul_of_pos_left h hx⟩

/-- A feasible output-only wage preserves weak IC and participation at every outside option
and weakly reduces expected wages under every effort. Only supported signal wages matter. -/
theorem exists_redundantSignal_replacement (c : A → ℝ) (hI : Convex ℝ I)
    (hu : ContinuousOn u I) (hra : LotteryRiskAverse u I) (hm : StrictMonoOn u I)
    (hw : ∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I) :
    ∃ t : X → ℝ, (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) ∧
      (∀ x, t x ≤ (Q x).expect (w ∘ Prod.mk x)) ∧
      ∀ a, (EffortIC P u c t a ↔ EffortIC (jointSignal P Q) u c w a) ∧
        (∀ outside, Participates P u c outside t a ↔
          Participates (jointSignal P Q) u c outside w a) ∧
        (P a).expect t ≤ (jointSignal P Q a).expect w := by
  choose t ht using fun x ↦
    exists_isCertaintyEquivalent hI hu (Q x) (x := w ∘ Prod.mk x) (hw x)
  have hle := fun x ↦ (ht x).le_expect hI hra hm (hw x)
  refine ⟨t, ht, hle, fun a ↦ ?_⟩
  have he := agentUtility_jointSignal P Q c ht
  refine ⟨by rw [effortIC_iff, effortIC_iff, he], fun outside ↦ ?_, ?_⟩
  · rw [Participates, Participates, he]
  · rw [expect_jointSignal]
    exact (P a).expect_mono _ _ hle

end MathEconLib.ContractTheory.HiddenAction
