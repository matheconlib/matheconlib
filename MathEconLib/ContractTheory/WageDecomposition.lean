/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.FixedWage
public import MathEconLib.ContractTheory.RedundantSignal

/-!
# Three sources of excess wage cost

First insure the signal conditional on output, preserving incentives across all efforts.
Then insure the remaining output risk at the target effort. Only the first replacement
necessarily preserves incentives. The last term measures participation slack in wage units.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.Decision

namespace MathEconLib.ContractTheory.HiddenAction

variable {A X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P : A → FinDist X} {Q : X → FinDist Y} {u : ℝ → ℝ} {I : Set ℝ}
    {c : A → ℝ} {a : A} {outside b : ℝ} {w : X × Y → ℝ}

/-- Every participating contract admits an incentive-preserving output wage and a target
certainty equivalent. The excess over the reservation wage splits into the expected
conditional risk premium, the output risk premium and monetary rent, all nonnegative. -/
theorem Participates.exists_wage_decomposition
    (hp : Participates (jointSignal P Q) u c outside w a)
    (hI : Convex ℝ I) (hu : ContinuousOn u I) (hr : LotteryRiskAverse u I)
    (hm : StrictMonoOn u I) (hb : b ∈ I) (he : u b = outside + c a)
    (hw : ∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I) :
    ∃ (t : X → ℝ) (z : ℝ),
      (∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) ∧
      agentUtility P u c t = agentUtility (jointSignal P Q) u c w ∧
      IsCertaintyEquivalent u I (P a) t z ∧
      b ≤ z ∧ z ≤ (P a).expect t ∧ (P a).expect t ≤ (jointSignal P Q a).expect w ∧
      (jointSignal P Q a).expect w - b =
        (P a).expect (fun x ↦ (Q x).expect (w ∘ Prod.mk x) - t x) +
          ((P a).expect t - z) + (z - b) := by
  obtain ⟨t, ht, _, h⟩ := exists_redundantSignal_replacement P Q c hI hu hr hm hw
  have htI : ∀ x, 0 < (P a).pmf x → t x ∈ I := fun x _ ↦ (ht x).1
  obtain ⟨z, hz⟩ := exists_isCertaintyEquivalent hI hu (P a) htI
  have hp' := ((h a).2.1 outside).mpr hp
  have hbz : b ≤ z := by
    apply (hm.le_iff_le hb hz.1).mp
    rw [he, hz.2]
    exact le_sub_iff_add_le.mp hp'
  refine ⟨t, z, ht, agentUtility_jointSignal P Q c ht, hz, hbz,
    hz.le_expect hI hr hm htI, (h a).2.2, ?_⟩
  rw [← jointSignal_savings P Q a w t, sub_add_sub_cancel, sub_add_sub_cancel]

/-- A joint wage ties the reservation benchmark exactly when participation binds,
the insured output wage has zero Jensen gap, and every reached row has zero premium.
Unreached outputs are unrestricted by the equality test. -/
theorem Participates.joint_wage_eq_iff
    (hp : Participates (jointSignal P Q) u c outside w a)
    (hI : Convex ℝ I) (hr : LotteryRiskAverse u I) (hm : StrictMonoOn u I)
    (hb : b ∈ I) (he : u b = outside + c a)
    (hw : ∀ x y, 0 < (Q x).pmf y → w (x, y) ∈ I)
    {t : X → ℝ} (ht : ∀ x, IsCertaintyEquivalent u I (Q x) (w ∘ Prod.mk x) (t x)) :
    (jointSignal P Q a).expect w = b ↔
      (agentUtility P u c t a = outside ∧ (P a).expect (u ∘ t) = u ((P a).expect t)) ∧
      ∀ x, 0 < (P a).pmf x → t x = (Q x).expect (w ∘ Prod.mk x) := by
  have hp' : Participates P u c outside t a := by
    rw [Participates, agentUtility_jointSignal P Q c ht]
    exact hp
  have htI : ∀ x, 0 < (P a).pmf x → t x ∈ I := fun x _ ↦ (ht x).1
  have hle := fun x ↦ (ht x).le_expect hI hr hm (hw x)
  have hmin := hp'.le_expect_wage hI hr hm hb he htI
  rw [← hp'.expect_wage_eq_iff hI hr hm hb he htI, expect_jointSignal]
  constructor
  · intro h
    refine ⟨(((P a).expect_mono _ _ hle).trans h.le).antisymm hmin, fun x hx ↦ ?_⟩
    refine (hle x).antisymm (le_of_not_gt fun hlt ↦ ?_)
    have hs := (jointSignal_strict_savings_iff P Q (w := w) (t := t) a hle).mpr ⟨x, hx, hlt⟩
    rw [expect_jointSignal, h] at hs
    exact hs.not_ge hmin
  · rintro ⟨h, heq⟩
    exact ((P a).expect_mono_of_support _ _ fun x hx ↦
      (heq x (Finset.mem_filter.mp hx).2).ge).antisymm ((P a).expect_mono _ _ hle)
      |>.trans h

end MathEconLib.ContractTheory.HiddenAction
