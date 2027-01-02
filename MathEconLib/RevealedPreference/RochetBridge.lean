/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.AfriatGeometry
public import MathEconLib.Mechanism.CyclicMonotonicity
import Mathlib.Tactic.Linarith

/-!
# Afriat support certificates as Rochet payment certificates

For fixed Afriat multipliers, view observations as reports and bundles as outcomes.
The report type's valuation is the negative of its own multiplier-scaled expenditure.
A truthful payment is the negative of the observed utility. This is a cardinal
quasilinear translation, not a claim that arbitrary ordinal budget preferences
are strategic types, or that a feasible choice reveals its marginal utility of income.

The native Afriat geometry (Victor H. Aguiar) supplies a finite concave envelope,
and the native Rochet theorem (Arthur Freitas Ramos, David Barros Hulak and
Ruy Jose Guerra Barretto de Queiroz) supplies the exact cycle condition.
-/

@[expose] public section

namespace MathEconLib.RevealedPreference

open MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {L : ℕ} {T : Type*}

/-- The aligned cardinal valuation is negative multiplier-scaled expenditure of a bundle. -/
def expenditureValue (lam : T → ℝ) (p : T → Bundle L) (t : T) (x : Bundle L) : ℝ :=
  -(lam t * dot (p t) x)

/-- The arc loss equals the Afriat support increment from the true observation to a report. -/
theorem expenditure_misreportLoss (lam : T → ℝ) (p q : T → Bundle L) (s t : T) :
    misreportLoss (expenditureValue lam p) q s t =
      lam t * (dot (p t) (q s) - dot (p t) (q t)) := by
  unfold misreportLoss expenditureValue
  ring

/-- Afriat inequalities are exactly truthful payment constraints with payment equal to
negative utility and the same multiplier-scaled costs on both sides. -/
theorem afriat_iff_truthful_payment (U lam : T → ℝ) (p q : T → Bundle L) :
    AfriatInequalities U lam p q ↔
      ∀ t s, expenditureValue lam p t (q s) - (-U s) ≤
        expenditureValue lam p t (q t) - (-U t) := by
  constructor
  · intro h t s
    have hst := h s t
    unfold globalAfriatSupport at hst
    unfold expenditureValue
    linarith
  · intro h s t
    have hst := h t s
    unfold expenditureValue at hst
    unfold globalAfriatSupport
    linarith

/-- For the fixed multiplier-scaled cost array, feasibility of native Afriat levels
is equivalent to native Rochet cyclic monotonicity, without a finiteness hypothesis. -/
theorem exists_afriat_iff_cyclicallyMonotone (lam : T → ℝ) (p q : T → Bundle L) :
    (∃ U : T → ℝ, AfriatInequalities U lam p q) ↔
      CyclicallyMonotone (expenditureValue lam p) q := by
  rw [← exists_payment_iff_cyclicallyMonotone]
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨fun t => -U t, (afriat_iff_truthful_payment U lam p q).1 hU⟩
  · rintro ⟨pay, hpay⟩
    refine ⟨fun t => -pay t, (afriat_iff_truthful_payment _ lam p q).2 ?_⟩
    simpa only [neg_neg] using hpay

/-- Two observations of the very same bundle must have the same certified utility.
Thus their corresponding truthful payments agree even if prices or multipliers differ. -/
theorem afriat_levels_eq_of_bundle_eq (U lam : T → ℝ) (p q : T → Bundle L)
    (h : AfriatInequalities U lam p q) {s t : T} (hst : q s = q t) :
    U s = U t := by
  have ha := h s t
  have hb := h t s
  unfold globalAfriatSupport at ha hb
  rw [hst, sub_self, mul_zero, add_zero] at ha
  rw [← hst, sub_self, mul_zero, add_zero] at hb
  exact le_antisymm ha hb

/-- The native finite envelope implements the observed choice against *every* bundle
at its own scaled expenditure, not just against reports of observed bundles. -/
theorem afriatEnvelope_quasilinear [Fintype T] [Nonempty T]
    (U lam : T → ℝ) (p q : T → Bundle L)
    (h : AfriatInequalities U lam p q) (t : T) (x : Bundle L) :
    globalAfriatUtility U lam p q x + expenditureValue lam p t x ≤
      globalAfriatUtility U lam p q (q t) + expenditureValue lam p t (q t) := by
  have hs := globalAfriatUtility_le_support U lam p q t x
  unfold globalAfriatSupport at hs
  rw [globalAfriatUtility_eq_observed U lam p q h t]
  unfold expenditureValue
  linarith

/-- An all-bundle quasilinear rationalization at aligned costs induces exactly
the support inequalities on the observed utility levels. -/
theorem afriat_of_global_quasilinear (lam : T → ℝ) (p q : T → Bundle L)
    (u : Utility L) (h : ∀ t x, u x + expenditureValue lam p t x ≤
      u (q t) + expenditureValue lam p t (q t)) :
    AfriatInequalities (fun t => u (q t)) lam p q := by
  intro s t
  have hs := h t (q s)
  unfold expenditureValue at hs
  unfold globalAfriatSupport
  linarith

/-- Finite cyclical monotonicity at aligned costs is equivalent to existence
of a continuous concave utility whose net value is globally maximized at
each observation. The envelope provides the forward witness. -/
theorem cyclicallyMonotone_iff_global_quasilinear [Finite T] [Nonempty T]
    (lam : T → ℝ) (p q : T → Bundle L) :
    CyclicallyMonotone (expenditureValue lam p) q ↔
      ∃ u : Utility L, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
        ∀ t x, u x + expenditureValue lam p t x ≤
          u (q t) + expenditureValue lam p t (q t) := by
  let _ : Fintype T := Fintype.ofFinite T
  constructor
  · intro h
    obtain ⟨U, hU⟩ := (exists_afriat_iff_cyclicallyMonotone lam p q).2 h
    exact ⟨globalAfriatUtility U lam p q,
      globalAfriatUtility_continuous U lam p q,
      globalAfriatUtility_concaveOn U lam p q,
      afriatEnvelope_quasilinear U lam p q hU⟩
  · rintro ⟨u, _, _, hu⟩
    exact (exists_afriat_iff_cyclicallyMonotone lam p q).1
      ⟨fun t => u (q t), afriat_of_global_quasilinear lam p q u hu⟩

/-- For positive known multipliers on a native consumer dataset, the exact
cycle certificate also supplies a strictly increasing, continuous concave
budget-rationalizing utility. No converse about generic ordinal utility is asserted. -/
theorem budget_rationalization_of_scaled_cycles [Finite T] [Nonempty T]
    (D : Dataset L T) (lam : T → ℝ) (hpos : PositiveMultipliers lam)
    (h : CyclicallyMonotone (expenditureValue lam D.price) D.choice) :
    ∃ u : Utility L, Continuous u ∧ ConcaveOn ℝ Set.univ u ∧
      StrictlyIncreasing u ∧ UtilityRationalizes D u := by
  let _ : Fintype T := Fintype.ofFinite T
  obtain ⟨U, hU⟩ := (exists_afriat_iff_cyclicallyMonotone lam D.price D.choice).2 h
  exact ⟨globalAfriatUtility U lam D.price D.choice,
    globalAfriatUtility_continuous U lam D.price D.choice,
    globalAfriatUtility_concaveOn U lam D.price D.choice,
    globalAfriatUtility_strictlyIncreasing U lam D.price D.choice D.price_pos hpos,
    globalAfriatUtility_rationalizes D U lam hU hpos⟩

end MathEconLib.RevealedPreference
