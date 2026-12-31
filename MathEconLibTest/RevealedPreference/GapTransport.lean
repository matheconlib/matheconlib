/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.RevealedPreference.GapTransport

/-! # Two-observation equality boundary of the coupled GARP certificate -/

namespace MathEconLibTest.RevealedPreference.GapTransport

open MathEconLib.RevealedPreference MathEconLib.Probability

private def prices (b : Bool) : Bundle 2 :=
  if b then ![1, 2] else ![2, 1]

private def oldChoice (b : Bool) : Bundle 2 :=
  if b then ![0, 1] else ![1, 0]

private noncomputable def newChoice (_b : Bool) : Bundle 2 := ![1 / 2, 1 / 2]

private def oldData : Dataset 2 Bool where
  price := prices
  choice := oldChoice
  price_pos b i := by cases b <;> fin_cases i <;> norm_num [prices]
  choice_nonneg b i := by cases b <;> fin_cases i <;> norm_num [oldChoice]

private noncomputable def newData : Dataset 2 Bool where
  price := prices
  choice := newChoice
  price_pos := oldData.price_pos
  choice_nonneg _ i := by fin_cases i <;> norm_num [newChoice]

private theorem old_gaps :
    expenditureGap oldData false true = 1 ∧ expenditureGap oldData true false = 1 := by
  constructor <;> norm_num [expenditureGap, oldData, prices, oldChoice, dot, dotProduct,
    Fin.sum_univ_two]

/-- Both directed old expenditures are strictly revealed preferred. -/
theorem original_violation : ¬ GARP oldData := by
  intro h
  have hf := (directlyRevealedPreferred_iff_expenditureGap_nonneg oldData false true).2
    (by rw [old_gaps.1]; norm_num)
  have hb := (strictlyCheaperAt_iff_expenditureGap_pos oldData true false).2
    (by rw [old_gaps.2]; norm_num)
  exact h false true (directlyRevealedPreferred_revealedPreferred _ _ hf) hb

/-- The perturbed choices coincide, so GARP holds. -/
theorem repaired_garp : GARP newData := by
  intro s t _h
  unfold StrictlyCheaperAt
  change ¬ dot (prices t) (newChoice s) < dot (prices t) (newChoice t)
  simp [newChoice]

/-- The exact paid boundary is a charge of one and a drift of one. Strictness
cannot be replaced by a weak inequality at the closing edge. -/
theorem joint_charge_attains :
    gapTransport (FinDist.pure ((), ())) (oldData.price true)
      (fun (_ : Unit) => oldData.choice) (fun (_ : Unit) => newData.choice) true false = 1 ∧
    |expenditureGap oldData true false - expenditureGap newData true false| = 1 := by
  have hz : expenditureGap newData true false = 0 := by
    simp [expenditureGap, newData, newChoice]
  constructor
  · rw [gapTransport, FinDist.expect_pure]
    change |expenditureGap oldData true false - expenditureGap newData true false| = 1
    rw [old_gaps.2, hz]
    norm_num
  · rw [old_gaps.2, hz]
    norm_num

end MathEconLibTest.RevealedPreference.GapTransport
