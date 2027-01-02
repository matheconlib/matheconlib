/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Matching.Classical.Marriage.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# The participant-count cost of one-sided marriage improvements

Kominers's native opposition-of-interests result already shows that a
proposal which weakly improves all men over a stable matching cannot
improve any woman. This example counts the strict changes.

Every strictly gaining man's proposed partner strictly loses, and these
partners are distinct. If the proposed matching is individually rational
for women, each strictly losing woman's original partner strictly gains.
The two opposite injective maps imply equal finite participant counts.
Without women's individual rationality the first inequality holds but
equality can fail.

This is a comparison of ordinal strict changes, not cardinal utility,
monetary compensation or a claim that the alternative is stable. The
classical all-agent Pareto result and the stable-specific man-optimal
result already have their own native interfaces and are not duplicated.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.MarriageGainLoss

open MathEconLib.Matching Function

variable {M W : Type*} (mkt : MarriageMarket M W)

/-- A strict gainer must have a new partner, and this actual partner
strictly loses relative to the stable matching. -/
theorem gainer_has_losing_partner {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hmen : mkt.MenWeaklyPrefer ν μ)
    (m : M) (hg : mkt.ltM m (μ m) (ν m)) :
    ∃ w, ν m = some w ∧ mkt.ltW w (ν.symm w) (μ.symm w) := by
  have hex : ∃ w, ν m = some w := by
    cases hm : ν m with
    | none =>
      let := mkt.prefM m
      have hi : mkt.leM m none (μ m) := hμ.1.1 m
      have hg' : mkt.ltM m (μ m) none := by simpa only [hm] using hg
      exact (not_lt_of_ge hi hg').elim
    | some w => exact ⟨w, rfl⟩
  obtain ⟨w, hm⟩ := hex
  have hw : ν.symm w = some m := ν.eq_some_iff.mpr hm
  have hle := mkt.womenWeaklyPrefer_of_menWeaklyPrefer hμ hmen w
  have hne : ν.symm w ≠ μ.symm w := by
    intro he
    have hμw : μ.symm w = some m := he.symm.trans hw
    have hμm : μ m = some w := μ.eq_some_iff.mp hμw
    let := mkt.prefM m
    exact (ne_of_lt hg) (hμm.trans hm.symm)
  let := mkt.prefW w
  exact ⟨w, hm, lt_of_le_of_ne hle hne⟩

/-- If the proposal is individually rational for women, each strictly
losing woman has an old partner who strictly gains. -/
theorem loser_has_gaining_old_partner {μ ν : M ≃. W}
    (hir : mkt.IndividuallyRationalW ν) (hmen : mkt.MenWeaklyPrefer ν μ)
    (w : W) (hl : mkt.ltW w (ν.symm w) (μ.symm w)) :
    ∃ m, μ.symm w = some m ∧ mkt.ltM m (μ m) (ν m) := by
  have hex : ∃ m, μ.symm w = some m := by
    cases hw : μ.symm w with
    | none =>
      let := mkt.prefW w
      have hi : mkt.leW w none (ν.symm w) := hir w
      have hl' : mkt.ltW w (ν.symm w) none := by simpa only [hw] using hl
      exact (not_lt_of_ge hi hl').elim
    | some m => exact ⟨m, rfl⟩
  obtain ⟨m, hw⟩ := hex
  have hm : μ m = some w := μ.eq_some_iff.mp hw
  have hne : μ m ≠ ν m := by
    intro he
    have hνm : ν m = some w := he.symm.trans hm
    have hνw : ν.symm w = some m := ν.eq_some_iff.mpr hνm
    let := mkt.prefW w
    exact (ne_of_lt hl) (hνw.trans hw.symm)
  let := mkt.prefM m
  exact ⟨m, hw, lt_of_le_of_ne (hmen m) hne⟩

/-- The proposed partner defines an injective map from strict gainers
to strict losers. The witness records the actual proposed assignment. -/
theorem gain_injects_into_loss {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hmen : mkt.MenWeaklyPrefer ν μ) :
    ∃ f : {m // mkt.ltM m (μ m) (ν m)} → {w // mkt.ltW w (ν.symm w) (μ.symm w)},
      Injective f ∧ ∀ m, ν m.1 = some (f m).1 := by
  classical
  have hex (m : {m // mkt.ltM m (μ m) (ν m)}) :=
    gainer_has_losing_partner mkt hμ hmen m.1 m.2
  let f : {m // mkt.ltM m (μ m) (ν m)} → {w // mkt.ltW w (ν.symm w) (μ.symm w)} :=
    fun m => ⟨(hex m).choose, (hex m).choose_spec.2⟩
  have hf (m : {m // mkt.ltM m (μ m) (ν m)}) : ν m.1 = some (f m).1 :=
    (hex m).choose_spec.1
  refine ⟨f, ?_, hf⟩
  intro a b h
  have ha := ν.eq_some_iff.mpr (hf a)
  have hb := ν.eq_some_iff.mpr (hf b)
  rw [h] at ha
  exact Subtype.ext (Option.some.inj (ha.symm.trans hb))

/-- Under women's individual rationality the old partner supplies the
reverse injective map. It need not be the inverse partner assignment. -/
theorem loss_injects_into_gain {μ ν : M ≃. W}
    (hir : mkt.IndividuallyRationalW ν) (hmen : mkt.MenWeaklyPrefer ν μ) :
    ∃ f : {w // mkt.ltW w (ν.symm w) (μ.symm w)} → {m // mkt.ltM m (μ m) (ν m)},
      Injective f ∧ ∀ w, μ.symm w.1 = some (f w).1 := by
  classical
  have hex (w : {w // mkt.ltW w (ν.symm w) (μ.symm w)}) :=
    loser_has_gaining_old_partner mkt hir hmen w.1 w.2
  let f : {w // mkt.ltW w (ν.symm w) (μ.symm w)} → {m // mkt.ltM m (μ m) (ν m)} :=
    fun w => ⟨(hex w).choose, (hex w).choose_spec.2⟩
  have hf (w : {w // mkt.ltW w (ν.symm w) (μ.symm w)}) : μ.symm w.1 = some (f w).1 :=
    (hex w).choose_spec.1
  refine ⟨f, ?_, hf⟩
  intro a b h
  have ha := μ.eq_some_iff.mp (hf a)
  have hb := μ.eq_some_iff.mp (hf b)
  rw [h] at ha
  exact Subtype.ext (Option.some.inj (ha.symm.trans hb))

/-- At least as many women strictly lose as men strictly gain when
everyone on the men's side weakly improves over a stable matching. -/
theorem gain_count_le_loss_count [Finite W] {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hmen : mkt.MenWeaklyPrefer ν μ) :
    Nat.card {m // mkt.ltM m (μ m) (ν m)} ≤
      Nat.card {w // mkt.ltW w (ν.symm w) (μ.symm w)} := by
  obtain ⟨f, hf, _⟩ := gain_injects_into_loss mkt hμ hmen
  exact Nat.card_le_card_of_injective f hf

/-- Exact ordinal participant-count balance for a finite marriage market.
The proposed matching itself need not be stable. -/
theorem gain_count_eq_loss_count [Finite M] [Finite W] {μ ν : M ≃. W}
    (hμ : mkt.IsStableMatching μ) (hmen : mkt.MenWeaklyPrefer ν μ)
    (hir : mkt.IndividuallyRationalW ν) :
    Nat.card {m // mkt.ltM m (μ m) (ν m)} =
      Nat.card {w // mkt.ltW w (ν.symm w) (μ.symm w)} := by
  obtain ⟨f, hf, _⟩ := loss_injects_into_gain mkt hir hmen
  exact le_antisymm (gain_count_le_loss_count mkt hμ hmen)
    (Nat.card_le_card_of_injective f hf)

end MathEconLibExamples.MarriageGainLoss
