/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib.Matching

/-!
# Admissible deviations from the matching umbrella

The contracts and classical marriage report types both use the same condition on a deviation.
A joint admissibility restriction can exclude a single update even when outsiders' reports agree.
-/

namespace MathEconLibTest.Matching.CoalitionalDeviation

open MathEconLib.Matching MathEconLib.Mechanism

section Contracts

variable {B S X : Type*} {Φ : ProposerMechanism B S X}
    {D : Set (SellerPreferenceProfile Φ.seller)}
    {P P' : SellerPreferenceProfile Φ.seller} {T : Set S}

example (h : Φ.WeakGroupStrategyProofOn D) (hT : T.Nonempty)
    (hdev : IsCoalitionalDeviationOn D T P P') :
    ¬ ∀ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s) :=
  ProposerMechanism.weakGroupStrategyProofOn_iff_coalitionalDeviation.mp h P P' T hT hdev

example (h : Φ.StrongGroupStrategyProofOn D) (hdev : IsCoalitionalDeviationOn D T P P') :
    ¬ ((∀ s ∈ T, (P s).le (Φ.assignment P s) (Φ.assignment P' s)) ∧
      ∃ s ∈ T, (P s).lt (Φ.assignment P s) (Φ.assignment P' s)) :=
  ProposerMechanism.strongGroupStrategyProofOn_iff_coalitionalDeviation.mp h P P' T hdev

example (h : Φ.StrongGroupStrategyProofOn D) :
    SingletonStrategyProofOn D Φ.assignment (fun Q s ↦ (Q s).toPreorder) :=
  WeakGroupStrategyProofOn.singletonStrategyProofOn
    (ProposerMechanism.strongGroupStrategyProofOn_iff_ordinal.mp h).weakGroupStrategyProofOn

example [DecidableEq S]
    (h : WeakGroupStrategyProofOn D Φ.assignment (fun Q s ↦ (Q s).toPreorder)) :
    Φ.StrategyProofOn D :=
  ProposerMechanism.strategyProofOn_iff_ordinal.mpr h.singletonStrategyProofOn

end Contracts

example {M W : Type*} (mkt reported : MarriageMarket M W) (T : Set M) :
    (reported.prefW = mkt.prefW ∧ IsCoalitionalDeviationOn Set.univ T mkt.prefM reported.prefM) ↔
      reported.prefW = mkt.prefW ∧ ∀ m ∉ T, reported.prefM m = mkt.prefM m := by
  simp [IsCoalitionalDeviationOn]

/-- The two agents' reports must agree. -/
private def synchronized : Set (Profile (fun _ : Bool ↦ Bool)) := {P | P false = P true}

example : IsCoalitionalDeviationOn synchronized {false} (fun _ ↦ false) (fun _ ↦ false) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl⟩

example : ¬ IsCoalitionalDeviationOn synchronized {false} (fun _ ↦ false)
    (Function.update (fun _ ↦ false) false true) := by
  intro h
  simpa [synchronized, Function.update] using h.2.1

end MathEconLibTest.Matching.CoalitionalDeviation
