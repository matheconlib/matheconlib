/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.SymmetryCertificate
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Symmetry certificate and asymmetric equilibrium regression -/

@[expose] public noncomputable section

open MathEconLib.GameTheory MathEconLib.GameTheory.StrategicGame MathEconLib.Probability
open scoped BigOperators

namespace MathEconLibTest.MixedSymmetryCertificate

-- Follow the native finite-profile expansion used by Daniel Lyng in MatchingPennies.
private lemma sum_action_profile (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ s : Fin 2 → Fin 2, f s
      = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp f, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv, add_assoc]

/-- Symmetric anti-coordination with own action 1 receiving twice the cross payoff. -/
def antiCoord : StrategicGame (Fin 2) (fun _ ↦ Fin 2) ℝ where
  payoff i x :=
    if x i = x (if i = 0 then 1 else 0) then 0 else if x i = 0 then 1 else 2

/-- Player swap, with unchanged action labels. -/
def playerSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem antiCoord_preservesSwap :
    antiCoord.PreservesPayoff playerSwap (fun _ ↦ Equiv.refl _) := by
  intro i x
  fin_cases i <;> simp [antiCoord, playerSwap, relabelProfile]

/-- Closed form for both players' independent expected payoffs. -/
theorem antiCoord_value (σ : FiniteMixedStrategy (fun _ : Fin 2 ↦ Fin 2)) (i : Fin 2) :
    antiCoord.finiteExpectedPayoff i σ =
      σ i 0 * σ (if i = 0 then 1 else 0) 1 +
        2 * σ i 1 * σ (if i = 0 then 1 else 0) 0 := by
  classical
  rw [finiteExpectedPayoff_eq_sum, sum_action_profile]
  fin_cases i <;> simp [Fin.prod_univ_two, antiCoord] <;> ring

/-- A binary mixed action with prescribed mass on action zero. -/
def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist (Fin 2) :=
  ⟨fun a ↦ if a = 0 then p else 1 - p,
    by
      intro a
      fin_cases a <;> simp_all,
    by simp [Fin.sum_univ_two]⟩

@[simp] theorem coin_zero (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    coin p h0 h1 0 = p := rfl

@[simp] theorem coin_one (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    coin p h0 h1 1 = 1 - p := rfl

def p01 : FiniteMixedStrategy (fun _ : Fin 2 ↦ Fin 2) :=
  fun i ↦ FinDist.pure i

def p10 : FiniteMixedStrategy (fun _ : Fin 2 ↦ Fin 2) :=
  fun i ↦ FinDist.pure (if i = 0 then 1 else 0)

def symmetricNash : FiniteMixedStrategy (fun _ : Fin 2 ↦ Fin 2) :=
  fun _ ↦ coin (1 / 3) (by norm_num) (by norm_num)

def averaged : FiniteMixedStrategy (fun _ : Fin 2 ↦ Fin 2) :=
  fun _ ↦ coin (1 / 2) (by norm_num) (by norm_num)

/-- Asymmetric pure profiles already satisfy the original native Nash predicate. -/
theorem pure_asymmetric_nash_pair :
    antiCoord.IsNash (fun i : Fin 2 ↦ i) ∧
      antiCoord.IsNash (fun i : Fin 2 ↦ if i = 0 then 1 else 0) := by
  constructor <;> rw [StrategicGame.isNash_iff] <;> intro i a <;>
    fin_cases i <;> fin_cases a <;> norm_num [antiCoord, Function.update]

theorem p01_nash : antiCoord.IsFiniteMixedNash p01 := by
  rw [isFiniteMixedNash_iff_pureGain_nonpos]
  intro i a
  fin_cases i <;> fin_cases a <;>
    norm_num [finitePureGain, antiCoord_value, p01, FinDist.pure_apply, Function.update]

theorem p10_nash : antiCoord.IsFiniteMixedNash p10 := by
  rw [isFiniteMixedNash_iff_pureGain_nonpos]
  intro i a
  fin_cases i <;> fin_cases a <;>
    norm_num [finitePureGain, antiCoord_value, p10, FinDist.pure_apply, Function.update]

theorem symmetricNash_invariant :
    RelabeledWeights playerSwap (fun _ ↦ Equiv.refl _) symmetricNash symmetricNash := by
  intro i a
  rfl

theorem symmetricNash_nash : antiCoord.IsFiniteMixedNash symmetricNash := by
  rw [isFiniteMixedNash_iff_pureGain_nonpos]
  intro i a
  fin_cases i <;> fin_cases a <;>
    norm_num [finitePureGain, antiCoord_value, symmetricNash, FinDist.pure_apply, Function.update]

theorem p01_asymmetric :
    ¬ RelabeledWeights playerSwap (fun _ ↦ Equiv.refl _) p01 p01 := by
  intro h
  have hh := h 0 0
  norm_num [playerSwap, p01, FinDist.pure_apply] at hh

theorem p10_asymmetric :
    ¬ RelabeledWeights playerSwap (fun _ ↦ Equiv.refl _) p10 p10 := by
  intro h
  have hh := h 0 0
  norm_num [playerSwap, p10, FinDist.pure_apply] at hh

/-- Independent average of the two equilibrium marginals. -/
theorem averaged_is_marginal_mean (i a : Fin 2) :
    averaged i a = (p01 i a + p10 i a) / 2 := by
  fin_cases i <;> fin_cases a <;>
    norm_num [averaged, p01, p10, FinDist.pure_apply]

theorem averaged_gain :
    antiCoord.finitePureGain averaged 0 1 = 1 / 4 := by
  norm_num [finitePureGain, antiCoord_value, averaged, FinDist.pure_apply, Function.update]

theorem averaged_not_nash : ¬ antiCoord.IsFiniteMixedNash averaged := by
  intro h
  have hh := (isFiniteMixedNash_iff_pureGain_nonpos _ _).mp h 0 1
  rw [averaged_gain] at hh
  norm_num at hh

/-- Sharp representative set: one player and both actions suffice under swap. -/
theorem symmetricNash_representative_check :
    antiCoord.IsFiniteMixedNash symmetricNash ↔
      ∀ a, antiCoord.finitePureGain symmetricNash 0 a ≤ 0 := by
  let R : Set (Fin 2 × Fin 2) := { x | x.1 = 0 }
  have hcover : ∀ i a : Fin 2, ∃ j b, (j,b) ∈ R ∧
      ∃ (p : Equiv.Perm (Fin 2)) (e : Fin 2 → Equiv.Perm (Fin 2)),
        antiCoord.PreservesPayoff p e ∧ RelabeledWeights p e symmetricNash symmetricNash ∧
          p j = i ∧ e j b = a := by
    intro i a
    fin_cases i
    · refine ⟨0, a, rfl, Equiv.refl _, fun _ ↦ Equiv.refl _, ?_, ?_, rfl, rfl⟩
      · intro j x; rfl
      · intro j b; rfl
    · refine ⟨0, a, rfl, playerSwap, fun _ ↦ Equiv.refl _,
        antiCoord_preservesSwap, symmetricNash_invariant, ?_, rfl⟩
      simp [playerSwap]
  rw [antiCoord.isFiniteMixedNash_iff_representativeGains symmetricNash R hcover]
  constructor
  · intro h a
    exact h 0 a rfl
  · intro h i a hi
    change i = 0 at hi
    simpa [hi] using h a

end MathEconLibTest.MixedSymmetryCertificate

end
