/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed.Finite

/-!
# Symmetry certificates for finite mixed Nash equilibrium

For homogeneous action types, simultaneous permutations of player labels and
player-specific action labels preserve native independent expected payoffs.
At an invariant incumbent, it is sufficient to test one pure unilateral
deviation from each covered player-action orbit.

The orbit certificate is expressed as a covering hypothesis on a set of
representatives: no new group or distribution carrier, and no equilibrium
existence assertion. Symmetrizing an equilibrium need not preserve Nash.
-/

@[expose] public noncomputable section

open scoped BigOperators
open MathEconLib.Probability

namespace MathEconLib.GameTheory.StrategicGame

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

/-- Apply player permutation and a player-specific action permutation. -/
def relabelProfile (p : Equiv.Perm I) (e : I → Equiv.Perm A) :
    (I → A) ≃ (I → A) where
  toFun x j := e (p.symm j) (x (p.symm j))
  invFun y i := (e i).symm (y (p i))
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[simp] theorem relabelProfile_apply (p : Equiv.Perm I) (e : I → Equiv.Perm A)
    (x : I → A) (i : I) :
    relabelProfile p e x (p i) = e i (x i) := by
  simp [relabelProfile]

/-- Payoff covariance under a simultaneous relabeling. -/
def PreservesPayoff (G : StrategicGame I (fun _ ↦ A) ℝ)
    (p : Equiv.Perm I) (e : I → Equiv.Perm A) : Prop :=
  ∀ i x, G.payoff (p i) (relabelProfile p e x) = G.payoff i x

/-- The mixed law relabeling relation, expressed pointwise in native pmfs. -/
def RelabeledWeights (p : Equiv.Perm I) (e : I → Equiv.Perm A)
    (σ τ : FiniteMixedStrategy (fun _ : I ↦ A)) : Prop :=
  ∀ i a, τ (p i) (e i a) = σ i a

omit [Fintype I] [DecidableEq I] in
/-- At a fixed player, the stabilizer forces equal masses on actions it exchanges. -/
theorem relabeledWeights_fixed_player
    (p : Equiv.Perm I) (e : I → Equiv.Perm A)
    (σ : FiniteMixedStrategy (fun _ : I ↦ A))
    (hσ : RelabeledWeights p e σ σ) (i : I) (hi : p i = i) (a : A) :
    σ i (e i a) = σ i a := by
  calc
    σ i (e i a) = σ (p i) (e i a) :=
      congrArg (fun j : I ↦ σ j (e i a)) hi.symm
    _ = σ i a := hσ i a

/-- Product-law expected payoffs respect both player and action relabeling. -/
theorem finiteExpectedPayoff_relabel
    (G : StrategicGame I (fun _ ↦ A) ℝ)
    (p : Equiv.Perm I) (e : I → Equiv.Perm A)
    (hG : G.PreservesPayoff p e)
    (σ τ : FiniteMixedStrategy (fun _ : I ↦ A))
    (hστ : RelabeledWeights p e σ τ) (i : I) :
    G.finiteExpectedPayoff (p i) τ = G.finiteExpectedPayoff i σ := by
  classical
  rw [finiteExpectedPayoff_eq_sum, finiteExpectedPayoff_eq_sum]
  symm
  apply Fintype.sum_equiv (relabelProfile p e)
  intro x
  have hprod : (∏ j, σ j (x j)) =
      ∏ j, τ j (relabelProfile p e x j) := by
    apply Fintype.prod_equiv p
    intro j
    rw [relabelProfile_apply, hστ]
  rw [hprod, hG i x]

variable [DecidableEq A]

omit [Fintype I] in
/-- Relabeling the incumbent and a pure deviation commutes with unilateral update. -/
theorem relabeledWeights_update_pure
    (p : Equiv.Perm I) (e : I → Equiv.Perm A)
    (σ τ : FiniteMixedStrategy (fun _ : I ↦ A))
    (hστ : RelabeledWeights p e σ τ) (i : I) (a : A) :
    RelabeledWeights p e (Function.update σ i (FinDist.pure a))
      (Function.update τ (p i) (FinDist.pure (e i a))) := by
  classical
  intro j b
  by_cases h : j = i
  · subst j
    simp [FinDist.pure_apply]
  · have hp : p j ≠ p i := fun hj ↦ h (p.injective hj)
    simp only [Function.update_of_ne h, Function.update_of_ne hp]
    exact hστ j b

/-- Pure unilateral gain at the incumbent. -/
def finitePureGain (G : StrategicGame I (fun _ ↦ A) ℝ)
    (σ : FiniteMixedStrategy (fun _ : I ↦ A)) (i : I) (a : A) : ℝ :=
  G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a)) -
    G.finiteExpectedPayoff i σ

/-- At an invariant profile, pure deviation gains are constant along symmetry orbits. -/
theorem finitePureGain_relabel
    (G : StrategicGame I (fun _ ↦ A) ℝ)
    (p : Equiv.Perm I) (e : I → Equiv.Perm A)
    (hG : G.PreservesPayoff p e)
    (σ : FiniteMixedStrategy (fun _ : I ↦ A))
    (hσ : RelabeledWeights p e σ σ) (i : I) (a : A) :
    G.finitePureGain σ (p i) (e i a) = G.finitePureGain σ i a := by
  unfold finitePureGain
  rw [G.finiteExpectedPayoff_relabel p e hG _ _
    (relabeledWeights_update_pure p e σ σ hσ i a) i,
    G.finiteExpectedPayoff_relabel p e hG σ σ hσ i]

omit [DecidableEq A] in
private theorem update_product (σ : FiniteMixedStrategy (fun _ : I ↦ A))
    (i : I) (d : FinDist A) (x : I → A) :
    (∏ j, Function.update σ i d j (x j)) =
      d (x i) * ∏ j ∈ Finset.univ.erase i, σ j (x j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j ↦ Function.update σ i d j (x j)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Every mixed unilateral deviation is a convex combination of pure deviations,
using the native independent product payoff formula. -/
theorem finiteExpectedPayoff_update_eq_sum_pure
    (G : StrategicGame I (fun _ ↦ A) ℝ)
    (σ : FiniteMixedStrategy (fun _ : I ↦ A)) (i : I) (d : FinDist A) :
    G.finiteExpectedPayoff i (Function.update σ i d) =
      ∑ a, d a * G.finiteExpectedPayoff i (Function.update σ i (FinDist.pure a)) := by
  classical
  simp only [finiteExpectedPayoff_eq_sum, smul_eq_mul, update_product]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  -- Reassociate the constant product/payoff to isolate the pure pmf weights.
  have hselect : (∑ a, d a * FinDist.pure a (x i)) = d (x i) := by
    rw [Finset.sum_eq_single (x i)]
    · simp
    · intro b _ hb
      simp [FinDist.pure_apply, hb]
    · simp
  calc
    d (x i) * (∏ j ∈ Finset.univ.erase i, σ j (x j)) * G.payoff i x =
        (∑ a, d a * FinDist.pure a (x i)) *
          ((∏ j ∈ Finset.univ.erase i, σ j (x j)) * G.payoff i x) := by
      rw [hselect]; ring
    _ = ∑ a, d a * ((FinDist.pure a (x i) *
          (∏ j ∈ Finset.univ.erase i, σ j (x j))) * G.payoff i x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- A mixed incumbent is Nash iff every pure unilateral gain is nonpositive. -/
theorem isFiniteMixedNash_iff_pureGain_nonpos
    (G : StrategicGame I (fun _ ↦ A) ℝ)
    (σ : FiniteMixedStrategy (fun _ : I ↦ A)) :
    G.IsFiniteMixedNash σ ↔ ∀ i a, G.finitePureGain σ i a ≤ 0 := by
  classical
  rw [isFiniteMixedNash_iff]
  constructor
  · intro h i a
    exact sub_nonpos.mpr (h i (FinDist.pure a))
  · intro h i d
    rw [G.finiteExpectedPayoff_update_eq_sum_pure σ i d]
    calc
      _ ≤ ∑ a, d a * G.finiteExpectedPayoff i σ :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (sub_nonpos.mp (h i a)) (d.nonneg a)
      _ = G.finiteExpectedPayoff i σ := by
        have hm : ∑ a, d a = 1 := d.sum_one
        rw [← Finset.sum_mul, hm, one_mul]

/-- An invariant incumbent can be tested using only representatives that cover all
player-action pairs by payoff-preserving relabelings fixing that incumbent. -/
theorem isFiniteMixedNash_iff_representativeGains
    (G : StrategicGame I (fun _ ↦ A) ℝ)
    (σ : FiniteMixedStrategy (fun _ : I ↦ A)) (R : Set (I × A))
    (hcover : ∀ i a, ∃ j b, (j, b) ∈ R ∧
      ∃ (p : Equiv.Perm I) (e : I → Equiv.Perm A),
        G.PreservesPayoff p e ∧ RelabeledWeights p e σ σ ∧
          p j = i ∧ e j b = a) :
    G.IsFiniteMixedNash σ ↔ ∀ i a, (i, a) ∈ R → G.finitePureGain σ i a ≤ 0 := by
  rw [isFiniteMixedNash_iff_pureGain_nonpos]
  constructor
  · intro h i a _
    exact h i a
  · intro h i a
    obtain ⟨j, b, hR, p, e, hG, hσ, rfl, rfl⟩ := hcover i a
    rw [G.finitePureGain_relabel p e hG σ hσ]
    exact h j b hR

end MathEconLib.GameTheory.StrategicGame
