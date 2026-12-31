/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.StationaryEnergy
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reversible finite network energy

A reversible chain has symmetric stationary edge masses, the analogues of
conductances in a finite electrical network. The native stationary-energy
identity identifies quadratic energy with expected drift; here the bilinear
version and its converse identify self-adjointness exactly with detailed
balance. Zero energy means constancy on positive-flow path components,
not global constancy or harmonicity at zero-mass states.

This is a mathematical network analogue of conductance and dissipation,
not a physical transport model. Classical reversible-chain/Dirichlet-form
theory; no originality claim. Reuses FinDist.stationary_energy and extends
FinDist.eq_on_stationary_edges_of_harmonic (#1130).
-/

namespace MathEconLibExamples.ReversibleNetwork

open MathEconLib.Probability
open scoped BigOperators

variable {S : Type*} [Fintype S]

@[expose] public noncomputable section

/-- One-step stationary edge mass, viewed as a network conductance. -/
def conductance (μ : FinDist S) (P : S → FinDist S) (i j : S) : ℝ :=
  μ.pmf i * (P i).pmf j

def Balanced (μ : FinDist S) (P : S → FinDist S) : Prop :=
  ∀ i j, conductance μ P i j = conductance μ P j i

/-- Weighted pairing of a function with one-step continuation of another. -/
def continuationPair (μ : FinDist S) (P : S → FinDist S) (u v : S → ℝ) : ℝ :=
  μ.expect (fun i ↦ u i * (P i).expect v)

private theorem continuationPair_sum (μ : FinDist S) (P : S → FinDist S)
    (u v : S → ℝ) :
    continuationPair μ P u v = ∑ i, ∑ j, conductance μ P i j * (u i * v j) := by
  simp only [continuationPair, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold conductance
  ring

theorem stationary_of_balanced (μ : FinDist S) (P : S → FinDist S)
    (h : Balanced μ P) : FinDist.finMixture μ P = μ := by
  apply Subtype.ext
  funext j
  change (∑ i, conductance μ P i j) = μ.pmf j
  calc
    _ = ∑ i, conductance μ P j i := Finset.sum_congr rfl fun i _ ↦ h i j
    _ = _ := by simp only [conductance, ← Finset.mul_sum, FinDist.sum_one, mul_one]

/-- Detailed balance is equivalent to weighted self-adjointness, including zero masses. -/
theorem balanced_iff_selfAdjoint (μ : FinDist S) (P : S → FinDist S) :
    Balanced μ P ↔ ∀ u v : S → ℝ, continuationPair μ P u v = continuationPair μ P v u := by
  constructor
  · intro h u v
    rw [continuationPair_sum, continuationPair_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [h j i]
    ring
  · intro h i j
    classical
    let δ : S → S → ℝ := fun a b ↦ if b = a then 1 else 0
    have he (a b : S) : continuationPair μ P (δ a) (δ b) = conductance μ P a b := by
      have hr (k : S) : (P k).expect (δ b) = (P k).pmf b := by
        simp [δ, FinDist.expect_eq_sum, smul_eq_mul, mul_ite]
      simp [continuationPair, hr, δ, FinDist.expect_eq_sum, smul_eq_mul, ite_mul,
        mul_ite, conductance]
    rw [← he i j, ← he j i]
    exact h _ _

/-- The exact self-adjointness premise used in stationary Poisson comparisons. -/
theorem expect_selfAdjoint_of_balanced (μ : FinDist S) (P : S → FinDist S)
    (h : Balanced μ P) (u v : S → ℝ) :
    μ.expect (fun i ↦ (P i).expect u * v i) =
      μ.expect (fun i ↦ u i * (P i).expect v) := by
  calc
    _ = continuationPair μ P v u := by
      unfold continuationPair
      apply congrArg μ.expect
      funext i
      ring
    _ = continuationPair μ P u v := (balanced_iff_selfAdjoint μ P).mp h v u
    _ = _ := rfl

/-- Bilinear Dirichlet energy of the network. -/
def dirichlet (μ : FinDist S) (P : S → FinDist S) (u v : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, conductance μ P i j * (u i - u j) * (v i - v j)

theorem dirichlet_eq_drift (μ : FinDist S) (P : S → FinDist S)
    (h : Balanced μ P) (u v : S → ℝ) :
    dirichlet μ P u v = μ.expect (fun i ↦ u i * (v i - (P i).expect v)) := by
  let c := conductance μ P
  have hdiag : (∑ i, ∑ j, c i j * (u j * v j)) =
      ∑ i, ∑ j, c i j * (u i * v i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show c j i = c i j from h j i]
  have hcross : (∑ i, ∑ j, c i j * (u j * v i)) =
      ∑ i, ∑ j, c i j * (u i * v j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show c j i = c i j from h j i]
  have hrow : (∑ i, ∑ j, c i j * (u i * v i)) = μ.expect (fun i ↦ u i * v i) := by
    simp only [c, conductance, mul_assoc, ← Finset.mul_sum, FinDist.expect_eq_sum,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, FinDist.sum_one, one_mul]
  have hc := continuationPair_sum μ P u v
  change (1 / 2 : ℝ) * ∑ i, ∑ j, c i j * (u i - u j) * (v i - v j) = _
  simp_rw [show ∀ i j, c i j * (u i - u j) * (v i - v j) =
      c i j * (u i * v i) - c i j * (u i * v j) -
        c i j * (u j * v i) + c i j * (u j * v j) by intro i j; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hdiag, hcross, hrow, ← hc]
  have hd : (fun i ↦ u i * (v i - (P i).expect v)) =
      fun i ↦ u i * v i - u i * (P i).expect v := by
    funext i
    ring
  rw [hd, FinDist.expect_sub]
  unfold continuationPair
  ring

/-- The diagonal is half the native expected-square stationary energy. -/
theorem dirichlet_self_eq_energy (μ : FinDist S) (P : S → FinDist S) (v : S → ℝ) :
    dirichlet μ P v v = (1 / 2 : ℝ) *
      μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - v i) ^ 2) := by
  simp only [dirichlet, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold conductance
  ring

def PositiveEdge (μ : FinDist S) (P : S → FinDist S) (i j : S) : Prop :=
  0 < conductance μ P i j

theorem positiveEdge_symmetric (μ : FinDist S) (P : S → FinDist S)
    (h : Balanced μ P) : Std.Symm (PositiveEdge μ P) := by
  refine ⟨?_⟩
  intro i j he
  change 0 < conductance μ P j i
  rw [h j i]
  exact he

/-- No penalty occurs exactly when every positively weighted edge has zero increment. -/
theorem zero_iff_edges (μ : FinDist S) (P : S → FinDist S) (v : S → ℝ) :
    dirichlet μ P v v = 0 ↔ ∀ i j, PositiveEdge μ P i j → v i = v j := by
  have hn (i j : S) : 0 ≤ conductance μ P i j :=
    mul_nonneg (μ.nonneg i) ((P i).nonneg j)
  have he (i j : S) : conductance μ P i j * (v i - v j) * (v i - v j) =
      conductance μ P i j * (v i - v j) ^ 2 := by ring
  unfold dirichlet
  simp_rw [he]
  constructor
  · intro hz i j hij
    have hsum : (∑ i, ∑ j, conductance μ P i j * (v i - v j) ^ 2) = 0 := by
      linarith only [hz]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hn i j) (sq_nonneg _)).mp
      hsum i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hn i j) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
    have hp : 0 < conductance μ P i j := hij
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_left hp.ne'))
  · intro h
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases (hn i j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · simp [h i j hp]

/-- The component condition uses the native reflexive-transitive closure,
not a separate graph representation. Under balance these are symmetric paths. -/
theorem zero_iff_paths (μ : FinDist S) (P : S → FinDist S) (v : S → ℝ) :
    dirichlet μ P v v = 0 ↔ ∀ i j, Relation.ReflTransGen (PositiveEdge μ P) i j → v i = v j := by
  rw [zero_iff_edges]
  constructor
  · intro h i j p
    induction p with
    | refl => rfl
    | tail hab hbc ih => exact ih.trans (h _ _ hbc)
  · intro h i j he
    exact h i j (Relation.ReflTransGen.single he)

/-- Harmonicity is only imposed at states of positive stationary mass. -/
theorem zero_iff_harmonic (μ : FinDist S) (P : S → FinDist S)
    (h : Balanced μ P) (v : S → ℝ) :
    dirichlet μ P v v = 0 ↔ ∀ i, 0 < μ.pmf i → (P i).expect v = v i := by
  constructor
  · intro hz i hi
    have he := (zero_iff_edges μ P v).mp hz
    rw [← (P i).expect_const (v i)]
    rw [FinDist.expect_eq_sum_support, FinDist.expect_eq_sum_support]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    rw [he i j (mul_pos hi hj')]
  · intro hh
    rw [dirichlet_self_eq_energy, FinDist.stationary_energy (stationary_of_balanced μ P h)]
    have hzero : μ.expect (fun i ↦ v i * (v i - (P i).expect v)) = 0 := by
      rw [FinDist.expect_eq_sum]
      apply Finset.sum_eq_zero
      intro i _
      rcases (μ.nonneg i).eq_or_lt with hz | hp
      · rw [← hz, zero_smul]
      · rw [hh i hp, sub_self, mul_zero, smul_zero]
    rw [hzero, mul_zero, mul_zero]

end
end MathEconLibExamples.ReversibleNetwork
