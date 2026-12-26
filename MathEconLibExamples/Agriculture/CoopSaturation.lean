/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checking two departure sizes in a machinery cooperative

Identical farms can leave in any group short of the full membership. They can split
their outside earnings freely, and a retention grant stays with the full cooperative.
The budget is expressed as headcount times its average payment p. Candidate payments
need not be equal. Members carry additive labels solely to average translated copies
of each group. For any positive headcount n one may use Fin n.

The largest group below saturation and the smallest group above it suffice. The
worked example has five farms, but its binding claim comes from three.
-/

@[expose] public section

namespace MathEconLib.Examples.CoopSaturation

variable {G : Type*} [Fintype G]

/-- A proper subgroup of size j can earn W j by departing. -/
def Protected (W : ℕ → ℝ) (x : G → ℝ) : Prop :=
  ∀ S : Finset G, S.card < Fintype.card G → W S.card ≤ ∑ i ∈ S, x i

/-- Average all translations of one group. Each member is counted once for
each position in the group. No assumption on the sign of individual transfers. -/
theorem average_bound [AddGroup G] {W : ℕ → ℝ} {x : G → ℝ} {p : ℝ}
    (hx : Protected W x) (he : ∑ i, x i = (Fintype.card G : ℝ) * p)
    {j : ℕ} (hj : j < Fintype.card G) : W j ≤ (j : ℝ) * p := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (show j ≤ (Finset.univ : Finset G).card by simpa using hj.le)
  have lower (t : G) : W j ≤ ∑ i ∈ S, x (t + i) := by
    have h := hx (S.map (Equiv.addLeft t).toEmbedding) (by simpa [hS] using hj)
    rw [Finset.card_map, hS, Finset.sum_map] at h
    exact h
  have total (i : G) : ∑ t, x (t + i) = (Fintype.card G : ℝ) * p :=
    (Equiv.sum_comp (Equiv.addRight i) x).trans he
  have h := Finset.sum_le_sum (s := Finset.univ) fun t _ => lower t
  rw [Finset.sum_comm] at h
  simp only [total, Finset.sum_const, Finset.card_univ, hS, nsmul_eq_mul] at h
  have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (by omega)
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith only [h]

/-- A feasible total budget can always be paid in equal shares. -/
theorem equal_iff [AddGroup G] (W : ℕ → ℝ) (p : ℝ) :
    (∃ x : G → ℝ, (∑ i, x i) = (Fintype.card G : ℝ) * p ∧ Protected W x) ↔
      ∀ j : ℕ, j < Fintype.card G → W j ≤ (j : ℝ) * p := by
  constructor
  · rintro ⟨x, he, hx⟩ j hj
    exact average_bound hx he hj
  · intro h
    refine ⟨fun _ => p, by simp [nsmul_eq_mul], fun S hS => ?_⟩
    simpa only [Finset.sum_const, nsmul_eq_mul] using h S.card hS

/-- Net saving over hiring all acres, with the option of declining to buy. -/
noncomputable def outside (acres cap saving fixed : ℝ) (j : ℕ) : ℝ :=
  max 0 (saving * min ((j : ℝ) * acres) cap - fixed)

/-- Choose k below saturation, with the next size saturated if it is proper.
If k is zero only the upper test matters. If k is the largest proper size
only the lower test is needed. -/
theorem two_sizes {n k : ℕ} {a c s f p : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hp : 0 ≤ p)
    (hk : k < n) (hl : (k : ℝ) * a ≤ c) (hu : k + 1 < n → c ≤ ((k + 1 : ℕ) : ℝ) * a) :
    (∀ j : ℕ, j < n → outside a c s f j ≤ (j : ℝ) * p) ↔
      outside a c s f k ≤ (k : ℝ) * p ∧
      (k + 1 < n → outside a c s f (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * p) := by
  constructor
  · exact fun h => ⟨h k hk, h (k + 1)⟩
  · rintro ⟨h₁, h₂⟩ j hj
    rcases le_or_gt j k with h | h
    · have hjk : (j : ℝ) ≤ k := Nat.cast_le.mpr h
      have hjc := (mul_le_mul_of_nonneg_right hjk ha).trans hl
      rw [outside, min_eq_left hl, max_le_iff] at h₁
      rw [outside, min_eq_left hjc]
      refine max_le (mul_nonneg (Nat.cast_nonneg _) hp) ?_
      rcases le_total (s * a) p with hsa | hsa
      · linarith only [hf, mul_le_mul_of_nonneg_left hsa (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      · linarith only [h₁.2, mul_nonneg (sub_nonneg.mpr hjk) (sub_nonneg.mpr hsa)]
    · have hkn : k + 1 < n := by omega
      have hkj : ((k + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr h
      have hc := (hu hkn).trans (mul_le_mul_of_nonneg_right hkj ha)
      have htop := h₂ hkn
      rw [outside, min_eq_right (hu hkn)] at htop
      rw [outside, min_eq_right hc]
      exact htop.trans (mul_le_mul_of_nonneg_right hkj hp)

/-- Five forty-acre farms save ten dollars per acre on a hundred-acre machine
costing five hundred. The best pair earns 300, but a triple earns 500. Thus the
cooperative needs at least 500/3 per member even with unequal transfers. -/
theorem five_farms {p : ℝ} (hp : 0 ≤ p) :
    (∃ x : Fin 5 → ℝ, (∑ i, x i) = 5 * p ∧ Protected (outside 40 100 10 500) x) ↔
      500 / 3 ≤ p := by
  have h := equal_iff (G := Fin 5) (outside 40 100 10 500) p
  norm_num only [Fintype.card_fin] at h
  rw [h, two_sizes (n := 5) (k := 2) (a := 40) (c := 100) (s := 10) (f := 500)
    (by norm_num) (by norm_num) hp
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [outside, min_def, max_def]
  constructor
  · rintro ⟨_, h₃⟩
    linarith
  · intro h₃
    constructor <;> linarith

end MathEconLib.Examples.CoopSaturation
