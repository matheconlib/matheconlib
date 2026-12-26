/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Resources.DynamicReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certifying a reserve target from approximate neighboring comparisons

Only the true payoff must be discretely concave. A trial continuation table
can be arbitrary. A bound on the span of its signed Bellman residual is a
separate input, which can require evaluating the whole model. Once supplied,
only feasible neighbors need to be compared with the proposed target.

Loss here means one decision followed by optimal continuation.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLibExamples.ReserveCertificate

variable {n : ℕ} {L U : ℝ}

/-- Separate directional error budgets on an integer interval. The slopes
only need to bound the first feasible step on each side of the target. -/
theorem interval_bound (f : Fin (n + 1) → ℝ)
    (hc : ∀ i j u v : Fin (n + 1), i.val < j.val → i.val + 1 = u.val →
      v.val + 1 = j.val → f i + f j ≤ f u + f v)
    {lo hi : ℕ} {t : Fin (n + 1)} (ht : lo ≤ t.val ∧ t.val ≤ hi)
    (hl : ∀ i : Fin (n + 1), lo ≤ i.val → i.val + 1 = t.val → f i - f t ≤ L)
    (hu : ∀ i : Fin (n + 1), i.val ≤ hi → t.val + 1 = i.val → f i - f t ≤ U)
    (j : Fin (n + 1)) (hj : lo ≤ j.val ∧ j.val ≤ hi) :
    f j - f t ≤ ((t.val - j.val : ℕ) : ℝ) * L + ((j.val - t.val : ℕ) : ℝ) * U := by
  rcases lt_trichotomy j.val t.val with h | h | h
  · let u : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    let v : Fin (n + 1) := ⟨t.val - 1, by omega⟩
    have hv : v.val + 1 = t.val := by dsimp only [v]; omega
    have he : j.val + 1 = u.val := rfl
    have ih := interval_bound f hc ht hl hu u (by omega)
    rw [show t.val - j.val = t.val - u.val + 1 by omega, Nat.cast_add, Nat.cast_one,
      show j.val - t.val = u.val - t.val by omega]
    linarith only [ih, hc j t u v h he hv, hl v (by omega) hv]
  · have he : j = t := Fin.ext h
    simp [he]
  · let u : Fin (n + 1) := ⟨t.val + 1, by omega⟩
    let v : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    have hv : v.val + 1 = j.val := by dsimp only [v]; omega
    have he : t.val + 1 = u.val := rfl
    have ih := interval_bound f hc ht hl hu v (by omega)
    rw [show j.val - t.val = v.val - t.val + 1 by omega, Nat.cast_add, Nat.cast_one,
      show t.val - j.val = t.val - v.val by omega]
    linarith only [ih, hc t j u v h he hv, hu u (by omega) he]
termination_by t.val - j.val + (j.val - t.val)
decreasing_by all_goals omega

private theorem tv_unit {S : Type*} [Fintype S] (p q : FinDist S) :
    tv p q ≤ 1 := by
  have h : ∑ i, |p.pmf i - q.pmf i| ≤ ∑ i, (p.pmf i + q.pmf i) := by
    apply Finset.sum_le_sum
    intro i _
    exact abs_le.mpr ⟨by linarith [p.nonneg i], by linarith [q.nonneg i]⟩
  rw [Finset.sum_add_distrib, p.sum_one, q.sum_one] at h
  unfold tv
  linarith

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
  (w : S → ℝ) {δ : ℝ}

/-- Signed residual of an unscaled numerical value table. -/
def residual (x : S) : ℝ := w x - bellman M β w x

/-- Upper bound on the gain from switching from t to j. -/
def corrected (δ : ℝ) (s : S) (t j : A) : ℝ :=
  gap M β w s j t + tv (M.row s t) (M.row s j) * ((β : ℝ) * δ) / (1 - (β : ℝ))

private theorem gain_le
    (hδ : ∀ x y, residual M β w x - residual M β w y ≤ δ) (s : S) (t j : A) :
    gap M β (valueFunction M β hβ) s j t ≤ corrected M β w δ s t j := by
  let z := fun x ↦ (β : ℝ) * w x
  have hs (x : S) (a : A) : score M 1 z x a = score M β w x a := by
    have he : (M.row x a).expect z = (β : ℝ) * (M.row x a).expect w :=
      (M.row x a).expect_smul (β : ℝ) w
    simp only [score, he, NNReal.coe_one, one_mul]
  have hd (x : S) : defect M z β x = (β : ℝ) * residual M β w x := by
    have he : bellman M 1 z x = bellman M β w x := by
      unfold bellman
      rw [show score M 1 z x = score M β w x from funext (hs x)]
    rw [defect, he, residual, mul_sub]
  have hf (x : S) : bellman M β (valueFunction M β hβ) x =
      valueFunction M β hβ x + 0 := by rw [fixed, add_zero]
  have mix : RowBound M 1 := fun _ _ _ _ _ _ _ ↦ tv_unit _ _
  have hp : (β : ℝ) * 1 < 1 := by rw [mul_one]; exact_mod_cast hβ
  have ht : 0 ≤ tv (M.row s t) (M.row s j) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
  have hh : -corrected M β w δ s t j ≤ gap M β (valueFunction M β hβ) s t j := by
    apply bridge_gap M β zero_le_one mix z _ 0 hf hp
    intro x y
    rw [hd, hd, ← mul_sub, mul_one]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hδ x y) β.coe_nonneg) ht).trans
    have hpos : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
    apply (div_le_iff₀' hpos).mp
    rw [corrected, gap, hs, hs, gap]
    linarith
  unfold gap at hh ⊢
  linarith only [hh]

/-- Given a global residual span bound, two corrected neighbor comparisons
bound one-step regret for any model with an interval menu and concave true scores. -/
theorem loss_bound (P : Model S (Fin (n + 1))) (s : S) (t : Fin (n + 1))
    (lo hi : ℕ) (menu : ∀ j, j ∈ P.menu s ↔ lo ≤ j.val ∧ j.val ≤ hi)
    (ht : t ∈ P.menu s)
    (hc : ∀ i j u v : Fin (n + 1), i.val < j.val → i.val + 1 = u.val →
      v.val + 1 = j.val →
      let f := score P β (valueFunction P β hβ) s
      f i + f j ≤ f u + f v)
    (hδ : ∀ x y, residual P β w x - residual P β w y ≤ δ)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hl : ∀ i ∈ P.menu s, i.val + 1 = t.val → corrected P β w δ s t i ≤ L)
    (hu : ∀ i ∈ P.menu s, t.val + 1 = i.val → corrected P β w δ s t i ≤ U) :
    let V := valueFunction P β hβ
    V s - score P β V s t ≤
      max (((t.val - lo : ℕ) : ℝ) * L) (((hi - t.val : ℕ) : ℝ) * U) := by
  intro V
  let f := score P β V s
  obtain ⟨j, hj, he⟩ := attained P β V s
  rw [show bellman P β V = V from fixed P β hβ] at he
  have ht' := (menu t).mp ht
  have hj' := (menu j).mp hj
  have hb : f j - f t ≤
      ((t.val - j.val : ℕ) : ℝ) * L + ((j.val - t.val : ℕ) : ℝ) * U := by
    apply interval_bound f hc ht' _ _ j hj'
    · intro i hi he
      exact (gain_le P β hβ w hδ s t i).trans (hl i ((menu i).mpr (by omega)) he)
    · intro i hi he
      exact (gain_le P β hβ w hδ s t i).trans (hu i ((menu i).mpr (by omega)) he)
  rw [he]
  apply hb.trans
  rcases le_total j.val t.val with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, add_zero]
    apply le_max_of_le_left
    apply mul_le_mul_of_nonneg_right _ hL
    exact_mod_cast Nat.sub_le_sub_left hj'.1 t.val
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, zero_add]
    apply le_max_of_le_right
    apply mul_le_mul_of_nonneg_right _ hU
    exact_mod_cast Nat.sub_le_sub_right hj'.2 t.val

open MathEconLibExamples.DynamicReserve

variable {R : Type*} [Fintype R] [DecidableEq R] (m : Market R)
  (trial : R × Fin (n + 1) → ℝ) (r : R) (s t : Fin (n + 1))

/-- Reachable capacity on each side uses the physical stock, demand and procurement limits. -/
theorem reserve_loss (ht : t ∈ (model m n).menu (r, s))
    (hδ : ∀ x y, residual (model m n) β trial x - residual (model m n) β trial y ≤ δ)
    (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hl : ∀ i ∈ (model m n).menu (r, s), i.val + 1 = t.val →
      corrected (model m n) β trial δ (r, s) t i ≤ L)
    (hu : ∀ i ∈ (model m n).menu (r, s), t.val + 1 = i.val →
      corrected (model m n) β trial δ (r, s) t i ≤ U) :
    valueFunction (model m n) β hβ (r, s) - payoff m β hβ r s t ≤
      max (((t.val - (s.val - m.need r) : ℕ) : ℝ) * L)
        (((min n (s.val + m.supply r) - t.val : ℕ) : ℝ) * U) := by
  rw [payoff_eq]
  refine loss_bound β hβ trial (model m n) (r, s) t _ _ ?_ ht ?_ hδ hL hU hl hu
  · intro j
    rw [feasible]
    omega
  · intro i j u v h hi hj
    have he := payoff_concave m β hβ r s i j u v h hi hj
    simpa only [payoff_eq] using he

/-- Nonpositive corrected gains certify global optimality, allowing ties. -/
theorem certified (ht : t ∈ (model m n).menu (r, s))
    (hδ : ∀ x y, residual (model m n) β trial x - residual (model m n) β trial y ≤ δ)
    (h : ∀ i ∈ (model m n).menu (r, s), i.val + 1 = t.val ∨ t.val + 1 = i.val →
      corrected (model m n) β trial δ (r, s) t i ≤ 0) :
    payoff m β hβ r s t = valueFunction (model m n) β hβ (r, s) := by
  have hb := reserve_loss β hβ m trial r s t ht hδ le_rfl le_rfl
    (fun i hi he ↦ h i hi (.inl he)) (fun i hi he ↦ h i hi (.inr he))
  rw [mul_zero, mul_zero, max_self] at hb
  apply le_antisymm _ (sub_nonpos.mp hb)
  rw [payoff_eq]
  exact (score_le_bellman _ _ _ _ ht).trans_eq (congrFun (fixed _ β hβ) _)

/-- Persistent disruption, constant avoided loss, no replenishment or carrying cost. -/
def emergency (n : ℕ) (p : ℝ) : Market Unit where
  loss _ := p
  price _ := p
  ordered _ := le_rfl
  carry _ := 0
  need _ := n
  supply _ := 0
  next _ := FinDist.pure ()

private theorem emergency_score (p : ℝ) (i j : Fin (n + 1)) :
    score (model (emergency n p) n) β (fun x ↦ (x.2.val : ℝ) * p) ((), i) j =
      (i.val : ℝ) * p - (j.val : ℝ) * ((1 - (β : ℝ)) * p) := by
  simp only [score, model, emergency, cash, min_self, zero_mul, sub_zero,
    FinDist.expect_map, FinDist.expect_pure, Function.comp_apply]
  ring

/-- The distance factor is necessary even for exact continuation values.
Keeping t units during a persistent interruption loses t times the gain
from releasing just one more. From full stock every lower target is feasible. -/
theorem emergency_sharp (p : ℝ) (hp : 0 ≤ p) (t : Fin (n + 1)) :
    let M := model (emergency n p) n
    let V := valueFunction M β hβ
    let x := ((), Fin.last n)
    t ∈ M.menu x ∧ V x - score M β V x t = (t.val : ℝ) * ((1 - (β : ℝ)) * p) ∧
      ∀ j : Fin (n + 1), j.val + 1 = t.val →
        j ∈ M.menu x ∧ corrected M β V 0 x t j = (1 - (β : ℝ)) * p := by
  intro M V x
  let w : Unit × Fin (n + 1) → ℝ := fun y ↦ (y.2.val : ℝ) * p
  have hw : w = V := by
    apply (contracts M β hβ).fixedPoint_unique
    funext ⟨_, i⟩
    change bellman M β w ((), i) = w ((), i)
    obtain ⟨j, _, he⟩ := attained M β w ((), i)
    have hz : (0 : Fin (n + 1)) ∈ M.menu ((), i) := by
      rw [show M = model (emergency n p) n from rfl, feasible]
      simp [emergency, Nat.le_of_lt_succ i.isLt]
    have hl := score_le_bellman M β w ((), i) hz
    have hb : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr (by exact_mod_cast hβ.le)
    have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) (mul_nonneg hb hp)
    rw [show score M β w ((), i) 0 = _ from emergency_score β p i 0] at hl
    rw [show score M β w ((), i) j = _ from emergency_score β p i j] at he
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero] at hl
    change bellman M β w ((), i) = (i.val : ℝ) * p
    linarith only [he, hl, hu]
  have ha (j : Fin (n + 1)) : j ∈ M.menu x := by
    change j ∈ (model (emergency n p) n).menu ((), Fin.last n)
    rw [feasible]
    simp [emergency, Nat.le_of_lt_succ j.isLt]
  have hs (j : Fin (n + 1)) : score M β V x j =
      (n : ℝ) * p - (j.val : ℝ) * ((1 - (β : ℝ)) * p) := by
    rw [← hw]
    exact emergency_score β p (Fin.last n) j
  refine ⟨ha t, ?_, fun j hj ↦ ⟨ha j, ?_⟩⟩
  · rw [hs, ← hw]
    change (n : ℝ) * p - _ = _
    ring
  · have he : (j.val : ℝ) + 1 = t.val := by exact_mod_cast hj
    rw [corrected, gap, hs, hs, ← he]
    ring

end MathEconLibExamples.ReserveCertificate
