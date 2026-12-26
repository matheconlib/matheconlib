/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Information used by finite decision channels

Shannon information in nats is the sum of the column Jensen gaps for x log x.
The entropy form gives continuity even at unused outputs. For convexity we use
the perspective form only on states of positive prior mass.
-/

@[expose] public section
noncomputable section

namespace MathEconLib.Decision.Channel
open Probability

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Unconditional probability of an output. -/
def marginal (π : FinDist S) (K : S → FinDist A) (a : A) : ℝ :=
  ∑ s, π.pmf s * (K s).pmf a

/-- Shannon mutual information between state and action in nats. -/
def information (π : FinDist S) (K : S → FinDist A) : ℝ :=
  ∑ a, ((∑ s, π.pmf s * ((K s).pmf a * Real.log ((K s).pmf a))) -
    marginal π K a * Real.log (marginal π K a))

/-- Randomize between channels independently of the state, hiding the randomizer. -/
def mix (t : unitInterval) (K L : S → FinDist A) (s : S) : FinDist A :=
  FinDist.mixture t (K s) (L s)

theorem marginal_mix (π : FinDist S) (t : unitInterval) (K L : S → FinDist A) (a : A) :
    marginal π (mix t K L) a =
      (t : ℝ) * marginal π K a + (1 - (t : ℝ)) * marginal π L a := by
  simp only [marginal, mix, FinDist.mixture_pmf, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

theorem information_const (π : FinDist S) (d : FinDist A) :
    information π (fun _ ↦ d) = 0 := by
  simp only [information, marginal, ← Finset.sum_mul, π.sum_one, one_mul, sub_self,
    Finset.sum_const_zero]

theorem continuous_information (π : FinDist S) :
    Continuous (information π (A := A)) := by
  have coord (s : S) (a : A) : Continuous (fun K : S → FinDist A ↦ (K s).pmf a) :=
    (continuous_apply a).comp (continuous_subtype_val.comp (continuous_apply s))
  refine continuous_finsetSum _ fun a _ ↦ Continuous.sub
    (continuous_finsetSum _ fun s _ ↦ continuous_const.mul
      (Real.continuous_mul_log.comp (coord s a))) ?_
  exact Real.continuous_mul_log.comp (show Continuous (fun K ↦ marginal π K a) from
    continuous_finsetSum _ fun s _ ↦ continuous_const.mul (coord s a))

private def gap (x y : ℝ) := x * Real.log x - x * Real.log y - x + y

private lemma perspective {x y : ℝ} (h : y = 0 → x = 0) :
    gap x y = y * (x / y * Real.log (x / y)) - x + y := by
  by_cases hy : y = 0
  · simp [gap, h hy, hy]
  by_cases hx : x = 0
  · simp [gap, hx]
  rw [Real.log_div hx hy, ← mul_assoc, mul_div_cancel₀ x hy]
  unfold gap
  ring

private lemma gap_convex {x y u v a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : y = 0 → x = 0) (k : v = 0 → u = 0)
    (ha : 0 < a) (hb : 0 < b) :
    gap (a*x+b*u) (a*y+b*v) ≤ a * gap x y + b * gap u v := by
  have hyx : y * (x / y) = x := by
    by_cases he : y = 0
    · simp [he, h he]
    exact mul_div_cancel₀ _ he
  have hvu : v * (u / v) = u := by
    by_cases he : v = 0
    · simp [he, k he]
    exact mul_div_cancel₀ _ he
  rcases (add_nonneg (mul_nonneg ha.le hy) (mul_nonneg hb.le hv)).eq_or_lt with he | hd
  · have ey : y = 0 := by nlinarith
    have ev : v = 0 := by nlinarith
    simp [gap, ey, ev, h ey, k ev]
  let d := a*y+b*v
  have j := Real.convexOn_mul_log.2 (show x / y ∈ Set.Ici (0:ℝ) from div_nonneg hx hy)
    (show u / v ∈ Set.Ici (0:ℝ) from div_nonneg hu hv)
    (show 0 ≤ a*y/d from div_nonneg (mul_nonneg ha.le hy) hd.le)
    (show 0 ≤ b*v/d from div_nonneg (mul_nonneg hb.le hv) hd.le)
    (by rw [← add_div]; exact div_self hd.ne')
  have e : a*y/d * (x/y) + b*v/d * (u/v) = (a*x+b*u)/d := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc a, mul_assoc b, hyx, hvu, add_div]
  simp only [smul_eq_mul, e] at j
  have hj := mul_le_mul_of_nonneg_left j hd.le
  change d * _ ≤ d * _ at hj
  rw [mul_add d, ← mul_assoc d (a*y/d), mul_div_cancel₀ _ hd.ne', ← mul_assoc d (b*v/d),
    mul_div_cancel₀ _ hd.ne'] at hj
  rw [perspective (fun hz ↦ (hd.ne' hz).elim), perspective h, perspective k]
  dsimp [d] at hj
  linarith

private lemma marginal_nonneg (π : FinDist S) (K : S → FinDist A) (a : A) :
    0 ≤ marginal π K a :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (π.nonneg s) ((K s).nonneg a)

private lemma null_entry {π : FinDist S} {s : S} (hs : 0 < π.pmf s)
    (K : S → FinDist A) (a : A) (h : marginal π K a = 0) : (K s).pmf a = 0 := by
  have le : π.pmf s * (K s).pmf a ≤ marginal π K a :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (π.nonneg i) ((K i).nonneg a))
      (Finset.mem_univ s)
  exact le_antisymm (nonpos_of_mul_nonpos_right (le.trans h.le) hs) ((K s).nonneg a)

private lemma expand (π : FinDist S) (K : S → FinDist A) :
    information π K = ∑ a, ∑ s, π.pmf s * gap ((K s).pmf a) (marginal π K a) := by
  apply Finset.sum_congr rfl
  intro a _
  simp only [gap, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul, π.sum_one, one_mul]
  unfold marginal
  ring

/-- Mixing channels weakly reduces the average information bill. -/
theorem information_mix_le (π : FinDist S) (K L : S → FinDist A) (t : unitInterval)
    (ht : 0 < (t : ℝ)) (ht' : (t : ℝ) < 1) :
    information π (mix t K L) ≤
      (t : ℝ) * information π K + (1 - (t : ℝ)) * information π L := by
  simp only [expand, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro s _
  rcases (π.nonneg s).eq_or_lt with hs | hs
  · simp only [← hs, zero_mul, mul_zero, add_zero, le_refl]
  rw [marginal_mix, mul_left_comm (t : ℝ), mul_left_comm (1 - (t : ℝ)), ← mul_add]
  exact mul_le_mul_of_nonneg_left (gap_convex ((K s).nonneg a) (marginal_nonneg π K a)
    ((L s).nonneg a) (marginal_nonneg π L a) (null_entry hs K a) (null_entry hs L a)
    ht (sub_pos.mpr ht')) hs.le

private lemma gap_spec {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) :
    0 ≤ gap x y ∧ (gap x y = 0 ↔ x = y) := by
  by_cases he : x = y
  · simp [gap, he]
  have hp : 0 < y := hy.lt_of_ne (fun e ↦ he ((h e.symm).trans e))
  have hne : x / y ≠ 1 := mt (div_eq_one_iff_eq hp.ne').mp he
  have hlt := mul_lt_mul_of_pos_left
    (Real.self_sub_one_lt_mul_log (div_nonneg hx hy) hne) hp
  rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one] at hlt
  have pos : 0 < gap x y := by rw [perspective h]; linarith
  exact ⟨pos.le, iff_of_false pos.ne' he⟩

private lemma cell_nonneg (π : FinDist S) (K : S → FinDist A) (a : A) (s : S) :
    0 ≤ π.pmf s * gap ((K s).pmf a) (marginal π K a) := by
  rcases (π.nonneg s).eq_or_lt with h | h
  · rw [← h, zero_mul]
  exact mul_nonneg h.le (gap_spec ((K s).nonneg a) (marginal_nonneg π K a)
    (null_entry h K a)).1

theorem information_nonneg (π : FinDist S) (K : S → FinDist A) : 0 ≤ information π K := by
  rw [expand]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun s _ ↦ cell_nonneg π K a s

/-- At zero information all states in the support induce the same action law.
Choices at impossible states are unrestricted. -/
theorem information_eq_zero_iff (π : FinDist S) (K : S → FinDist A) :
    information π K = 0 ↔ ∀ s, 0 < π.pmf s → ∀ a, (K s).pmf a = marginal π K a := by
  rw [expand, Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ Finset.sum_nonneg fun s _ ↦ cell_nonneg π K a s)]
  constructor
  · intro h s hs a
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ cell_nonneg π K a i)).mp
      (h a (Finset.mem_univ a)) s (Finset.mem_univ s)
    exact (gap_spec ((K s).nonneg a) (marginal_nonneg π K a) (null_entry hs K a)).2.mp
      ((mul_eq_zero.mp z).resolve_left hs.ne')
  · intro h a _
    apply Finset.sum_eq_zero
    intro s _
    rcases (π.nonneg s).eq_or_lt with hs | hs
    · rw [← hs, zero_mul]
    rw [h s hs a]
    simp [gap]

end MathEconLib.Decision.Channel
