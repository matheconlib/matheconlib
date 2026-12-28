/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact regret of a choice under common linear shocks

Each alternative loses a linear amount under the same coordinatewise shock.
A rival can exploit only the positive part of the difference in exposures.
The maximizing corner depends on that rival. A finite menu gives an attaining
pair and the first radius at which a rival catches the incumbent.
-/

@[expose] public noncomputable section

namespace MathEconLib.Choice.BoxRegret

open Preferences Finset

variable {A D : Type*} [Fintype D] (v : A → ℝ) (c : A → D → ℝ)
  (d : D → ℝ) (a b : A)

/-- Payoff after a common shock. -/
def score (z : D → ℝ) (i : A) : ℝ := v i - ∑ j, c i j * z j

/-- Coordinate bounds at scale t. -/
def Within (t : ℝ) (z : D → ℝ) : Prop := ∀ j, 0 ≤ z j ∧ z j ≤ t * d j

/-- Maximum relative loss per unit scale against b. -/
def exposure : ℝ := ∑ j, max (c a j - c b j) 0 * d j

/-- Shock the coordinates where a loses more than b. -/
def corner (t : ℝ) (j : D) : ℝ := if c b j ≤ c a j then t * d j else 0

omit [Fintype D] in
theorem corner_mem (hd : ∀ j, 0 ≤ d j) {t : ℝ} (ht : 0 ≤ t) :
    Within d t (corner c d a b t) := by
  intro j
  have h := mul_nonneg ht (hd j)
  unfold corner
  split <;> simp [h]

theorem gap_eq (z : D → ℝ) :
    score v c z b - score v c z a =
      v b - v a + ∑ j, (c a j - c b j) * z j := by
  simp only [score, sub_mul, sum_sub_distrib]
  ring

theorem gap_le {t : ℝ} {z : D → ℝ} (hz : Within d t z) :
    score v c z b - score v c z a ≤ v b - v a + t * exposure c d a b := by
  rw [gap_eq, exposure, mul_sum]
  refine add_le_add le_rfl (sum_le_sum fun j _ ↦ ?_)
  calc
    _ ≤ max (c a j - c b j) 0 * (t * d j) :=
      mul_le_mul (le_max_left _ _) (hz j).2 (hz j).1 (le_max_right _ _)
    _ = _ := by ring

theorem gap_corner (t : ℝ) :
    score v c (corner c d a b t) b - score v c (corner c d a b t) a =
      v b - v a + t * exposure c d a b := by
  rw [gap_eq, exposure, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : c b j ≤ c a j
  · rw [corner, ite_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [corner, ite_eq_right h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    ring

/-- A finite list of margin tests handles every shock, including ties. -/
theorem robust_iff (S : Set A) (hd : ∀ j, 0 ≤ d j) {t : ℝ} (ht : 0 ≤ t) :
    (∀ z, Within d t z → a ∈ maximizers (Preference.ofUtility (score v c z)) S) ↔
      a ∈ S ∧ ∀ i ∈ S, t * exposure c d a i ≤ v a - v i := by
  constructor
  · intro h
    refine ⟨(h _ (corner_mem c d a a hd ht)).1, fun i hi ↦ ?_⟩
    have hle : score v c (corner c d a i t) i ≤ score v c (corner c d a i t) a :=
      (h _ (corner_mem c d a i hd ht)).2 hi
    linarith [gap_corner v c d a i t]
  · rintro ⟨ha, h⟩ z hz
    refine ⟨ha, fun i hi ↦ ?_⟩
    change score v c z i ≤ score v c z a
    linarith [gap_le v c d a i hz, h i hi]

/-- One shock and one rival jointly attain the worst regret. -/
theorem worst_attained (S : Finset A) (ha : a ∈ S) (hd : ∀ j, 0 ≤ d j)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ i ∈ S, ∃ z, Within d t z ∧
      score v c z i - score v c z a = v i - v a + t * exposure c d a i ∧
      ∀ k ∈ S, ∀ w, Within d t w →
        score v c w k - score v c w a ≤ score v c z i - score v c z a := by
  obtain ⟨i, hi, h⟩ := S.exists_max_image
    (fun k ↦ v k - v a + t * exposure c d a k) ⟨a, ha⟩
  refine ⟨i, hi, _, corner_mem c d a i hd ht, gap_corner v c d a i t, ?_⟩
  intro k hk w hw
  rw [gap_corner]
  exact (gap_le v c d a k hw).trans (h k hk)

/-- With a nominal winner and an exposed rival, the smallest margin/exposure
ratio is attained. The winner is robust exactly through that closed threshold. -/
theorem radius (S : Finset A) (ha : a ∈ maximizers (Preference.ofUtility v) (S : Set A))
    (hd : ∀ j, 0 ≤ d j) (hex : ∃ i ∈ S, 0 < exposure c d a i) :
    ∃ i ∈ S, 0 < exposure c d a i ∧
      ∀ t : ℝ, 0 ≤ t →
        ((∀ z, Within d t z →
          a ∈ maximizers (Preference.ofUtility (score v c z)) (S : Set A)) ↔
          t ≤ (v a - v i) / exposure c d a i) := by
  classical
  let T := S.filter fun i ↦ 0 < exposure c d a i
  obtain ⟨k, hk, hk'⟩ := hex
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image
    (fun j ↦ (v a - v j) / exposure c d a j) ⟨k, mem_filter.mpr ⟨hk, hk'⟩⟩
  obtain ⟨his, hip⟩ := mem_filter.mp hi
  refine ⟨i, his, hip, fun t ht ↦ ?_⟩
  rw [robust_iff v c d a _ hd ht]
  refine ⟨fun h ↦ (le_div_iff₀ hip).mpr (h.2 i his), fun h ↦ ⟨ha.1, ?_⟩⟩
  intro j hj
  by_cases hp : 0 < exposure c d a j
  · exact (le_div_iff₀ hp).mp (h.trans (hmin j (mem_filter.mpr ⟨hj, hp⟩)))
  · have hjv : v j ≤ v a := ha.2 hj
    exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)).trans (sub_nonneg.mpr hjv)

/-- An incumbent survives shocks of every scale exactly when no rival can
gain relative to it along any enabled coordinate. -/
theorem all_scales_iff (S : Set A) (ha : a ∈ maximizers (Preference.ofUtility v) S)
    (hd : ∀ j, 0 ≤ d j) :
    (∀ t : ℝ, 0 ≤ t → ∀ z, Within d t z →
      a ∈ maximizers (Preference.ofUtility (score v c z)) S) ↔
      ∀ i ∈ S, exposure c d a i ≤ 0 := by
  constructor
  · intro h i hi
    apply le_of_not_gt
    intro hp
    have hv : v i ≤ v a := ha.2 hi
    let t := (v a - v i + 1) / exposure c d a i
    have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
    have hle := ((robust_iff v c d a S hd ht).mp (h t ht)).2 i hi
    unfold t at hle
    rw [div_mul_cancel₀ _ hp.ne'] at hle
    linarith
  · intro h t ht
    refine (robust_iff v c d a S hd ht).mpr ⟨ha.1, fun i hi ↦ ?_⟩
    have hv : v i ≤ v a := ha.2 hi
    exact (mul_nonpos_of_nonneg_of_nonpos ht (h i hi)).trans (sub_nonneg.mpr hv)

end MathEconLib.Choice.BoxRegret
