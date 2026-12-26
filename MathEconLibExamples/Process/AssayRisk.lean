/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Buying a blend under uncertain feed assays

A recipe is purchased before assays are known. Each feed can lose a specified
amount of assay, multiplied by a shock in [0,1]. A common budget limits the sum
of the shocks. This is deterministic robustness, with no probability assumptions.
Physical applications supply mass fractions and plausible assay losses.
-/

@[expose] public section

namespace MathEconLibExamples.AssayRisk

open MathEconLib MathEconLib.Preferences

variable {I : Type*} [Fintype I]

/-- Allow simultaneous fractional deviations. -/
def allowed (B : ℝ) (z : I → ℝ) : Prop :=
  (∀ i, z i ∈ Set.Icc 0 1) ∧ ∑ i, z i ≤ B

/-- Quality component delivered after a shock. -/
noncomputable def quality (a d x z : I → ℝ) : ℝ :=
  ∑ i, (a i - d i * z i) * x i

/-- A minimum component mass must be delivered in every allowed scenario. -/
def recipes (a d : I → ℝ) (B M Q : ℝ) : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = M ∧ ∀ z, allowed B z → Q ≤ quality a d x z}

/-- Cost before assay uncertainty resolves. -/
noncomputable def cost (p x : I → ℝ) : ℝ := ∑ i, p i * x i

variable {a d x z p : I → ℝ} {B M Q t b m : ℝ}

/-- A threshold on exposed component mass gives a lower bound on delivery. -/
theorem quality_bound (a d x : I → ℝ) (ht : 0 ≤ t) (hz : allowed B z) :
    (∑ i, a i * x i) - (t * B + ∑ i, max 0 (d i * x i - t)) ≤ quality a d x z := by
  have h (i : I) : a i * x i - (a i - d i * z i) * x i ≤
      t * z i + max 0 (d i * x i - t) := by
    have hu := mul_le_mul_of_nonneg_right (le_max_right 0 (d i * x i - t)) (hz.1 i).1
    have hv := mul_le_mul_of_nonneg_left (hz.1 i).2 (le_max_left 0 (d i * x i - t))
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  unfold quality
  linarith [mul_le_mul_of_nonneg_left hz.2 ht]

/-- A single admissible adverse scenario can certify a procurement cost floor. -/
theorem cost_floor (hy : x ∈ recipes a d B M Q) (hz : allowed B z) (hm : 0 ≤ m)
    (hp : ∀ i, b + m * (a i - d i * z i) ≤ p i) :
    b * M + m * Q ≤ cost p x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_right (hp i) (hy.1 i)
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hy.2.1] at h
  have hu := mul_le_mul_of_nonneg_left (hy.2.2 z hz) hm
  unfold quality at hu
  unfold cost
  linarith

/-- Combine a robust delivery bound with a matching cost floor. -/
theorem optimal (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = M) (ht : 0 ≤ t)
    (hq : Q ≤ (∑ i, a i * x i) - (t * B + ∑ i, max 0 (d i * x i - t)))
    (hz : allowed B z) (hm : 0 ≤ m) (hp : ∀ i, b + m * (a i - d i * z i) ≤ p i)
    (he : cost p x = b * M + m * Q) :
    x ∈ Choice.maximizers (Preference.ofUtility fun y ↦ -cost p y) (recipes a d B M Q) := by
  rw [Choice.mem_maximizers_ofUtility]
  refine ⟨⟨hx, hs, fun _ hu ↦ hq.trans (quality_bound a d x ht hu)⟩, fun y hy ↦ ?_⟩
  exact neg_le_neg (he.trans_le (cost_floor hy hz hm hp))

/-- One full deviation can strike either feed. Five units of each guarantee
nine units of component and minimize cost at unit prices two and four. -/
example : (fun _ : Bool ↦ (5 : ℝ)) ∈ Choice.maximizers
    (Preference.ofUtility fun y ↦ -cost (fun i ↦ if i then 2 else 4) y)
    (recipes (fun _ ↦ 1) (fun _ ↦ 0.2) 1 10 9) := by
  apply optimal (t := 1) (z := fun i ↦ if i then 1 else 0) (b := -6) (m := 10)
  all_goals norm_num [cost, allowed, Bool.forall_bool, Set.mem_Icc, max_def]

end MathEconLibExamples.AssayRisk
