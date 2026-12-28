/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.BoxRegret

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sorting relative to a machine benchmark

Imas, Koh and Legg, *Organizing Intelligence* (2026), §6.1, (BID) and
Theorem 2(ii), https://arxiv.org/abs/2611.05417. We take the affine bids
and the wage support inequalities as inputs. We do not derive equilibrium.
For comparative statics we hold the eligible menu and skill prices fixed.

The same choice result applies to procurement when every supplier faces
the same input price increase and contracts differ in pass-through.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.CapabilitySorting

open MathEconLib.Preferences MathEconLib.Choice MathEconLib.Choice.BoxRegret Finset

variable {A D : Type*} [Fintype D] (r : ℝ) (β : A → D → ℝ) (y m : D → ℝ)
  (f g : A)

/-- The bid for a worker with profile y relative to machine m at rental r. -/
def bid (i : A) : ℝ := r + ∑ j, β i j * (y j - m j)

/-- The common rental drops out of the bid comparison. -/
theorem fan :
    bid r β y m f - bid r β y m g = ∑ j, (β f j - β g j) * (y j - m j) := by
  simp only [bid, sub_mul, sum_sub_distrib]
  ring

/-- A worker matched at a supporting wage lies in the firm's winning region. -/
theorem supported {S : Set A} {w : ℝ} (hf : f ∈ S) (he : bid r β y m f = w)
    (hw : ∀ i ∈ S, bid r β y m i ≤ w) :
    f ∈ maximizers (Preference.ofUtility (bid r β y m)) S := by
  refine ⟨hf, fun i hi ↦ ?_⟩
  exact (hw i hi).trans he.ge

theorem sort_iff (S : Set A) :
    f ∈ maximizers (Preference.ofUtility (bid r β y m)) S ↔
      f ∈ S ∧ ∀ i ∈ S, 0 ≤ ∑ j, (β f j - β i j) * (y j - m j) := by
  simp only [← fan r β y m, sub_nonneg]
  rfl

/-- The winning region is a cone with apex at the machine profile. -/
theorem ray {S : Set A} (hf : f ∈ maximizers (Preference.ofUtility (bid r β y m)) S)
    {s : ℝ} (hs : 0 ≤ s) :
    f ∈ maximizers (Preference.ofUtility
      (bid r β (fun j ↦ m j + s * (y j - m j)) m)) S := by
  rw [sort_iff] at hf ⊢
  refine ⟨hf.1, fun i hi ↦ ?_⟩
  refine (mul_nonneg hs (hf.2 i hi)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

theorem bid_shock (z : D → ℝ) :
    bid r β y (m + z) = score (bid r β y m) β z := by
  funext i
  have subAdd (x a b : ℝ) : x - (a + b) = x - a - b := by ring
  simp only [bid, score, Pi.add_apply, subAdd, mul_sub, sum_sub_distrib]
  ring

/-- A finite menu has an exact first switching threshold when some rival can
gain relatively. At the boundary the incumbent still wins weakly. -/
theorem bid_radius (S : Finset A)
    (hf : f ∈ maximizers (Preference.ofUtility (bid r β y m)) (S : Set A))
    (d : D → ℝ) (hd : ∀ j, 0 ≤ d j) (hex : ∃ i ∈ S, 0 < exposure β d f i) :
    ∃ i ∈ S, 0 < exposure β d f i ∧
      ∀ t : ℝ, 0 ≤ t →
        ((∀ z, Within d t z →
          f ∈ maximizers (Preference.ofUtility (bid r β y (m + z))) (S : Set A)) ↔
          t ≤ (∑ j, (β f j - β i j) * (y j - m j)) / exposure β d f i) := by
  simpa only [bid_shock, fan] using radius (bid r β y m) β d f S hf hd hex

/-- Reassignment bounds the change in the top bid between the two firms’ own
changes. With fixed nonnegative skill prices and a machine improvement, even
optimal reassignment cannot increase the top bid. -/
theorem switch_bounds {S : Set A} (z : D → ℝ)
    (hf : f ∈ maximizers (Preference.ofUtility (bid r β y m)) S)
    (hg : g ∈ maximizers (Preference.ofUtility (bid r β y (m + z))) S) :
    -(∑ j, β f j * z j) ≤ bid r β y (m + z) g - bid r β y m f ∧
      bid r β y (m + z) g - bid r β y m f ≤ -(∑ j, β g j * z j) := by
  have h₁ : bid r β y m g ≤ bid r β y m f := hf.2 hg.1
  have h₂ : bid r β y (m + z) f ≤ bid r β y (m + z) g := hg.2 hf.1
  rw [bid_shock] at h₂ ⊢
  simp only [score] at h₂ ⊢
  constructor <;> linarith

/-- Cheapest supplier under every admissible input price rise. The buyer only
needs to cover differences in pass-through, even for very large shared costs. -/
theorem supplier_iff (S : Set A) (cost : A → ℝ) (d : D → ℝ)
    (hd : ∀ j, 0 ≤ d j) {t : ℝ} (ht : 0 ≤ t) :
    (∀ z, Within d t z → f ∈ S ∧ ∀ i ∈ S,
      cost f + ∑ j, β f j * z j ≤ cost i + ∑ j, β i j * z j) ↔
      f ∈ S ∧ ∀ i ∈ S, t * exposure β d f i ≤ cost i - cost f := by
  rw [← show (f ∈ S ∧ ∀ i ∈ S, t * exposure β d f i ≤ -cost f - -cost i) ↔
    (f ∈ S ∧ ∀ i ∈ S, t * exposure β d f i ≤ cost i - cost f) from by
      have negDiff (x y : ℝ) : -x - -y = y - x := by ring
      simp only [negDiff]]
  rw [← robust_iff (fun i ↦ -cost i) β d f S hd ht]
  refine forall_congr' fun z ↦ forall_congr' fun _ ↦ ?_
  change _ ↔ f ∈ S ∧ ∀ i ∈ S, score (fun k ↦ -cost k) β z i ≤ score (fun k ↦ -cost k) β z f
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun _ ↦ ?_
  unfold score
  constructor <;> intro h <;> linarith

/-- Two specialized firms. Improving only the first machine skill by one
creates a tie, while a larger improvement reverses the ranking. -/
theorem switch_example (s : ℝ) :
    let prices := fun (i j : Bool) ↦ if i = j then (1 : ℝ) else 0
    let worker := fun j : Bool ↦ if j then (2 : ℝ) else 1
    let machine := fun j : Bool ↦ if j then s else 0
    bid 1 prices worker machine true - bid 1 prices worker machine false = 1 - s := by
  simp [bid]
  ring

end MathEconLibExamples.CapabilitySorting
