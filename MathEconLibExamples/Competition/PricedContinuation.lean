/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
public import MathEconLibExamples.Competition.Organizer
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supported continuations from finite production recipes

Finite activity specialization of Imas, Koh and Legg, *Organizing Intelligence*
(2026), Lemma 1 and Theorem 1, https://arxiv.org/abs/2611.05417.
Activity levels are real, nonnegative and uncapped except by resources.
A different technology can be supplied for each target, so eligibility can
depend on market size. Resource costs already include reservation wages.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Organizer

open MathEconLib.Optimization.FiniteLP

/-- Each column is one recipe. Rows record labor requirements by type. -/
structure Recipes (I J : Type*) where
  labor : Matrix I J ℝ
  stock : I → ℝ
  yieldPerUnit : J → ℝ
  cost : J → ℝ
  use_nonneg : ∀ i j, 0 ≤ labor i j
  supply : ∀ i, 0 ≤ stock i
  produces : ∀ j, 0 ≤ yieldPerUnit j
  expense : ∀ j, 0 ≤ cost j

variable {I J : Type*} [Fintype I] [Fintype J]

namespace Recipes

variable (R : Recipes I J) {Q p : ℝ} {x : J → ℝ} {u : I → ℝ}

/-- One equality row requires exact delivery, without free disposal. -/
def row : Matrix Unit J ℝ := fun _ ↦ R.yieldPerUnit

def Delivers (Q : ℝ) (x : J → ℝ) : Prop :=
  Balanced R.labor R.stock R.row (fun _ ↦ Q) x

/-- Maximize negative costs. The LP equality multiplier is minus the output price. -/
structure Priced (Q : ℝ) (x : J → ℝ) (p : ℝ) (u : I → ℝ) : Prop where
  plan : R.Delivers Q x
  price : 0 ≤ p
  cover : Supports R.labor R.row (-R.cost) u (fun _ ↦ -p)
  tight : dotProduct (-R.cost) x =
    dotProduct R.stock u + dotProduct (fun _ : Unit ↦ Q) (fun _ ↦ -p)

theorem idle : R.Delivers 0 0 := by
  refine ⟨⟨fun _ ↦ le_rfl, fun i ↦ ?_⟩, fun j ↦ ?_⟩
  · simpa using R.supply i
  · simp

theorem cost_nonneg (hx : R.Delivers Q x) : 0 ≤ dotProduct R.cost x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (R.expense j) (hx.1.1 j)

/-- Every feasible output has an attaining plan and supporting prices.
At zero choose the idle plan and zero prices, even for a degenerate menu. -/
theorem attain (hx : R.Delivers Q x) :
    ∃ y p u, R.Priced Q y p u := by
  have hQ : 0 ≤ Q := by
    rw [← hx.2 ()]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (R.produces j) (hx.1.1 j)
  rcases hQ.eq_or_lt with he | hp
  · subst Q
    refine ⟨0, 0, 0, R.idle, le_rfl, ⟨fun _ ↦ le_rfl, fun j ↦ ?_⟩, ?_⟩
    · simp [Matrix.mulVec, dotProduct, R.expense j]
    · simp
  obtain ⟨y, u, v, hy, hu, hv⟩ := strong_mixed (c := -R.cost) hx
    ⟨0, fun z hz ↦ by rw [neg_dotProduct]; exact neg_nonpos.mpr (R.cost_nonneg hz)⟩
  have hc := R.cost_nonneg hy
  have hs : 0 ≤ dotProduct R.stock u :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (R.supply i) (hu.1 i)
  have hbill : -dotProduct R.cost y = dotProduct R.stock u + Q * v () := by
    rw [← neg_dotProduct, hv]
    simp [dotProduct]
  have hsign : 0 ≤ -v () := by
    apply neg_nonneg.mpr
    apply le_of_not_gt
    intro h
    linarith [mul_pos hp h]
  have he : (fun _ : Unit ↦ - -v ()) = v := by funext i; cases i; simp
  exact ⟨y, -v (), u, hy, hsign, he.symm ▸ hu, by rw [he]; exact hv⟩

variable {R}

theorem Priced.le (h : R.Priced Q x p u) {y : J → ℝ} (hy : R.Delivers Q y) :
    dotProduct R.cost x ≤ dotProduct R.cost y := by
  have he := (weak_mixed hy h.cover).trans_eq h.tight.symm
  simpa only [neg_dotProduct, neg_le_neg_iff] using he

/-- The same prices support every tied optimum. -/
theorem Priced.transfer (h : R.Priced Q x p u) {y : J → ℝ} (hy : R.Delivers Q y)
    (hle : dotProduct R.cost y ≤ dotProduct R.cost x) : R.Priced Q y p u := by
  refine ⟨hy, h.price, h.cover, ?_⟩
  rw [← h.tight, neg_dotProduct, neg_dotProduct, le_antisymm hle (h.le hy)]

theorem Priced.scarcity (h : R.Priced Q x p u) (i : I) :
    u i * (R.stock i - R.labor.mulVec x i) = 0 := by
  rw [mul_comm]
  exact ((eq_iff_complementary_slackness_mixed h.plan h.cover).mp h.tight).1 i

theorem Priced.no_entry (h : R.Priced Q x p u) (j : J) :
    p * R.yieldPerUnit j ≤ R.cost j + R.labor.transpose.mulVec u j := by
  have he := h.cover.2 j
  have hr : R.row.transpose.mulVec (fun _ ↦ -p) j = R.yieldPerUnit j * -p := by
    simp [Matrix.mulVec, dotProduct, row]
  rw [hr, Pi.neg_apply] at he
  linarith

theorem Priced.active (h : R.Priced Q x p u) (j : J) (hj : 0 < x j) :
    p * R.yieldPerUnit j = R.cost j + R.labor.transpose.mulVec u j := by
  have hs := ((eq_iff_complementary_slackness_mixed h.plan h.cover).mp h.tight).2 j
  have he := (mul_eq_zero.mp hs).resolve_right hj.ne'
  have hr : R.row.transpose.mulVec (fun _ ↦ -p) j = R.yieldPerUnit j * -p := by
    simp [Matrix.mulVec, dotProduct, row]
  rw [hr, Pi.neg_apply] at he
  linarith

theorem Priced.clears (h : R.Priced Q x p u) :
    p * Q = dotProduct R.cost x + ∑ i, u i * R.labor.mulVec x i := by
  have hs : dotProduct R.stock u = ∑ i, u i * R.labor.mulVec x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linarith [h.scarcity i]
  have he := h.tight
  rw [neg_dotProduct, hs, show dotProduct (fun _ : Unit ↦ Q) (fun _ ↦ -p) = Q * -p by
    simp [dotProduct]] at he
  linarith

end Recipes

end MathEconLibExamples.Organizer
