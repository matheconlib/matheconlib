/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.SharedInvestment
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endogenous resource acquisition

An offer releases a signed vector of resources. Negative releases can encode
a draw on a common cash account. Each offer has a linear and a quadratic
cost in welfare units. A disabled offer releases nothing and retains its
nonnegative costs, so setting its quantity to zero is always weakly better.

The crucial quantifier is over old supporting prices. Separate prices can
rule out individual purchases even when no common price rules out a bundle.
See Boyd and Vandenberghe, *Convex Optimization* (2004), §5.6.2.
-/

@[expose] public section

namespace MathEconLib.Optimization.ResourceAcquisition

open MathEconLib.Optimization FiniteLP SharedInvestment

variable {I J R : Type*} [Fintype I] [Fintype J] [Fintype R] [DecidableEq J]
variable {A : Matrix R I ℝ} {D : Matrix R J ℝ} {S : Finset J}
variable {b p : R → ℝ} {c g x : I → ℝ} {k h : J → ℝ}

/-- Production consumes resources and enabled acquisitions release them. -/
noncomputable def rows (A : Matrix R I ℝ) (D : Matrix R J ℝ) (S : Finset J) :
    Matrix R (I ⊕ J) ℝ :=
  fun r ↦ Sum.elim (A r) fun j ↦ if j ∈ S then -D r j else 0

/-- Strict improvement over the incumbent with no purchases. -/
def Gain (A : Matrix R I ℝ) (b : R → ℝ) (c g x : I → ℝ)
    (D : Matrix R J ℝ) (k h : J → ℝ) (S : Finset J) : Prop :=
  ∃ y, Feasible (rows A D S) b y ∧
    welfare c g x < welfare (Sum.elim c (-k)) (Sum.elim g h) y

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem convexCosts (hg : ∀ i, 0 ≤ g i) (hh : ∀ j, 0 ≤ h j) :
    ∀ a, 0 ≤ Sum.elim g h a := Sum.rec hg hh

omit [Fintype R] in
private theorem initial (hx : Feasible A b x) :
    Feasible (rows A D S) b (Sum.elim x 0) := by
  refine ⟨Sum.rec hx.1 (fun _ ↦ le_rfl), fun r ↦ ?_⟩
  simpa [rows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hx.2 r

omit [Fintype I] [Fintype J] in
private theorem bill (A : Matrix R I ℝ) (D : Matrix R J ℝ) (S : Finset J)
    (p : R → ℝ) (j : J) :
    (rows A D S).transpose.mulVec p (.inr j) =
      if j ∈ S then -D.transpose.mulVec p j else 0 := by
  by_cases hj : j ∈ S <;>
    simp [Matrix.mulVec, dotProduct, rows, hj, Finset.sum_neg_distrib]

/-- A price supports zero purchases precisely when it supports production
and values every available package at or below its initial marginal cost. -/
theorem zero_priced_iff (hx : Feasible A b x) (hk : ∀ j, 0 ≤ k j) :
    Priced (rows A D S) b (Sum.elim c (-k)) (Sum.elim g h) (Sum.elim x 0) p ↔
      Priced A b c g x p ∧ ∀ j ∈ S, D.transpose.mulVec p j ≤ k j := by
  have he : dotProduct (marginal (Sum.elim c (-k)) (Sum.elim g h) (Sum.elim x 0))
      (Sum.elim x 0) = dotProduct (marginal c g x) x := by
    simp [dotProduct, Fintype.sum_sum_type, marginal]
  constructor
  · rintro ⟨_, ⟨hp, hc⟩, hb⟩
    refine ⟨⟨hx, ⟨hp, fun i ↦ hc (.inl i)⟩, he.symm.trans hb⟩, fun j hj ↦ ?_⟩
    simpa [bill, hj, marginal] using hc (.inr j)
  · rintro ⟨⟨_, ⟨hp, hc⟩, hb⟩, hd⟩
    refine ⟨initial hx, ⟨hp, ?_⟩, he.trans hb⟩
    rintro (i | j)
    · exact hc i
    · by_cases hj : j ∈ S
      · simpa [bill, hj, marginal] using hd j hj
      · simpa [bill, hj, marginal] using hk j

/-- No boundedness assumption is needed to detect profitable entry. -/
theorem no_gain_iff (hx : Feasible A b x) (hg : ∀ i, 0 ≤ g i)
    (hk : ∀ j, 0 ≤ k j) (hh : ∀ j, 0 ≤ h j) :
    ¬ Gain A b c g x D k h S ↔
      ∃ p, Priced A b c g x p ∧ ∀ j ∈ S, D.transpose.mulVec p j ≤ k j := by
  simp_rw [← zero_priced_iff (h := h) hx hk, ← optimal_iff (convexCosts hg hh)]
  simp [Gain, Optimal, initial (D := D) (S := S) hx, welfare, Fintype.sum_sum_type]

/-- Separate price witnesses can coexist with strict joint improvement
exactly when the price tests have no common witness. -/
theorem complementarity_iff (hx : Feasible A b x) (hg : ∀ i, 0 ≤ g i)
    (hk : ∀ j, 0 ≤ k j) (hh : ∀ j, 0 ≤ h j) :
    ((∀ j ∈ S, ¬ Gain A b c g x D k h {j}) ∧ Gain A b c g x D k h S) ↔
      (∀ j ∈ S, ∃ p, Priced A b c g x p ∧ D.transpose.mulVec p j ≤ k j) ∧
      ∀ p, Priced A b c g x p → ∃ j ∈ S, k j < D.transpose.mulVec p j := by
  rw [← @not_not (Gain A b c g x D k h S)]
  simp only [no_gain_iff hx hg hk hh, Finset.mem_singleton, forall_eq]
  simp

variable {y : I ⊕ J → ℝ}

/-- On a bounded joint feasible set an optimal production and acquisition
plan exists together with prices for all rows. -/
theorem exists_plan (hx : Feasible A b x) {u : I ⊕ J → ℝ}
    (hu : ∀ z, Feasible (rows A D S) b z → z ≤ u) (c g : I → ℝ) (k h : J → ℝ) :
    ∃ y p, Optimal (rows A D S) b (Sum.elim c (-k)) (Sum.elim g h) y ∧
      Priced (rows A D S) b (Sum.elim c (-k)) (Sum.elim g h) y p :=
  exists_priced (initial hx) hu _ _

/-- Marginal resource value cannot exceed marginal cost. Funded offers tie. -/
theorem purchase_rule
    (hp : Priced (rows A D S) b (Sum.elim c (-k)) (Sum.elim g h) y p)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ j, 0 ≤ h j) {j : J} (hj : j ∈ S) :
    D.transpose.mulVec p j ≤ k j + 2 * h j * y (.inr j) ∧
      (0 < y (.inr j) → D.transpose.mulVec p j = k j + 2 * h j * y (.inr j)) := by
  have hl := hp.2.1.2 (.inr j)
  have he := ((hp.exact_iff (convexCosts hg hh) hp.1).mp
    (by simp [dotProduct])).2.1 (.inr j)
  simp [bill, hj, marginal] at hl
  refine ⟨by linarith, fun hy ↦ ?_⟩
  have hz := (mul_eq_zero.mp he).resolve_right hy.ne'
  simp [bill, hj, marginal] at hz
  linarith

/-- Positive curvature determines the exact order quantity given clearing prices. -/
theorem quantity
    (hp : Priced (rows A D S) b (Sum.elim c (-k)) (Sum.elim g h) y p)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ j, 0 ≤ h j) {j : J} (hj : j ∈ S) (hj' : 0 < h j) :
    y (.inr j) = max 0 ((D.transpose.mulVec p j - k j) / (2 * h j)) := by
  obtain ⟨hl, he⟩ := purchase_rule hp hg hh hj
  have ht : 0 < 2 * h j := by linarith
  rcases (hp.1.1 (.inr j)).eq_or_lt with hz | hy
  · rw [← hz] at hl ⊢
    exact (max_eq_left ((div_le_iff₀ ht).mpr (by linarith))).symm
  · have hu : (D.transpose.mulVec p j - k j) / (2 * h j) = y (.inr j) :=
      (div_eq_iff ht.ne').mpr (by linarith [he hy])
    rw [hu, max_eq_right hy.le]

/-- Add a cash account. Each unit of offer j spends w j from that account. -/
noncomputable def financed (D : Matrix R J ℝ) (w : J → ℝ) : Matrix (R ⊕ Unit) J ℝ :=
  Sum.elim D fun _ ↦ -w

/-- At joint prices every enabled offer's marginal surplus per dollar is
bounded by the cash multiplier. Every purchased offer attains that bound. -/
theorem per_dollar {B : Matrix (R ⊕ Unit) I ℝ} {d q : R ⊕ Unit → ℝ} {w : J → ℝ}
    (hp : Priced (rows B (financed D w) S) d (Sum.elim c (-k)) (Sum.elim g h) y q)
    (hg : ∀ i, 0 ≤ g i) (hh : ∀ j, 0 ≤ h j) {j : J} (hj : j ∈ S) (hw : 0 < w j) :
    let rate := (D.transpose.mulVec (fun r ↦ q (.inl r)) j - k j -
      2 * h j * y (.inr j)) / w j
    rate ≤ q (.inr ()) ∧ (0 < y (.inr j) → rate = q (.inr ())) := by
  have hb : (financed D w).transpose.mulVec q j =
      D.transpose.mulVec (fun r ↦ q (.inl r)) j - w j * q (.inr ()) := by
    rw [show (financed D w).transpose.mulVec q j = ∑ a, financed D w a j * q a from rfl]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, sub_eq_add_neg]
    rw [← neg_mul]
    rfl
  obtain ⟨hl, he⟩ := purchase_rule hp hg hh hj
  rw [hb] at hl he
  exact ⟨(div_le_iff₀ hw).mpr (by linarith),
    fun hy ↦ (div_eq_iff hw.ne').mpr (by linarith [he hy])⟩

/-- Test the next dollar against a hurdle rate t. A portfolio can beat the
charge t per dollar spent exactly when every incumbent supporting price
has some enabled offer above the hurdle. The offer may depend on the price. -/
theorem beat_hurdle_iff (hx : Feasible A b x) (hg : ∀ i, 0 ≤ g i)
    (hk : ∀ j, 0 ≤ k j) (hh : ∀ j, 0 ≤ h j) {w : J → ℝ} (hw : ∀ j, 0 < w j)
    {t : ℝ} (ht : 0 ≤ t) :
    Gain A b c g x D (fun j ↦ k j + t * w j) h S ↔
      ∀ p, Priced A b c g x p → ∃ j ∈ S, t < (D.transpose.mulVec p j - k j) / w j := by
  have hc (j : J) := add_nonneg (hk j) (mul_nonneg ht (hw j).le)
  rw [← @not_not (Gain A b c g x D _ h S), no_gain_iff hx hg hc hh]
  simp only [not_exists, not_and, not_forall, not_le, lt_div_iff₀ (hw _), lt_sub_iff_add_lt]
  simp [add_comm]

/-- A single joint plan beats all standalone plans exactly when none of
the standalone optimizers admits a joint price certificate. Each standalone
optimizer must also be feasible in the joint market, as when it orders zero
of all other offers. The joint feasible set need not be bounded. -/
theorem beats_every_singleton_iff {z : J → I ⊕ J → ℝ}
    (hs : S.Nonempty) (hg : ∀ i, 0 ≤ g i) (hh : ∀ j, 0 ≤ h j)
    (ho : ∀ j ∈ S, Optimal (rows A D {j}) b (Sum.elim c (-k)) (Sum.elim g h) (z j))
    (hf : ∀ j ∈ S, Feasible (rows A D S) b (z j)) :
    (∃ v, Feasible (rows A D S) b v ∧ ∀ j ∈ S, ∀ u, Feasible (rows A D {j}) b u →
      welfare (Sum.elim c (-k)) (Sum.elim g h) u <
        welfare (Sum.elim c (-k)) (Sum.elim g h) v) ↔
    ∀ j ∈ S, ¬ ∃ p, Priced (rows A D S) b (Sum.elim c (-k)) (Sum.elim g h) (z j) p := by
  simp_rw [← optimal_iff (convexCosts hg hh)]
  constructor
  · rintro ⟨v, hv, hbetter⟩ j hj hopt
    exact (hbetter j hj _ (ho j hj).1).not_ge (hopt.2 v hv)
  · intro hnone
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image
      (fun j ↦ welfare (Sum.elim c (-k)) (Sum.elim g h) (z j)) hs
    have hn := hnone i hi
    rw [Optimal, and_iff_right (hf i hi)] at hn
    push Not at hn
    obtain ⟨v, hv, hv'⟩ := hn
    exact ⟨v, hv, fun j hj u hu ↦ lt_of_le_of_lt
      (((ho j hj).2 u hu).trans (hmax j hj)) hv'⟩

end MathEconLib.Optimization.ResourceAcquisition
