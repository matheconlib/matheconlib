/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.NormNum

/-!
# Least-cost diets with food availability limits

A column gives nutrient yields per divisible unit of food. The authority takes
requirements, delivered prices and stock limits as inputs. Shadow prices bound
cost changes under fixed yields and prices. The worked example uses fictional
units and makes no dietary recommendation.

The reduction to FiniteLP maximizes negative expenditure. Requirement rows
have a minus sign and stock rows have a plus sign.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DietPrices

open MathEconLib.Optimization FiniteLP

variable {F N : Type*} [Fintype F] [Fintype N]

/-- A nonnegative basket meeting all requirements within local stocks. -/
def Adequate (A : Matrix N F ℝ) (r : N → ℝ) (u x : F → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, r j ≤ A.mulVec x j) ∧ ∀ i, x i ≤ u i

/-- Each food's imputed nutrient value is covered by its price plus scarcity rent. -/
def Prices (A : Matrix N F ℝ) (c : F → ℝ) (p : N → ℝ) (q : F → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∀ i, 0 ≤ q i) ∧ ∀ i, A.transpose.mulVec p i ≤ c i + q i

variable {A : Matrix N F ℝ} {r p : N → ℝ} {c u x q : F → ℝ}

/-- A basket and prices that agree on the bill. -/
def Match (A : Matrix N F ℝ) (r : N → ℝ) (u c x : F → ℝ) (p : N → ℝ) (q : F → ℝ) : Prop :=
  Adequate A r u x ∧ Prices A c p q ∧
    dotProduct c x = dotProduct r p - dotProduct u q

section
variable [DecidableEq F]

private def rows (A : Matrix N F ℝ) : Matrix (N ⊕ F) F ℝ :=
  Matrix.of (Sum.elim (fun j i => -A j i) (fun k i => if k = i then 1 else 0))

omit [Fintype N] in
private theorem rows_apply (A : Matrix N F ℝ) (x : F → ℝ) (j : N) :
    (rows A).mulVec x (.inl j) = -A.mulVec x j := by
  simp [Matrix.mulVec, rows, dotProduct, Finset.sum_neg_distrib]

omit [Fintype N] in
private theorem stock_apply (A : Matrix N F ℝ) (x : F → ℝ) (i : F) :
    (rows A).mulVec x (.inr i) = x i := by
  simp [Matrix.mulVec, rows, dotProduct]

private theorem col_apply (A : Matrix N F ℝ) (w : N ⊕ F → ℝ) (i : F) :
    (rows A).transpose.mulVec w i =
      -A.transpose.mulVec (fun j => w (.inl j)) i + w (.inr i) := by
  simp [Matrix.mulVec, rows, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]

omit [Fintype N] in
private theorem feasible_iff :
    Feasible (rows A) (Sum.elim (-r) u) x ↔ Adequate A r u x := by
  simp only [Feasible, Adequate, Sum.forall, rows_apply, stock_apply, Sum.elim_inl,
    Pi.neg_apply, neg_le_neg_iff, Sum.elim_inr]

private theorem covers_iff (w : N ⊕ F → ℝ) :
    Covers (rows A) (-c) w ↔ Prices A c (fun j => w (.inl j)) (fun i => w (.inr i)) := by
  simp only [Covers, Prices, Sum.forall, col_apply, Pi.neg_apply, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  constructor <;> intro h <;> linarith

end

/-- Every admissible price vector gives a lower bound on every adequate bill. -/
theorem weak_duality (hx : Adequate A r u x) (hp : Prices A c p q) :
    dotProduct r p - dotProduct u q ≤ dotProduct c x := by
  classical
  have h := weak (feasible_iff.mpr hx) ((covers_iff (Sum.elim p q)).mpr hp)
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h
  unfold dotProduct
  linarith

/-- Both optima are attained. No strict feasibility is required. -/
theorem strong_duality (hx : Adequate A r u x) (hc : ∀ i, 0 ≤ c i) :
    ∃ y p q, Match A r u c y p q := by
  classical
  obtain ⟨y, w, hy, hw, he⟩ := strong (c := -c) (feasible_iff.mpr hx) ⟨0, by
    intro z hz
    rw [neg_dotProduct, neg_nonpos]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hz.1 i)⟩
  refine ⟨y, _, _, feasible_iff.mp hy, (covers_iff w).mp hw, ?_⟩
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at he
  unfold dotProduct
  linarith

/-- Price only binding requirements and exhausted stocks. Every purchased
food must cover its delivered price plus the scarcity rent exactly. -/
theorem complementary (hx : Adequate A r u x) (hp : Prices A c p q) :
    dotProduct c x = dotProduct r p - dotProduct u q ↔
      (∀ j, (A.mulVec x j - r j) * p j = 0) ∧
      (∀ i, (u i - x i) * q i = 0) ∧
      ∀ i, (c i + q i - A.transpose.mulVec p i) * x i = 0 := by
  classical
  let S : Matrix Empty F ℝ := 0
  have hb : Balanced (rows A) (Sum.elim (-r) u) S 0 x :=
    ⟨feasible_iff.mpr hx, fun j => nomatch j⟩
  have hw : Supports (rows A) S (-c) (Sum.elim p q) 0 := by
    simpa [Supports, S, Covers] using ((covers_iff (Sum.elim p q)).mpr hp)
  have h := eq_iff_complementary_slackness_mixed hb hw
  simp only [Matrix.mulVec_zero, Pi.zero_apply, dotProduct_zero, add_zero,
    Sum.forall, rows_apply, stock_apply, col_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, neg_sub_neg, and_assoc] at h
  rw [← neg_inj, neg_sub]
  have he : dotProduct u q - dotProduct r p = dotProduct (Sum.elim (-r) u) (Sum.elim p q) := by
    simp [dotProduct, Fintype.sum_sum_type, sub_eq_neg_add]
  rw [he, ← neg_dotProduct, h]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [show -A.transpose.mulVec p i + q i - -c i = c i + q i - A.transpose.mulVec p i by ring]

/-- Old prices give a lower support and new prices an upper support for
the bill change, even when requirements and stocks move together. -/
theorem sensitivity {r' p' : N → ℝ} {u' y q' : F → ℝ}
    (h : Match A r u c x p q) (h' : Match A r' u' c y p' q') :
    dotProduct (r' - r) p - dotProduct (u' - u) q ≤ dotProduct c y - dotProduct c x ∧
    dotProduct c y - dotProduct c x ≤ dotProduct (r' - r) p' - dotProduct (u' - u) q' := by
  simp only [sub_dotProduct]
  constructor
  · linarith only [h.2.2, weak_duality h'.1 h.2.1]
  · linarith only [h'.2.2, weak_duality h.1 h'.2.1]

/-- The matched basket minimizes expenditure and the matched prices maximize
the certified lower bound over all admissible price systems. -/
theorem Match.optimal (h : Match A r u c x p q) :
    (∀ y, Adequate A r u y → dotProduct c x ≤ dotProduct c y) ∧
    ∀ p' q', Prices A c p' q' →
      dotProduct r p' - dotProduct u q' ≤ dotProduct r p - dotProduct u q := by
  exact ⟨fun _ hy => h.2.2.le.trans (weak_duality hy h.2.1),
    fun _ _ hp => (weak_duality h.1 hp).trans h.2.2.le⟩

/-- Tighten just one minimum. Its old price times the increase is a lower
bound on added expenditure and its new price gives an upper bound. -/
theorem nutrient_change [DecidableEq N] {p' : N → ℝ} {y q' : F → ℝ}
    (j : N) (δ : ℝ) (h : Match A r u c x p q)
    (h' : Match A (r + Pi.single j δ) u c y p' q') :
    δ * p j ≤ dotProduct c y - dotProduct c x ∧
      dotProduct c y - dotProduct c x ≤ δ * p' j := by
  simpa [dotProduct, Pi.single_apply] using sensitivity h h'

/-- Expand just one food's availability. Its old rent times the expansion
bounds savings from above and its new rent bounds them from below. -/
theorem stock_change [DecidableEq F] {p' : N → ℝ} {y q' : F → ℝ}
    (i : F) (δ : ℝ) (h : Match A r u c x p q)
    (h' : Match A r (u + Pi.single i δ) c y p' q') :
    δ * q' i ≤ dotProduct c x - dotProduct c y ∧
      dotProduct c x - dotProduct c y ≤ δ * q i := by
  have hs := sensitivity h h'
  simp [dotProduct, Pi.single_apply] at hs
  unfold dotProduct
  constructor <;> linarith

namespace Substitutes

/-- Both foods deliver one unit. The cheap food costs two, the other five. -/
def yields : Matrix Unit Bool ℝ := Matrix.of fun _ _ => 1

/-- If cheap stock runs out, the residual need is met by the expensive food.
The nutrient price is five and each extra cheap unit saves three up to the need. -/
theorem scarce (need stock backup : ℝ) (hs : 0 ≤ stock) (hr : stock ≤ need)
    (hb : need - stock ≤ backup) :
    Match yields (fun _ => need) (fun i => if i then stock else backup)
      (fun i => if i then 2 else 5) (fun i => if i then stock else need - stock)
      (fun _ => 5) (fun i => if i then 3 else 0) := by
  norm_num [Match, Adequate, Prices, yields, Matrix.mulVec, dotProduct, Bool.forall_bool]
  repeat' first | constructor | linarith

/-- At the switch, every price between two and five supports the same basket.
A positive supporting rent need not be the saving from further expansion. -/
theorem switch (need backup t : ℝ) (hn : 0 ≤ need) (hb : 0 ≤ backup)
    (hl : 2 ≤ t) (hu : t ≤ 5) :
    Match yields (fun _ => need) (fun i => if i then need else backup)
      (fun i => if i then 2 else 5) (fun i => if i then need else 0)
      (fun _ => t) (fun i => if i then t - 2 else 0) := by
  norm_num [Match, Adequate, Prices, yields, Matrix.mulVec, dotProduct, Bool.forall_bool]
  repeat' first | constructor | linarith

/-- Once cheap stock covers the entire need its rent can be zero. -/
theorem abundant (need stock backup : ℝ) (hn : 0 ≤ need) (hs : need ≤ stock)
    (hb : 0 ≤ backup) :
    Match yields (fun _ => need) (fun i => if i then stock else backup)
      (fun i => if i then 2 else 5) (fun i => if i then need else 0)
      (fun _ => 2) (fun _ => 0) := by
  norm_num [Match, Adequate, Prices, yields, Matrix.mulVec, dotProduct, Bool.forall_bool]
  repeat' first | constructor | linarith

/-- Exact minimum expenditure across both regimes, including the switch. -/
theorem least_bill (need stock backup : ℝ) (hn : 0 ≤ need) (hs : 0 ≤ stock)
    (hb : 0 ≤ backup) (h : need ≤ stock + backup) :
    IsLeast {b : ℝ | ∃ x, Adequate yields (fun _ => need)
        (fun i => if i then stock else backup) x ∧
        b = dotProduct (fun i : Bool => if i then 2 else 5) x}
      (2 * need + 3 * max 0 (need - stock)) := by
  rcases le_total stock need with ht | ht
  · have hm := scarce need stock backup hs ht (by linarith)
    rw [max_eq_right (sub_nonneg.mpr ht)]
    have eq : 2 * need + 3 * (need - stock) =
        dotProduct (fun i : Bool => if i then 2 else 5)
          (fun i => if i then stock else need - stock) := by
      simp [dotProduct]
      ring
    refine ⟨⟨_, hm.1, eq⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact eq.le.trans (hm.optimal.1 y hy)
  · have hm := abundant need stock backup hn ht hb
    have eq : 2 * need + 3 * max 0 (need - stock) =
        dotProduct (fun i : Bool => if i then 2 else 5)
          (fun i => if i then need else 0) := by
      simp [dotProduct, max_eq_left (sub_nonpos.mpr ht)]
    refine ⟨⟨_, hm.1, eq⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact eq.le.trans (hm.optimal.1 y hy)

end Substitutes

end MathEconLib.Examples.DietPrices
