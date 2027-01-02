/-
Copyright (c) 2026 Sven Hardy Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.ForMathlib.LinearAlgebra.Farkas
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Attainment and strong duality for finite linear programs

Maximize `c ⬝ᵥ x` subject to `x ≥ 0`, `Ax ≤ b` and, in the mixed case, `Sx = d`.
A feasible plan and an objective bounded above on the feasible plans suffice for
joint attainment. Homogenization turns every valid upper bound into a price
certificate via Alexis Akira Toda's finite algebraic Farkas lemma. Applying the
same result to the negative transpose recovers an attaining plan.

Reference: Stephen Boyd and Lieven Vandenberghe, *Convex Optimization* (2004),
§5.2.3, [strong duality](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=240).
The downstream client is `ActivityNetwork.exists_supported`, which takes a
feasible plan and an objective upper bound on all feasible plans. No rank,
strict-feasibility or bounded-feasible-set assumption is required.
-/

@[expose] public section

namespace MathEconLib.Optimization.FiniteLP

variable {I R : Type*} [Fintype I] [Fintype R]

/-- Thin notation for the native dot product, retained for examples. -/
noncomputable abbrev total (c x : I → ℝ) : ℝ := dotProduct c x

/-- A nonnegative plan satisfying all capacity rows. -/
def Feasible (A : Matrix R I ℝ) (b : R → ℝ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ r, (A.mulVec x) r ≤ b r

/-- Nonnegative prices covering each activity's unit return. -/
def Covers (A : Matrix R I ℝ) (c : I → ℝ) (p : R → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∀ i, c i ≤ (A.transpose.mulVec p) i

variable {A : Matrix R I ℝ} {b p : R → ℝ} {c x : I → ℝ} {M : ℝ}

/-- Pricing columns and aggregate row use give the same bill, by the
native bilinear accounting identity. -/
theorem accounting (A : Matrix R I ℝ) (p : R → ℝ) (x : I → ℝ) :
    dotProduct (A.transpose.mulVec p) x = dotProduct (A.mulVec x) p := by
  rw [dotProduct_comm (A.transpose.mulVec p) x, dotProduct_comm (A.mulVec x) p]
  exact Matrix.dotProduct_transpose_mulVec A x p

/-- Weak duality for capacity constraints. -/
theorem weak (hx : Feasible A b x) (hp : Covers A c p) :
    dotProduct c x ≤ dotProduct b p := by
  calc
    _ ≤ dotProduct (A.transpose.mulVec p) x :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hp.2 i) (hx.1 i)
    _ = dotProduct (A.mulVec x) p := accounting A p x
    _ ≤ _ := Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hx.2 r) (hp.1 r)

omit [Fintype R] in
private theorem homogeneous (hx : Feasible A b x)
    (h : ∀ y, Feasible A b y → dotProduct c y ≤ M)
    (y : I → ℝ) (t : ℝ) (ht : 0 ≤ t) (hy : ∀ i, 0 ≤ y i)
    (ha : ∀ r, dotProduct (A r) y ≤ b r * t) : dotProduct c y ≤ M * t := by
  rcases ht.eq_or_lt with e | ht
  · subst t
    simp only [mul_zero] at ha ⊢
    by_contra! hp
    let k := (M - dotProduct c x + 1) / dotProduct c y
    have hk : 0 ≤ k := div_nonneg (by linarith [h x hx]) hp.le
    have he (a : I → ℝ) : dotProduct a (fun i ↦ x i + y i * k) =
        dotProduct a x + dotProduct a y * k := by
      simp only [dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    have hf : Feasible A b (fun i ↦ x i + y i * k) := by
      refine ⟨fun i ↦ add_nonneg (hx.1 i) (mul_nonneg (hy i) hk), fun r ↦ ?_⟩
      change dotProduct (A r) (fun i ↦ x i + y i * k) ≤ b r
      rw [he]
      have hrow : dotProduct (A r) x ≤ b r := hx.2 r
      linarith [hrow, mul_nonpos_of_nonpos_of_nonneg (ha r) hk]
    have hb := h _ hf
    rw [he, show dotProduct c y * k = M - dotProduct c x + 1 from mul_div_cancel₀ _ hp.ne'] at hb
    linarith
  · have he (a : I → ℝ) : dotProduct a (fun i ↦ y i / t) = dotProduct a y / t := by
      simp only [dotProduct, Finset.sum_div, mul_div_assoc]
    have hf : Feasible A b (fun i ↦ y i / t) := by
      refine ⟨fun i ↦ div_nonneg (hy i) ht.le, fun r ↦ ?_⟩
      change dotProduct (A r) (fun i ↦ y i / t) ≤ b r
      rw [he]
      exact (div_le_iff₀ ht).mpr (ha r)
    rw [← div_le_iff₀ ht, ← he]
    exact h _ hf

private noncomputable def row (a : I → ℝ) (d : ℝ) : Module.Dual ℝ ((I → ℝ) × ℝ) where
  toFun v := d * v.2 - dotProduct a v.1
  map_add' := by
    intro u v
    simp only [Prod.fst_add, Prod.snd_add, dotProduct, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro s v
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sub, Finset.mul_sum]
    simp only [mul_left_comm s]

/-- Every upper bound on a nonempty primal admits a covering price vector
whose bill is no larger. The zero homogenizing coordinate tests recession rays. -/
theorem prices (hx : Feasible A b x) (h : ∀ y, Feasible A b y → dotProduct c y ≤ M) :
    ∃ p, Covers A c p ∧ dotProduct b p ≤ M := by
  classical
  let coord (i : I) : Module.Dual ℝ ((I → ℝ) × ℝ) :=
    { toFun := fun v ↦ v.1 i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let last : Module.Dual ℝ ((I → ℝ) × ℝ) :=
    { toFun := fun v ↦ v.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let a : R ⊕ I ⊕ Unit → Module.Dual ℝ ((I → ℝ) × ℝ) :=
    Sum.elim (fun r ↦ row (A r) (b r)) (Sum.elim coord fun _ ↦ last)
  obtain ⟨q, hq, eq⟩ := Module.Dual.exists_nonneg_sum_eq_of_forall_nonneg
    Finset.univ a (row c M) fun v hv ↦ by
      apply sub_nonneg.mpr
      exact homogeneous hx h v.1 v.2 (hv (.inr (.inr ())) (Finset.mem_univ _))
        (fun i ↦ hv (.inr (.inl i)) (Finset.mem_univ _))
        (fun r ↦ sub_nonneg.mp (hv (.inl r) (Finset.mem_univ _)))
  have ev (y : I → ℝ) (t : ℝ) :
      M * t - dotProduct c y = (∑ r, q (.inl r) * (b r * t - dotProduct (A r) y)) +
        ((∑ i, q (.inr (.inl i)) * y i) + q (.inr (.inr ())) * t) := by
    have e := congrArg (fun f : Module.Dual ℝ ((I → ℝ) × ℝ) ↦ f (y, t)) eq
    simpa [LinearMap.sum_apply, Fintype.sum_sum_type, a, row, coord, last] using e
  refine ⟨fun r ↦ q (.inl r), ⟨fun r ↦ hq _, fun i ↦ ?_⟩, ?_⟩
  · have e := ev (Pi.single i 1) 0
    change c i ≤ ∑ r, A r i * q (.inl r)
    simp [dotProduct, Pi.single_apply, mul_ite, mul_comm (q (.inl _))] at e
    linarith [hq (.inr (.inl i))]
  · have e := ev 0 1
    simp [dotProduct, mul_comm (q (.inl _))] at e
    unfold dotProduct
    linarith [hq (.inr (.inr ()))]

/-- Feasibility and bounded objective imply simultaneous attainment, even
when the feasible set is unbounded or has no strictly feasible point. -/
theorem strong (hx : Feasible A b x) (h : ∃ M, ∀ y, Feasible A b y → dotProduct c y ≤ M) :
    ∃ y p, Feasible A b y ∧ Covers A c p ∧ dotProduct c y = dotProduct b p := by
  let V := {v | ∃ y, Feasible A b y ∧ v = dotProduct c y}
  have hn : V.Nonempty := ⟨_, x, hx, rfl⟩
  obtain ⟨M, hM⟩ := h
  have hb : BddAbove V := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hM y hy
  obtain ⟨p, hp, hv⟩ := prices (c := c) hx
    (fun y hy ↦ le_csSup hb (show dotProduct c y ∈ V from ⟨y, hy, rfl⟩))
  let D := fun i r ↦ -A r i
  have hd (q : R → ℝ) : Feasible D (-c) q ↔ Covers A c q := by
    simp [Feasible, Covers, D, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Finset.sum_neg_distrib]
  have hu (q : R → ℝ) (hq : Feasible D (-c) q) : dotProduct (-b) q ≤ -sSup V := by
    have he : sSup V ≤ dotProduct b q := by
      apply csSup_le hn
      rintro _ ⟨y, hy, rfl⟩
      exact weak hy ((hd q).mp hq)
    simpa [dotProduct, Finset.sum_neg_distrib] using neg_le_neg he
  obtain ⟨y, hy, hl⟩ := prices ((hd p).mpr hp) hu
  have hf : Feasible A b y := by
    change (∀ i, 0 ≤ y i) ∧ ∀ r, -b r ≤ ∑ i, (-A r i) * y i at hy
    refine ⟨hy.1, fun r ↦ ?_⟩
    change (∑ i, A r i * y i) ≤ b r
    simpa only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using hy.2 r
  have hg : sSup V ≤ dotProduct c y := by
    simpa [dotProduct, Finset.sum_neg_distrib] using hl
  exact ⟨y, p, hf, hp, le_antisymm (weak hf hp) (hv.trans hg)⟩


variable {J : Type*} [Fintype J]

/-- The equality rows specify exact net deliveries. -/
def Balanced (A : Matrix R I ℝ) (b : R → ℝ) (S : Matrix J I ℝ)
    (d : J → ℝ) (x : I → ℝ) : Prop :=
  Feasible A b x ∧ ∀ j, (S.mulVec x) j = d j

/-- Resource prices are nonnegative. Equality prices have no sign restriction. -/
def Supports (A : Matrix R I ℝ) (S : Matrix J I ℝ) (c : I → ℝ)
    (p : R → ℝ) (q : J → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∀ i, c i ≤ (A.transpose.mulVec p) i + (S.transpose.mulVec q) i

variable {S : Matrix J I ℝ} {d q : J → ℝ}

private def expand {X : Type*} [Neg X] (a : R → X) (s : J → X) : R ⊕ J ⊕ J → X :=
  Sum.elim a (Sum.elim s fun j ↦ -s j)

omit [Fintype R] [Fintype J] in
private theorem expand_iff : Feasible (expand A S) (expand b d) x ↔ Balanced A b S d x := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun r ↦ h.2 (.inl r)⟩, fun j ↦ ?_⟩
    have hlo : dotProduct (S j) x ≤ d j := h.2 (.inr (.inl j))
    have hhi : dotProduct (-S j) x ≤ -d j := h.2 (.inr (.inr j))
    have hge : d j ≤ dotProduct (S j) x := by
      simpa [dotProduct, Finset.sum_neg_distrib] using hhi
    exact le_antisymm hlo hge
  · intro h
    refine ⟨h.1.1, fun r ↦ ?_⟩
    rcases r with r | j
    · exact h.1.2 r
    rcases j with j | j
    · exact (h.2 j).le
    · change dotProduct (-S j) x ≤ -d j
      have hh : d j ≤ dotProduct (S j) x := (h.2 j).ge
      simpa [dotProduct, Finset.sum_neg_distrib] using neg_le_neg hh

private theorem expand_total (b : R → ℝ) (d : J → ℝ) (u : R ⊕ J ⊕ J → ℝ) :
    dotProduct (expand b d) u = dotProduct b (fun r ↦ u (.inl r)) +
      dotProduct d (fun j ↦ u (.inr (.inl j)) - u (.inr (.inr j))) := by
  simp [dotProduct, Fintype.sum_sum_type, expand, mul_add, Finset.sum_add_distrib, sub_eq_add_neg]

/-- Mixed weak duality. The same prices can be used across delivery targets. -/
theorem weak_mixed (hx : Balanced A b S d x) (hp : Supports A S c p q) :
    dotProduct c x ≤ dotProduct b p + dotProduct d q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_right (hp.2 i) (hx.1.1 i)
  simp only [add_mul, Finset.sum_add_distrib] at h
  change dotProduct c x ≤ dotProduct (A.transpose.mulVec p) x +
    dotProduct (S.transpose.mulVec q) x at h
  rw [accounting A p x, accounting S q x, show S.mulVec x = d from funext hx.2] at h
  exact h.trans (add_le_add (Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right (hx.1.2 r) (hp.1 r)) le_rfl)

/-- At fixed technology and returns, a price system that covers each activity and
pays exactly for the reference plan bounds the profit gain from any feasible change.
Capacity and delivery targets can change together. Delivery prices may be negative. -/
theorem Supports.gain_le {b' : R → ℝ} {d' : J → ℝ} {y : I → ℝ}
    (hp : Supports A S c p q) (he : dotProduct c x = dotProduct b p + dotProduct d q)
    (hy : Balanced A b' S d' y) :
    dotProduct c y - dotProduct c x ≤ dotProduct (b' - b) p + dotProduct (d' - d) q := by
  rw [he, sub_dotProduct, sub_dotProduct, ← add_sub_add_comm]
  exact sub_le_sub (weak_mixed hy hp) le_rfl

/-- With exact balances the entire duality gap splits into unused resource
value and the excess of imputed activity cost over its return. -/
theorem gap_mixed (hbal : S.mulVec x = d) (c : I → ℝ) (p : R → ℝ) (q : J → ℝ) :
    dotProduct b p + dotProduct d q - dotProduct c x =
      (∑ r, (b r - (A.mulVec x) r) * p r) +
        ∑ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * x i := by
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change dotProduct b p + dotProduct d q - dotProduct c x =
    dotProduct b p - dotProduct (A.mulVec x) p +
      (dotProduct (A.transpose.mulVec p) x + dotProduct (S.transpose.mulVec q) x -
        dotProduct c x)
  rw [accounting A p x, accounting S q x, hbal]
  ring

/-- A matching bill is equivalent to complementary slackness for every
resource and activity, under a feasible plan and covering prices. -/
theorem eq_iff_complementary_slackness_mixed (hx : Balanced A b S d x) (hp : Supports A S c p q) :
    dotProduct c x = dotProduct b p + dotProduct d q ↔
    (∀ r, (b r - (A.mulVec x) r) * p r = 0) ∧
      ∀ i, ((A.transpose.mulVec p) i + (S.transpose.mulVec q) i - c i) * x i = 0 := by
  have hr (r : R) (_ : r ∈ Finset.univ) :=
    mul_nonneg (sub_nonneg.mpr (hx.1.2 r)) (hp.1 r)
  have hi (i : I) (_ : i ∈ Finset.univ) :=
    mul_nonneg (sub_nonneg.mpr (hp.2 i)) (hx.1.1 i)
  rw [eq_comm, ← sub_eq_zero, gap_mixed (funext hx.2), add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg hr) (Finset.sum_nonneg hi),
    Finset.sum_eq_zero_iff_of_nonneg hr, Finset.sum_eq_zero_iff_of_nonneg hi]
  simp only [Finset.mem_univ, forall_const]

/-- A matching bill is equivalent to complementary slackness for every
resource and activity in an inequality-only linear program. -/
theorem eq_iff_complementary_slackness (hx : Feasible A b x) (hp : Covers A c p) :
    dotProduct c x = dotProduct b p ↔
    (∀ r, (b r - (A.mulVec x) r) * p r = 0) ∧
      ∀ i, ((A.transpose.mulVec p) i - c i) * x i = 0 := by
  classical
  let S : Matrix Empty I ℝ := 0
  have hb : Balanced A b S 0 x := ⟨hx, fun j ↦ nomatch j⟩
  have hw : Supports A S c p 0 := by
    simpa [Supports, S, Covers] using hp
  simpa only [Matrix.mulVec_zero, Pi.zero_apply, dotProduct_zero, add_zero] using
    (eq_iff_complementary_slackness_mixed hb hw)

/-- Joint attainment with arbitrary exact balances, including redundant rows.
Splitting a balance creates opposite inequalities, never a strict-feasibility obligation. -/
theorem strong_mixed (hx : Balanced A b S d x)
    (h : ∃ M, ∀ y, Balanced A b S d y → dotProduct c y ≤ M) :
    ∃ y p q, Balanced A b S d y ∧ Supports A S c p q ∧
      dotProduct c y = dotProduct b p + dotProduct d q := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨y, u, hy, hu, he⟩ := strong (c := c) (expand_iff.mpr hx)
    ⟨M, fun y hfy ↦ hM y (expand_iff.mp hfy)⟩
  refine ⟨y, fun r ↦ u (.inl r), fun j ↦ u (.inr (.inl j)) - u (.inr (.inr j)),
    expand_iff.mp hy, ⟨fun r ↦ hu.1 _, fun i ↦ ?_⟩, he.trans (expand_total b d u)⟩
  have hcol := hu.2 i
  change c i ≤ ∑ r, expand A S r i * u r at hcol
  change c i ≤ (∑ r, A r i * u (.inl r)) +
    ∑ j, S j i * (u (.inr (.inl j)) - u (.inr (.inr j)))
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hcol
  change c i ≤ (∑ r, A r i * u (.inl r)) +
    ((∑ j, S j i * u (.inr (.inl j))) + ∑ j, (-S j i) * u (.inr (.inr j))) at hcol
  simp only [neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hcol
  simpa only [mul_sub, Finset.sum_sub_distrib] using hcol

/-- Prices that match one feasible plan also match any optimizer of the same problem. -/
theorem Supports.eq_of_optimal_of_eq {y : I → ℝ} (hp : Supports A S c p q)
    (hx : Balanced A b S d x) (ho : ∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x)
    (hy : Balanced A b S d y) (he : dotProduct c y = dotProduct b p + dotProduct d q) :
    dotProduct c x = dotProduct b p + dotProduct d q :=
  le_antisymm (weak_mixed hx hp) (he.ge.trans (ho y hy))

/-- A given feasible plan is optimal exactly when some supporting prices pay for it.
The plan itself supplies the required bound on the objective. -/
theorem optimal_iff_exists_support (hx : Balanced A b S d x) :
    (∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x) ↔
      ∃ p q, Supports A S c p q ∧ dotProduct c x = dotProduct b p + dotProduct d q := by
  constructor
  · intro ho
    obtain ⟨y, p, q, hy, hp, he⟩ := strong_mixed (c := c) hx ⟨dotProduct c x, ho⟩
    exact ⟨p, q, hp, hp.eq_of_optimal_of_eq hx ho hy he⟩
  · rintro ⟨p, q, hp, he⟩ z hz
    exact (weak_mixed hz hp).trans he.ge

/-- Every minimizing price system certifies every maximizing plan, even with ties. -/
theorem Supports.eq_of_optimal (hp : Supports A S c p q) (hx : Balanced A b S d x)
    (ho : ∀ z, Balanced A b S d z → dotProduct c z ≤ dotProduct c x)
    (hmin : ∀ p' q', Supports A S c p' q' →
      dotProduct b p + dotProduct d q ≤ dotProduct b p' + dotProduct d q') :
    dotProduct c x = dotProduct b p + dotProduct d q := by
  obtain ⟨p', q', hp', he⟩ := (optimal_iff_exists_support (c := c) hx).mp ho
  exact le_antisymm (weak_mixed hx hp) ((hmin p' q' hp').trans he.ge)

end MathEconLib.Optimization.FiniteLP
