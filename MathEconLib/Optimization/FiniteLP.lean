/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.LinearAlgebra.Farkas
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Attainment and strong duality for finite linear programs

Maximize c·x subject to x ≥ 0 and Ax ≤ b. A feasible point and an upper
bound on revenue suffice. Homogenization turns every valid upper bound
into a price certificate via the finite algebraic Farkas lemma. Applying
the same result to the negative transpose recovers an attaining plan.
-/

@[expose] public section

namespace MathEconLib.Optimization.FiniteLP

variable {I R : Type*} [Fintype I] [Fintype R]

/-- Total at the indicated rates. -/
noncomputable def total (c x : I → ℝ) : ℝ := ∑ i, c i * x i

/-- A nonnegative plan satisfying all capacity rows. -/
def Feasible (A : R → I → ℝ) (b : R → ℝ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ r, total (A r) x ≤ b r

/-- Nonnegative prices covering each activity's unit return. -/
def Covers (A : R → I → ℝ) (c : I → ℝ) (p : R → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∀ i, c i ≤ ∑ r, A r i * p r

variable {A : R → I → ℝ} {b p : R → ℝ} {c x : I → ℝ} {M : ℝ}

/-- Pricing columns and pricing aggregate row use give the same bill. -/
theorem accounting (A : R → I → ℝ) (p : R → ℝ) (x : I → ℝ) :
    (∑ i, (∑ r, A r i * p r) * x i) = ∑ r, total (A r) x * p r := by
  simp only [total, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_right_comm ..

/-- Weak duality for capacity constraints. -/
theorem weak (hx : Feasible A b x) (hp : Covers A c p) :
    total c x ≤ total b p := by
  calc
    _ ≤ ∑ i, (∑ r, A r i * p r) * x i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hp.2 i) (hx.1 i)
    _ = ∑ r, total (A r) x * p r := accounting A p x
    _ ≤ _ := Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hx.2 r) (hp.1 r)

omit [Fintype R] in
private theorem homogeneous (hx : Feasible A b x)
    (h : ∀ y, Feasible A b y → total c y ≤ M)
    (y : I → ℝ) (t : ℝ) (ht : 0 ≤ t) (hy : ∀ i, 0 ≤ y i)
    (ha : ∀ r, total (A r) y ≤ b r * t) : total c y ≤ M * t := by
  rcases ht.eq_or_lt with e | ht
  · subst t
    simp only [mul_zero] at ha ⊢
    by_contra! hp
    let k := (M - total c x + 1) / total c y
    have hk : 0 ≤ k := div_nonneg (by linarith [h x hx]) hp.le
    have he (a : I → ℝ) : total a (fun i ↦ x i + y i * k) =
        total a x + total a y * k := by
      simp only [total, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    have hf : Feasible A b (fun i ↦ x i + y i * k) := by
      refine ⟨fun i ↦ add_nonneg (hx.1 i) (mul_nonneg (hy i) hk), fun r ↦ ?_⟩
      rw [he]
      linarith [hx.2 r, mul_nonpos_of_nonpos_of_nonneg (ha r) hk]
    have hb := h _ hf
    rw [he, show total c y * k = M - total c x + 1 from mul_div_cancel₀ _ hp.ne'] at hb
    linarith
  · have he (a : I → ℝ) : total a (fun i ↦ y i / t) = total a y / t := by
      simp only [total, Finset.sum_div, mul_div_assoc]
    have hf : Feasible A b (fun i ↦ y i / t) := by
      refine ⟨fun i ↦ div_nonneg (hy i) ht.le, fun r ↦ ?_⟩
      rw [he]
      exact (div_le_iff₀ ht).mpr (ha r)
    rw [← div_le_iff₀ ht, ← he]
    exact h _ hf

private noncomputable def row (a : I → ℝ) (d : ℝ) : Module.Dual ℝ ((I → ℝ) × ℝ) where
  toFun v := d * v.2 - total a v.1
  map_add' := by
    intro u v
    simp only [Prod.fst_add, Prod.snd_add, total, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro s v
    simp only [Prod.smul_fst, Prod.smul_snd, total, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_sub, Finset.mul_sum]
    simp only [mul_left_comm s]

/-- Every upper bound on a nonempty primal admits a covering price vector
whose bill is no larger. The zero homogenizing coordinate tests recession rays. -/
theorem prices (hx : Feasible A b x) (h : ∀ y, Feasible A b y → total c y ≤ M) :
    ∃ p, Covers A c p ∧ total b p ≤ M := by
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
      M * t - total c y = (∑ r, q (.inl r) * (b r * t - total (A r) y)) +
        ((∑ i, q (.inr (.inl i)) * y i) + q (.inr (.inr ())) * t) := by
    have e := congrArg (fun f : Module.Dual ℝ ((I → ℝ) × ℝ) ↦ f (y, t)) eq
    simpa [LinearMap.sum_apply, Fintype.sum_sum_type, a, row, coord, last] using e
  refine ⟨fun r ↦ q (.inl r), ⟨fun r ↦ hq _, fun i ↦ ?_⟩, ?_⟩
  · have e := ev (Pi.single i 1) 0
    simp [total, Pi.single_apply, mul_ite, mul_comm (q (.inl _))] at e
    linarith [hq (.inr (.inl i))]
  · have e := ev 0 1
    simp [total, mul_comm (q (.inl _))] at e
    unfold total
    linarith [hq (.inr (.inr ()))]

/-- Feasibility and bounded objective imply simultaneous attainment, even
when the feasible set is unbounded or has no strictly feasible point. -/
theorem strong (hx : Feasible A b x) (h : ∃ M, ∀ y, Feasible A b y → total c y ≤ M) :
    ∃ y p, Feasible A b y ∧ Covers A c p ∧ total c y = total b p := by
  let V := {v | ∃ y, Feasible A b y ∧ v = total c y}
  have hn : V.Nonempty := ⟨_, x, hx, rfl⟩
  obtain ⟨M, hM⟩ := h
  have hb : BddAbove V := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hM y hy
  obtain ⟨p, hp, hv⟩ := prices (c := c) hx
    (fun y hy ↦ le_csSup hb (show total c y ∈ V from ⟨y, hy, rfl⟩))
  let D := fun i r ↦ -A r i
  have hd (q : R → ℝ) : Feasible D (-c) q ↔ Covers A c q := by
    simp [Feasible, Covers, D, total, Finset.sum_neg_distrib]
  have hu (q : R → ℝ) (hq : Feasible D (-c) q) : total (-b) q ≤ -sSup V := by
    have he : sSup V ≤ total b q := by
      apply csSup_le hn
      rintro _ ⟨y, hy, rfl⟩
      exact weak hy ((hd q).mp hq)
    simpa [total, Finset.sum_neg_distrib] using neg_le_neg he
  obtain ⟨y, hy, hl⟩ := prices ((hd p).mpr hp) hu
  have hf : Feasible A b y := by
    simpa [Covers, Feasible, D, total, Finset.sum_neg_distrib] using hy
  have hg : sSup V ≤ total c y := by
    simpa [total, Finset.sum_neg_distrib] using hl
  exact ⟨y, p, hf, hp, le_antisymm (weak hf hp) (hv.trans hg)⟩


variable {J : Type*} [Fintype J]

/-- The equality rows specify exact net deliveries. -/
def Balanced (A : R → I → ℝ) (b : R → ℝ) (S : J → I → ℝ) (d : J → ℝ) (x : I → ℝ) : Prop :=
  Feasible A b x ∧ ∀ j, total (S j) x = d j

/-- Resource prices are nonnegative. Equality prices have no sign restriction. -/
def Supports (A : R → I → ℝ) (S : J → I → ℝ) (c : I → ℝ) (p : R → ℝ) (q : J → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∀ i, c i ≤ (∑ r, A r i * p r) + ∑ j, S j i * q j

variable {S : J → I → ℝ} {d q : J → ℝ}

private def expand {X : Type*} [Neg X] (a : R → X) (s : J → X) : R ⊕ J ⊕ J → X :=
  Sum.elim a (Sum.elim s fun j ↦ -s j)

omit [Fintype R] [Fintype J] in
private theorem expand_iff : Feasible (expand A S) (expand b d) x ↔ Balanced A b S d x := by
  simp only [Feasible, Balanced, Sum.forall, expand, Sum.elim_inl, Sum.elim_inr,
    total, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
  constructor
  · rintro ⟨hx, ha, hl, hu⟩
    exact ⟨⟨hx, ha⟩, fun j ↦ le_antisymm (hl j) (hu j)⟩
  · rintro ⟨⟨hx, ha⟩, he⟩
    exact ⟨hx, ha, fun j ↦ (he j).le, fun j ↦ (he j).ge⟩

private theorem expand_total (b : R → ℝ) (d : J → ℝ) (u : R ⊕ J ⊕ J → ℝ) :
    total (expand b d) u = total b (fun r ↦ u (.inl r)) +
      total d (fun j ↦ u (.inr (.inl j)) - u (.inr (.inr j))) := by
  simp [total, Fintype.sum_sum_type, expand, mul_add, Finset.sum_add_distrib, sub_eq_add_neg]

/-- Mixed weak duality. The same prices can be used across delivery targets. -/
theorem weak_mixed (hx : Balanced A b S d x) (hp : Supports A S c p q) :
    total c x ≤ total b p + total d q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_right (hp.2 i) (hx.1.1 i)
  simp only [add_mul, Finset.sum_add_distrib, accounting A p x, accounting S q x, hx.2] at h
  exact h.trans (add_le_add (Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right (hx.1.2 r) (hp.1 r)) le_rfl)

/-- Joint attainment with arbitrary exact balances, including redundant rows.
Splitting a balance creates opposite inequalities, never a strict-feasibility obligation. -/
theorem strong_mixed (hx : Balanced A b S d x)
    (h : ∃ M, ∀ y, Balanced A b S d y → total c y ≤ M) :
    ∃ y p q, Balanced A b S d y ∧ Supports A S c p q ∧
      total c y = total b p + total d q := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨y, u, hy, hu, he⟩ := strong (c := c) (expand_iff.mpr hx)
    ⟨M, fun y hfy ↦ hM y (expand_iff.mp hfy)⟩
  refine ⟨y, fun r ↦ u (.inl r), fun j ↦ u (.inr (.inl j)) - u (.inr (.inr j)),
    expand_iff.mp hy, ⟨fun r ↦ hu.1 _, fun i ↦ ?_⟩, he.trans (expand_total b d u)⟩
  simpa [expand, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, sub_eq_add_neg]
    using hu.2 i

end MathEconLib.Optimization.FiniteLP
