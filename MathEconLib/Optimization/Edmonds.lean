/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Greedy optimization over a submodular base

Edmonds (1970), *Submodular functions, matroids, and certain polyhedra*.
An order is explicit so that callers can supply any resolution of ties. The final
weight multiplies an equality, so even a negative final weight is admissible.
-/

@[expose] public section
namespace MathEconLib.Optimization.Edmonds

open Finset MathEconLib.Preferences
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
  (f : Finset V → ℝ) (e : Fin n ≃ V) (w : V → ℝ)

/-- Coalitional capacity constraints with full allocation. -/
def base : Set (V → ℝ) :=
  {x | (∀ s : Finset V, ∑ i ∈ s, x i ≤ f s) ∧ ∑ i, x i = f univ}

/-- The first k participants, indexed from zero. -/
def initial (k : ℕ) : Finset V := univ.filter fun i => (e.symm i).val < k

omit [DecidableEq V] in
@[simp] theorem prefix_zero : initial e 0 = ∅ := by ext; simp [initial]

omit [DecidableEq V] in
@[simp] theorem prefix_all : initial e n = univ := by
  ext i
  simp [initial]

private theorem step {k : ℕ} (hk : k < n) :
    initial e (k + 1) = insert (e ⟨k, hk⟩) (initial e k) := by
  ext i
  simp only [initial, mem_filter, mem_univ, true_and, mem_insert,
    ← e.symm_apply_eq, Fin.ext_iff]
  omega

omit [DecidableEq V] in
private theorem fresh {k : ℕ} (hk : k < n) : e ⟨k, hk⟩ ∉ initial e k := by
  simp [initial]

/-- Allocate the incremental capacity revealed at entry. -/
noncomputable def greedy (i : V) : ℝ :=
  f (initial e ((e.symm i).val + 1)) - f (initial e (e.symm i).val)

omit [DecidableEq V] in
theorem greedy_prefix (h0 : f ∅ = 0) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ initial e k, greedy f e i = f (initial e k) := by
  classical
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [step e hk, sum_insert (fresh e hk), ih (by omega)]
    simp [greedy, step e hk]

/-- Submodularity compares each increment to its restriction to a coalition. -/
theorem greedy_mem (h0 : f ∅ = 0)
    (hs : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b) : greedy f e ∈ base f := by
  refine ⟨fun s => ?_, by simpa using greedy_prefix f e h0 (le_refl n)⟩
  suffices ∀ k ≤ n, ∑ i ∈ initial e k ∩ s, greedy f e i ≤ f (initial e k ∩ s) by
    simpa using this n le_rfl
  intro k hk
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    specialize ih (by omega)
    let i := e ⟨k, hk⟩
    have hi : i ∉ initial e k := fresh e hk
    rw [step e hk]
    by_cases h : i ∈ s
    · have h₁ : insert i (initial e k) ∩ s = insert i (initial e k ∩ s) := by
        ext j
        by_cases hj : j = i <;> simp [hj, h]
      have hu : initial e k ∪ insert i (initial e k ∩ s) = insert i (initial e k) := by
        ext j
        simp only [mem_insert, mem_union, mem_inter]
        tauto
      have ht : initial e k ∩ insert i (initial e k ∩ s) = initial e k ∩ s := by
        ext j
        by_cases hj : j = i <;> simp [hj, hi]
      have hm := hs (initial e k) (insert i (initial e k ∩ s))
      rw [hu, ht] at hm
      have hg : greedy f e i = f (insert i (initial e k)) - f (initial e k) := by
        simp [i, greedy, step e hk]
      rw [h₁, sum_insert (by simp [hi]), hg]
      linarith
    · have he : insert i (initial e k) ∩ s = initial e k ∩ s := by
        ext j
        by_cases hj : j = i <;> simp [hj, h]
      rwa [he]

/-- Decreasing enumeration, with no tie-breaking assumption in the results below. -/
noncomputable def order : Fin (Fintype.card V) ≃ V :=
  let a := (Fintype.equivFin V).symm
  (Tuple.sortDesc (w ∘ a)).trans a

omit [DecidableEq V] in
theorem sorted : Antitone (w ∘ order w) :=
  Tuple.antitone_sortDesc (w ∘ (Fintype.equivFin V).symm)

/-- Ordered price, extended by zero outside the enumeration. -/
noncomputable def price (k : ℕ) : ℝ := if h : k < n then w (e ⟨k, h⟩) else 0

/-- The gap after the participant at position k. -/
noncomputable def gap (k : ℕ) : ℝ := price e w k - price e w (k + 1)

/-- Prefix expression for the support function, also defined on the empty ground set. -/
noncomputable def support : ℝ :=
  price e w (n - 1) * f univ + ∑ k ∈ range (n - 1), gap e w k * f (initial e (k + 1))

/-- Linear surplus. -/
noncomputable def value (x : V → ℝ) : ℝ := ∑ i, w i * x i

omit [DecidableEq V] in
private theorem telescope (x : V → ℝ) :
    value w x = support (fun s => ∑ i ∈ s, x i) e w := by
  classical
  suffices ∀ m ≤ n, ∑ i ∈ initial e m, w i * x i =
      price e w (m - 1) * ∑ i ∈ initial e m, x i +
      ∑ k ∈ range (m - 1), gap e w k * ∑ i ∈ initial e (k + 1), x i by
    simpa [value, support] using this n le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (by omega)
    rw [step e hm, sum_insert (fresh e hm), sum_insert (fresh e hm), ih]
    have p : price e w m = w (e ⟨m, hm⟩) := dite_eq_left hm
    cases m with
    | zero => simp [p]
    | succ l =>
      simp only [Nat.succ_sub_one, sum_range_succ, gap, p]
      ring

omit [Fintype V] [DecidableEq V] in
private theorem gap_nonneg (hw : Antitone (w ∘ e)) (k : ℕ) (hk : k ∈ range (n - 1)) :
    0 ≤ gap e w k := by
  rw [mem_range] at hk
  unfold gap price
  rw [dite_eq_left (show k < n by omega), dite_eq_left (show k + 1 < n by omega)]
  exact sub_nonneg.mpr (hw (show (⟨k, _⟩ : Fin n) ≤ ⟨k + 1, _⟩ from Nat.le_succ k))

omit [DecidableEq V] in
/-- The exact shortfall is the sum of price gaps times unused prefix capacity. -/
theorem loss (x : V → ℝ) (hx : ∑ i, x i = f univ) :
    support f e w - value w x =
      ∑ k ∈ range (n - 1), gap e w k * (f (initial e (k + 1)) - ∑ i ∈ initial e (k + 1), x i) := by
  rw [telescope e w x]
  simp only [support, hx, mul_sub, sum_sub_distrib]
  ring

/-- Exact support value with an attaining witness. -/
theorem optimal (h0 : f ∅ = 0)
    (hs : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b)
    (hw : Antitone (w ∘ e)) :
    greedy f e ∈ Choice.maximizers (Preference.ofUtility (value w)) (base f) ∧
      value w (greedy f e) = support f e w := by
  have hg := greedy_mem f e h0 hs
  have he : value w (greedy f e) = support f e w := by
    symm
    apply sub_eq_zero.mp
    rw [loss f e w _ hg.2]
    exact sum_eq_zero fun k hk => by
      rw [greedy_prefix f e h0 (show k + 1 ≤ n by have := mem_range.mp hk; omega)]
      simp
  refine ⟨(Choice.mem_maximizers_ofUtility _).mpr ⟨hg, ?_⟩, he⟩
  intro x hx
  rw [he]
  apply sub_nonneg.mp
  rw [loss f e w _ hx.2]
  exact sum_nonneg fun k hk => mul_nonneg (gap_nonneg e w hw k hk) (sub_nonneg.mpr (hx.1 _))

/-- Only strict price drops force tightness. -/
theorem mem_maximizers_iff (h0 : f ∅ = 0)
    (hs : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b)
    (hw : Antitone (w ∘ e)) (x : V → ℝ) :
    x ∈ Choice.maximizers (Preference.ofUtility (value w)) (base f) ↔
      x ∈ base f ∧ ∀ k ∈ range (n - 1), 0 < gap e w k →
        ∑ i ∈ initial e (k + 1), x i = f (initial e (k + 1)) := by
  obtain ⟨hg, he⟩ := optimal f e w h0 hs hw
  rw [Choice.mem_maximizers_ofUtility] at hg ⊢
  refine and_congr_right fun hx => ?_
  have eq : IsMaxOn (value w) (base f) x ↔ support f e w - value w x = 0 := by
    rw [← he, sub_eq_zero]
    exact ⟨fun h => le_antisymm (h hg.1) (hg.2 hx),
      fun h y hy => (hg.2 hy).trans_eq h⟩
  rw [eq, loss f e w _ hx.2, sum_eq_zero_iff_of_nonneg
    (fun k hk => mul_nonneg (gap_nonneg e w hw k hk) (sub_nonneg.mpr (hx.1 _)))]
  constructor
  · intro h k hk hp
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (h k hk)).resolve_left hp.ne')).symm
  · intro h k hk
    rcases (gap_nonneg e w hw k hk).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [h k hk hp, sub_self, mul_zero]

/-- The downward closed polymatroid, where capacity may remain idle. -/
def polymatroid : Set (V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ s : Finset V, ∑ i ∈ s, x i ≤ f s}

omit [DecidableEq V] in
/-- For monotone capacity all greedy increments are nonnegative. -/
theorem greedy_nonneg (hm : Monotone f) (i : V) : 0 ≤ greedy f e i := by
  apply sub_nonneg.mpr
  apply hm
  intro j hj
  simp only [initial, mem_filter] at hj ⊢
  exact ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩

/-- With nonnegative rewards the same greedy base solves the packing problem. -/
theorem polymatroid_optimal (h0 : f ∅ = 0)
    (hs : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b)
    (hm : Monotone f) (hw : Antitone (w ∘ e)) (hp : ∀ i, 0 ≤ w i) :
    greedy f e ∈ Choice.maximizers (Preference.ofUtility (value w)) (polymatroid f) := by
  rw [Choice.mem_maximizers_ofUtility]
  refine ⟨⟨greedy_nonneg f e hm, (greedy_mem f e h0 hs).1⟩, ?_⟩
  intro x hx
  change value w x ≤ value w (greedy f e)
  rw [(optimal f e w h0 hs hw).2, telescope e w x]
  have hn : 0 ≤ price e w (n - 1) := by
    unfold price
    split
    · exact hp _
    · exact le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 _) hn)
    (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hx.2 _) (gap_nonneg e w hw k hk))

end MathEconLib.Optimization.Edmonds
