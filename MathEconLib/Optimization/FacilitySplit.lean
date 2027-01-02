/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.CapacityLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The value of splitting a facility

The unchanged network is a finite set of sites. Replace one site by two of equal
aggregate capacity. A failure consumes one slot per affected site. No probability
distribution is needed. A shared failure that takes out both pieces at once would
require a different model.

The insertion recursion prices the split using only the unchanged network's
guarantees at neighboring failure budgets. Construction is paid once. Operating
costs and the value of demand served recur with a common discounted period weight.

See MathEconLib #1552 and the largest-loss characterization in #1534.
-/

@[expose] public section

namespace MathEconLib.Optimization.FacilitySplit

open CapacityLoss

variable {J R : Type*} [DecidableEq J] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  (w : J → R) (s : Finset J) (k : ℕ)

/-- Output guaranteed against up to `k` site failures for nonnegative capacities. -/
noncomputable def firm : R :=
  ∑ j ∈ s \ (exists_largest w s k).choose, w j

/-- The guarantee is attained by an actual outage. -/
theorem firm_spec (hw : ∀ j, 0 ≤ w j) :
    IsLeast {r | ∃ f : Finset J, f.card ≤ k ∧ (∑ j ∈ s \ f, w j) = r} (firm w s k) :=
  worst_remaining w s k (fun j _ ↦ hw j) (exists_largest w s k).choose_spec

/-- Evaluate a guarantee with any ranking certificate, including ties. -/
theorem firm_eq (hw : ∀ j, 0 ≤ w j) {l : Finset J} (hl : Largest w s k l) :
    firm w s k = ∑ j ∈ s \ l, w j :=
  (firm_spec w s k hw).unique (worst_remaining w s k (fun j _ ↦ hw j) hl)

/-- With no failures the entire output is available. -/
theorem firm_zero (hw : ∀ j, 0 ≤ w j) : firm w s 0 = ∑ j ∈ s, w j := by
  obtain ⟨f, h, he⟩ := (firm_spec w s 0 hw).1
  have hf := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  simpa [hf] using he.symm

/-- An extra possible failure cannot improve the guarantee. -/
theorem firm_succ_le (hw : ∀ j, 0 ≤ w j) : firm w s (k + 1) ≤ firm w s k := by
  obtain ⟨f, hf, he⟩ := (firm_spec w s k hw).1
  exact (firm_spec w s (k + 1) hw).2 ⟨f, Nat.le_succ_of_le hf, he⟩

/-- Either the added site survives or its loss spends one failure slot. -/
theorem firm_insert (hw : ∀ j, 0 ≤ w j) {i : J} (hi : i ∉ s) :
    firm w (insert i s) (k + 1) = min (w i + firm w s (k + 1)) (firm w s k) := by
  have h := firm_spec w (insert i s) (k + 1) hw
  apply le_antisymm
  · apply le_min
    · let l := (exists_largest w s (k + 1)).choose
      have hl : Largest w s (k + 1) l := (exists_largest w s (k + 1)).choose_spec
      refine h.2 ⟨l, hl.2.1.trans_le (min_le_left _ _), ?_⟩
      rw [Finset.insert_sdiff_of_notMem s (show i ∉ l from fun hi' ↦ hi (hl.1 hi')),
        Finset.sum_insert (fun hm ↦ hi (Finset.sdiff_subset hm)), firm_eq w s _ hw hl]
    · obtain ⟨f, hf, he⟩ := (firm_spec w s k hw).1
      refine h.2 ⟨insert i f, (Finset.card_insert_le i f).trans (Nat.succ_le_succ hf), ?_⟩
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi, he]
  · obtain ⟨f, hf, he⟩ := h.1
    rw [← he]
    by_cases hm : i ∈ f
    · rw [Finset.insert_sdiff_of_mem s hm]
      refine (min_le_right _ _).trans ((firm_spec w s k hw).2 ⟨f.erase i, ?_, ?_⟩)
      · rw [Finset.card_erase_of_mem hm]
        omega
      · rw [← Finset.sdiff_insert_of_notMem hi (f.erase i), Finset.insert_erase hm]
    · rw [Finset.insert_sdiff_of_notMem s hm,
        Finset.sum_insert (fun hj ↦ hi (Finset.sdiff_subset hj))]
      exact (min_le_left _ _).trans
        (add_le_add_right ((firm_spec w s (k + 1) hw).2 ⟨f, hf, rfl⟩) _)

/-- Upper limit on the gain from splitting capacity `q` under `k+1` failures.
The first term measures how much is at stake when the original site fails.
The second limits the gain when both new sites can fail. For one failure,
the trivial bound `q` suffices. -/
noncomputable def gainLimit (q : R) : R :=
  min (max 0 (q + firm w s (k + 1) - firm w s k))
    (match k with
    | 0 => q
    | n + 1 => firm w s n - firm w s (n + 1))

/-- The physical gain cannot be negative. -/
theorem gainLimit_nonneg (hw : ∀ j, 0 ≤ w j) {q : R} (hq : 0 ≤ q) :
    0 ≤ gainLimit w s k q := by
  refine le_min (le_max_left _ _) ?_
  cases k with
  | zero => exact hq
  | succ n => exact sub_nonneg.mpr (firm_succ_le w s n hw)

private theorem min_gain (u r z : R) (hz : 0 ≤ z) :
    min u (z + r) - min u r = min z (max 0 (u - r)) := by
  by_cases h : u ≤ r
  · rw [min_eq_left h, min_eq_left (show u ≤ z + r by linarith), sub_self,
      max_eq_left (sub_nonpos.mpr h), min_eq_right hz]
  · have hr := le_of_not_ge h
    rw [min_eq_right hr, max_eq_right (sub_nonneg.mpr hr), ← min_sub_sub_right,
      add_sub_cancel_right, min_comm]

private theorem pair_output (hw : ∀ j, 0 ≤ w j) {x y : J} (hx : x ∉ s) (hy : y ∉ s)
    (hne : x ≠ y) :
    firm w (insert x (insert y s)) (k + 1) =
      min (w x + w y + firm w s (k + 1))
        (min (min (w x) (w y) + firm w s k)
          ((match k with
            | 0 => w x + w y
            | n + 1 => firm w s n - firm w s (n + 1)) + firm w s k)) := by
  rw [firm_insert w _ _ hw (show x ∉ insert y s by simp [hne, hx]),
    firm_insert w s _ hw hy, add_min, ← add_assoc, min_assoc]
  cases k with
  | zero =>
    rw [firm_zero w _ hw, firm_zero w _ hw, Finset.sum_insert hy]
    dsimp only
    rw [min_add_add_right, min_eq_left (show
      min (w x) (w y) + (∑ j ∈ s, w j) ≤ w x + w y + (∑ j ∈ s, w j)
      from add_le_add_left ((min_le_left _ _).trans (le_add_of_nonneg_right (hw y))) _)]
  | succ n =>
    rw [firm_insert w s n hw hy]
    dsimp only
    rw [sub_add_cancel, ← min_assoc (w x + _), min_add_add_right]

/-- Exact change at fixed installed capacity. The smaller piece controls the gain
until it reaches the network limit. The two new sites have distinct failure slots. -/
theorem split_gain (hw : ∀ j, 0 ≤ w j) {i x y : J} (hi : i ∉ s)
    (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y) (he : w i = w x + w y) :
    firm w (insert x (insert y s)) (k + 1) - firm w (insert i s) (k + 1) =
      min (min (w x) (w y)) (gainLimit w s k (w i)) := by
  rw [pair_output w s k hw hx hy hne, firm_insert w s k hw hi, he]
  simp only [min_add_add_right]
  rw [min_gain, min_assoc]
  · unfold gainLimit
    rw [min_comm (max _ _)]
  · refine le_min (le_min (hw x) (hw y)) ?_
    cases k with
    | zero => exact add_nonneg (hw x) (hw y)
    | succ n => exact sub_nonneg.mpr (firm_succ_le w s n hw)

/-- A capacity-preserving split cannot reduce the guarantee at any failure budget.
At zero failures the two plans supply exactly the same output. -/
theorem firm_le_split (hw : ∀ j, 0 ≤ w j) {i x y : J} (hi : i ∉ s)
    (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y) (he : w i = w x + w y) :
    firm w (insert i s) k ≤ firm w (insert x (insert y s)) k := by
  cases k with
  | zero =>
    rw [firm_zero _ _ hw, firm_zero _ _ hw, Finset.sum_insert hi,
      Finset.sum_insert (show x ∉ insert y s by simp [hne, hx]), Finset.sum_insert hy,
      he, add_assoc]
  | succ n =>
    rw [← sub_nonneg, split_gain w s n hw hi hx hy hne he]
    exact le_min (le_min (hw x) (hw y)) (gainLimit_nonneg w s n hw (hw i))

/-- Both pieces must contribute and the rest of the network must allow a gain. -/
theorem split_strict_iff (hw : ∀ j, 0 ≤ w j) {i x y : J} (hi : i ∉ s)
    (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y) (he : w i = w x + w y) :
    firm w (insert i s) (k + 1) < firm w (insert x (insert y s)) (k + 1) ↔
      (0 < w x ∧ 0 < w y) ∧ 0 < gainLimit w s k (w i) := by
  rw [← sub_pos, split_gain w s k hw hi hx hy hne he, lt_min_iff, lt_min_iff]

/-- With a fixed total, increasing the smaller piece weakly improves the guarantee.
This includes an equal split whenever available. -/
theorem more_balanced (hw : ∀ j, 0 ≤ w j) {i x y u v : J} (hi : i ∉ s)
    (hx : x ∉ s) (hy : y ∉ s) (hxy : x ≠ y) (he : w i = w x + w y)
    (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v) (he' : w i = w u + w v)
    (hm : min (w x) (w y) ≤ min (w u) (w v)) :
    firm w (insert x (insert y s)) (k + 1) ≤ firm w (insert u (insert v s)) (k + 1) := by
  rw [← sub_le_sub_iff_right (firm w (insert i s) (k + 1)),
    split_gain w s k hw hi hx hy hxy he, split_gain w s k hw hi hu hv huv he']
  exact min_le_min_right _ hm

/-- Present value of guaranteed service up to demand, net of operating costs
per period and the initial construction cost. -/
def net (demand price periods output operating construction : R) : R :=
  periods * (price * min demand output - operating) - construction

/-- Largest additional construction cost consistent with weak preference for
the change. A negative premium means a capital saving is needed. -/
def premium (demand price periods old gain extraOperating : R) : R :=
  periods * (price * min gain (max 0 (demand - old)) - extraOperating)

/-- For any nonnegative gain, the premium less actual incremental construction
cost gives the exact change in present value. -/
theorem net_change (demand price periods old new op₀ op₁ build₀ build₁ : R)
    (h : old ≤ new) :
    net demand price periods new op₁ build₁ - net demand price periods old op₀ build₀ =
      premium demand price periods old (new - old) (op₁ - op₀) - (build₁ - build₀) := by
  have hm := min_gain demand old (new - old) (sub_nonneg.mpr h)
  rw [sub_add_cancel] at hm
  unfold net premium
  rw [← hm]
  ring

/-- The split pays exactly when the construction premium fits the discounted
value of extra usable service net of additional operating costs. Costs can
be signed and equality is indifference. -/
theorem split_pays_iff (hw : ∀ j, 0 ≤ w j) {i x y : J} (hi : i ∉ s)
    (hx : x ∉ s) (hy : y ∉ s) (hne : x ≠ y) (he : w i = w x + w y)
    (demand price periods op₀ op₁ build₀ build₁ : R) :
    net demand price periods (firm w (insert i s) (k + 1)) op₀ build₀ ≤
      net demand price periods (firm w (insert x (insert y s)) (k + 1)) op₁ build₁ ↔
    build₁ - build₀ ≤ premium demand price periods (firm w (insert i s) (k + 1))
      (min (min (w x) (w y)) (gainLimit w s k (w i))) (op₁ - op₀) := by
  rw [← sub_nonneg, net_change _ _ _ _ _ _ _ _ _ (firm_le_split w s (k + 1) hw hi hx hy hne he),
    split_gain w s k hw hi hx hy hne he, sub_nonneg]

end MathEconLib.Optimization.FacilitySplit
