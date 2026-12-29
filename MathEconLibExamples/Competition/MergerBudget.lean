/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.MergerInspection
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A shared merger appropriation

An inspection fee is paid for sure. For each deal, a reserve must cover the
largest public draw across its mutually exclusive signals. Separate deals
can all close, so their reserves add. Future tax receipts cannot be pledged.
Transfers cancel in welfare, leaving the fiscal distortion of SecondBestMerger
and the direct resource cost of inspection.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest.Shared

open Inspection

variable {Ω : Type} [Fintype Ω] (C : Cell Ω) (F : Finance)

/-- Pay workers from nonnegative private surplus first. -/
def workers (c : ℝ) := max 0 (protection C c - max 0 c)

/-- A negative private cutoff also requires a payment to the firms. -/
def firms (c : ℝ) := max 0 (-c)

def draw (c : ℝ) := workers C c + firms c

theorem draw_nonneg (c : ℝ) : 0 ≤ draw C c :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem draw_eq (c : ℝ) : draw C c = max 0 (protection C c - c) := by
  have hp := ((protection_iff C c _).mp le_rfl).1
  unfold draw workers firms
  rcases le_total 0 c with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero]
  · rw [max_eq_left h, sub_zero, max_eq_right hp, max_eq_right (neg_nonneg.mpr h),
      max_eq_right (sub_nonneg.mpr (h.trans hp)), sub_eq_add_neg]

/-- No double counting. The two payments exhaust the negative part of
the optimal signed levy, even when the fiscal peak is strictly positive. -/
theorem levy_draw (c : ℝ) : max 0 (-levy C F c) = draw C c := by
  rw [draw_eq, levy, ceiling]
  rcases le_total F.peak (c - protection C c) with h | h
  · rw [min_eq_left h, max_eq_left (neg_nonpos.mpr F.peak_nonneg),
      max_eq_left (by linarith [F.peak_nonneg] : protection C c - c ≤ 0)]
  · rw [min_eq_right h, neg_sub]

theorem funding_iff (c : ℝ) :
    (∃ t, Allowed C F (c - t) t) ↔ workers C c + firms c ≤ F.budget := by
  rw [budget_iff, ← draw_eq]
  rfl

theorem viable_iff (c : ℝ) : viable C F c ↔ draw C c ≤ F.budget := by
  rw [draw_eq, max_le_iff, and_iff_right F.budget_nonneg, viable, ceiling]
  constructor <;> intro h <;> linarith

/-- Replace the old per-deal cap by a reserve assigned from the common pot. -/
def fund (b : ℝ) : Finance := { F with budget := max 0 b, budget_nonneg := le_max_left _ _ }

theorem value_le {a b : ℝ} (h : ∀ i, draw C (C.joint i) ≤ max 0 a →
    draw C (C.joint i) ≤ max 0 b) :
    Inspection.value C (fund F a) ≤ Inspection.value C (fund F b) := by
  apply (upper_iff C (fund F a) _).mpr _ _ (attained C _).1
  refine ⟨value_nonneg _ _, fun i hi ↦ ?_⟩
  have hv := (viable_iff C (fund F b) _).mpr (h i ((viable_iff C _ _).mp hi))
  exact (attained C (fund F b)).2 (attainable C _ hv)

variable {I : Type} {S : I → Type} [Fintype I] [∀ i, Fintype (S i)]
  (D : ∀ i, Cell (S i))

/-- Zero, every pooled cutoff cost, and every signal-specific cutoff cost. -/
def levels : Finset ℝ :=
  insert 0 ((Finset.univ.image fun x ↦ draw (pool D) ((pool D).joint x)) ∪
    (Finset.univ.image fun x : Σ i, S i ↦ draw (D x.1) ((D x.1).joint x.2)))

/-- Round a real reserve down to a breakpoint without losing either option.
For a signal family it suffices to cover the largest required draw. -/
theorem round_down (b : ℝ) (hb : 0 ≤ b) :
    ∃ a ∈ levels D, 0 ≤ a ∧ a ≤ b ∧
      Inspection.value (pool D) (fund F b) ≤ Inspection.value (pool D) (fund F a) ∧
      informed (fund F b) D ≤ informed (fund F a) D := by
  let A := (levels D).filter fun x ↦ x ≤ b
  have hz : (0 : ℝ) ∈ A := Finset.mem_filter.mpr ⟨by simp [levels], hb⟩
  have hn : A.Nonempty := ⟨0, hz⟩
  let a := A.max' hn
  have ha : 0 ≤ a := Finset.le_max' A 0 hz
  obtain ⟨hm, hl⟩ := Finset.mem_filter.mp (A.max'_mem hn)
  have step (x : ℝ) (hx : x ∈ levels D) (h : x ≤ max 0 b) : x ≤ max 0 a := by
    rw [max_eq_right hb] at h
    rw [max_eq_right ha]
    exact Finset.le_max' A x (Finset.mem_filter.mpr ⟨hx, h⟩)
  refine ⟨a, hm, ha, hl, value_le (pool D) F (fun i ↦ step _ ?_), ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · refine Finset.sum_le_sum fun i _ ↦ value_le (D i) F fun j ↦ step _ ?_
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩))

/-- At an assigned total allowance b, the invoice displaces intervention
capacity. This is the exact extra term relative to the separate-budget test. -/
theorem inspect_iff (b p : ℝ) (hp : 0 ≤ p) :
    (p ≤ b ∧ Inspection.value (pool D) (fund F b) ≤ informed (fund F (b - p)) D - p) ↔
    p ≤ b ∧ p + (informed (fund F b) D - informed (fund F (b - p)) D) ≤
      feeLimit (fund F b) D ∧ 0 ≤ informed (fund F b) D - informed (fund F (b - p)) D := by
  have hm : informed (fund F (b - p)) D ≤ informed (fund F b) D := by
    refine Finset.sum_le_sum fun i _ ↦ value_le (D i) F fun _ h ↦ ?_
    exact h.trans (max_le_max le_rfl (sub_le_self b hp))
  unfold feeLimit
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h, by linarith, sub_nonneg.mpr hm⟩
  · rintro ⟨h, he, _⟩
    exact ⟨h, by linarith⟩

/-- A choice consists of an investigation flag and a real intervention reserve. -/
def outlay (p : ℝ) (q : Bool × ℝ) := (if q.1 then p else 0) + q.2

def payoff (p : ℝ) (q : Bool × ℝ) :=
  if q.1 then informed (fund F q.2) D - p else Inspection.value (pool D) (fund F q.2)

/-- All attainable payoffs, including policies that do not spend the reserve. -/
def policies (p : ℝ) (q : Bool × ℝ) : Set ℝ :=
  if q.1 then
    {w | ∃ y : I → ℝ, (∀ i, y i ∈ outcomes (D i) (fund F q.2)) ∧ w = (∑ i, y i) - p}
  else outcomes (pool D) (fund F q.2)

theorem payoff_spec (p : ℝ) (q : Bool × ℝ) :
    IsGreatest (policies F D p q) (payoff F D p q) := by
  unfold policies payoff
  split
  · refine ⟨⟨fun i ↦ Inspection.value (D i) (fund F q.2), fun i ↦ (attained _ _).1, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact sub_le_sub (show (∑ i, y i) ≤ informed (fund F q.2) D from
      (contingent _ _).2 ⟨y, hy, rfl⟩) le_rfl
  · exact attained _ _

variable {J : Type} [Fintype J] (E : J → ∀ i, Cell (S i)) (p : J → ℝ) (B : ℝ)

def feasible (q : J → Bool × ℝ) : Prop :=
  (∀ j, 0 ≤ (q j).2) ∧ (∑ j, outlay (p j) (q j)) ≤ B

def total (q : J → Bool × ℝ) := ∑ j, payoff F (E j) (p j) (q j)

/-- Welfare possibilities under a single ex ante appropriation. -/
def frontier : Set ℝ :=
  {w | ∃ q, feasible p B q ∧ ∃ y : J → ℝ,
    (∀ j, y j ∈ policies F (E j) (p j) (q j)) ∧ w = ∑ j, y j}

theorem total_mem {q : J → Bool × ℝ} (hq : feasible p B q) :
    total F E p q ∈ frontier F E p B :=
  ⟨q, hq, fun j ↦ payoff F (E j) (p j) (q j), fun _ ↦ (payoff_spec _ _ _ _).1, rfl⟩

/-- Every feasible allocation is dominated by one from a finite menu,
without changing which deals are inspected. -/
theorem compress {q : J → Bool × ℝ} (hq : feasible p B q) :
    ∃ r, feasible p B r ∧ (∀ j, (r j).1 = (q j).1 ∧ (r j).2 ∈ levels (E j)) ∧
      total F E p q ≤ total F E p r := by
  choose a ha hn hl hu hi using fun j ↦ round_down F (E j) (q j).2 (hq.1 j)
  refine ⟨fun j ↦ ((q j).1, a j), ⟨hn, le_trans (Finset.sum_le_sum ?_) hq.2⟩,
    fun j ↦ ⟨rfl, ha j⟩, Finset.sum_le_sum ?_⟩
  · intro j _
    exact add_le_add le_rfl (hl j)
  · intro j _
    simp only [payoff]
    split
    · exact sub_le_sub (hi j) le_rfl
    · exact hu j

/-- A finite search solves the original continuous portfolio problem.
The witness includes the inspection and reserve for every transaction. -/
theorem optimize (hB : 0 ≤ B) :
    ∃ q, feasible p B q ∧ (∀ j, (q j).2 ∈ levels (E j)) ∧
      IsGreatest (frontier F E p B) (total F E p q) := by
  classical
  let X := ∀ j, Bool × ↥(levels (E j))
  let decode (x : X) (j : J) : Bool × ℝ := ((x j).1, (x j).2.val)
  let A := Finset.univ.filter fun x : X ↦ feasible p B (decode x)
  let z : X := fun _ ↦ (false, ⟨0, by simp [levels]⟩)
  have hn : A.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp [feasible, decode, z, outlay, hB]⟩⟩
  obtain ⟨x, hx, hm⟩ := A.exists_max_image (fun u ↦ total F E p (decode u)) hn
  have hf := (Finset.mem_filter.mp hx).2
  refine ⟨decode x, hf, fun j ↦ (x j).2.property, total_mem F E p B hf, ?_⟩
  rintro _ ⟨q, hq, y, hy, rfl⟩
  obtain ⟨r, hr, ha, hl⟩ := compress F E p B hq
  let u : X := fun j ↦ ((r j).1, ⟨(r j).2, (ha j).2⟩)
  have hu : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  have he : (∑ j, y j) ≤ total F E p q :=
    Finset.sum_le_sum fun j _ ↦ (payoff_spec _ _ _ _).2 (hy j)
  exact he.trans (hl.trans (hm u hu))

/-- At each possible reserve a, the fee must fit both the remaining cash
and the welfare improvement against the fully funded pooled policy. -/
def feeAt (b a : ℝ) :=
  min (b - a) (informed (fund F a) D - Inspection.value (pool D) (fund F b))

theorem affordable_fee_iff (b p : ℝ) :
    (p ≤ b ∧ Inspection.value (pool D) (fund F b) ≤ informed (fund F (b - p)) D - p) ↔
      ∃ a ∈ levels D, 0 ≤ a ∧ p ≤ feeAt F D b a := by
  constructor
  · rintro ⟨hp, h⟩
    obtain ⟨a, ha, hn, hl, _, hi⟩ := round_down F D (b - p) (sub_nonneg.mpr hp)
    exact ⟨a, ha, hn, le_min (by linarith) (by linarith)⟩
  · rintro ⟨a, _, hn, h⟩
    obtain ⟨hl, hu⟩ := le_min_iff.mp h
    have hm : informed (fund F a) D ≤ informed (fund F (b - p)) D := by
      refine Finset.sum_le_sum fun i _ ↦ value_le (D i) F fun _ ht ↦ ?_
      exact ht.trans (max_le_max le_rfl (by linarith))
    exact ⟨by linarith, by linarith⟩

/-- The largest justified invoice is attained, including at zero budget. -/
theorem maximum_fee (b : ℝ) (hb : 0 ≤ b) :
    ∃ a ∈ levels D, 0 ≤ a ∧ IsGreatest
      {p | p ≤ b ∧ Inspection.value (pool D) (fund F b) ≤ informed (fund F (b - p)) D - p}
      (feeAt F D b a) ∧ 0 ≤ feeAt F D b a := by
  let A := (levels D).filter fun x ↦ 0 ≤ x
  have hn : A.Nonempty := ⟨0, by simp [A, levels]⟩
  obtain ⟨a, ha, hm⟩ := A.exists_max_image (feeAt F D b) hn
  obtain ⟨hl, hu⟩ := Finset.mem_filter.mp ha
  have upper (p : ℝ) (h : p ≤ b ∧
      Inspection.value (pool D) (fund F b) ≤ informed (fund F (b - p)) D - p) :
      p ≤ feeAt F D b a := by
    obtain ⟨x, hx, hx', he⟩ := (affordable_fee_iff F D b p).mp h
    exact he.trans (hm x (Finset.mem_filter.mpr ⟨hx, hx'⟩))
  refine ⟨a, hl, hu, ⟨(affordable_fee_iff F D b _).mpr ⟨a, hl, hu, le_rfl⟩,
    fun {p} h ↦ upper p h⟩, upper 0 ⟨hb, ?_⟩⟩
  rw [sub_zero, sub_zero]
  exact sub_nonneg.mp (fee_nonneg _ _)

section Example

/-- Each deal loses one privately. Only the first signal brings worker gains. -/
def rescue (i : Bool) : Cell Unit where
  joint _ := -1
  damage _ := if i then 0 else -5
  mass _ := 1/2
  nonneg _ := by norm_num

def unitFund : Finance := ⟨1, 0, 1, zero_le_one, le_rfl, zero_lt_one⟩

private theorem rescue_value [Nonempty Ω] (hj : ∀ i, C.joint i = -1)
    (hd : ∀ i, C.damage i ≤ 0) (b : ℝ) :
    Inspection.value C (fund unitFund b) =
      if 1 ≤ b then max 0 (score C unitFund (-1) (-1)) else 0 := by
  let G := fund unitFund b
  have hp : protection C (-1) = 0 :=
    le_antisymm ((protection_iff _ _ _).mpr ⟨le_rfl, fun i _ ↦ hd i⟩)
      (((protection_iff C (-1) _).mp le_rfl).1)
  have hv : viable C G (-1) ↔ 1 ≤ b := by
    rw [viable_iff, draw_eq, hp]
    change max 0 ((0 : ℝ) - -1) ≤ max 0 b ↔ _
    norm_num [le_max_iff]
  have he : candidate C G (-1) = score C unitFund (-1) (-1) := by
    have ht : levy C G (-1) = -1 := by
      rw [levy, ceiling, hp]
      norm_num [G, fund, unitFund, min_def]
    rw [candidate, ht]
    rfl
  split
  next hb =>
    refine le_antisymm ((upper_iff C G _).mpr ⟨le_max_left _ _, ?_⟩ _
      (attained C G).1) (max_le (value_nonneg C G) ?_)
    · intro i _
      rw [hj, he]
      exact le_max_right _ _
    · rw [← he]
      exact (attained C G).2 (attainable C G (hv.mpr hb))
  next hb =>
    apply (attained C G).unique
    apply (prohibition_iff C G).mpr
    intro i hi
    rw [hj, hv] at hi
    exact (hb hi).elim

/-- A separately funded investigation is worth one. Under one shared unit
every strictly positive invoice blocks the necessary subsidy. -/
theorem liquidity_reversal :
    feeLimit (fund unitFund 1) rescue = 1 ∧
      IsGreatest {p : ℝ | p ≤ 1 ∧ Inspection.value (pool rescue) (fund unitFund 1) ≤
        informed (fund unitFund (1 - p)) rescue - p} 0 := by
  have hd (i : Bool) (s : Unit) : (rescue i).damage s ≤ 0 := by
    cases i <;> norm_num [rescue]
  have hu : Inspection.value (pool rescue) (fund unitFund 1) = 1/2 := by
    rw [rescue_value _ (fun _ ↦ rfl) (fun x ↦ hd x.1 x.2)]
    norm_num [score, Fintype.sum_sigma, pool, rescue, unitFund, fiscal, max_def]
  have hi (b : ℝ) : informed (fund unitFund b) rescue = if 1 ≤ b then 3/2 else 0 := by
    unfold informed
    simp only [fun i ↦ rescue_value (rescue i) (fun _ ↦ rfl) (hd i) b]
    by_cases h : 1 ≤ b <;> norm_num [h, score, rescue, unitFund, fiscal, max_def]
  rw [feeLimit, hu, hi]
  refine ⟨by norm_num, ⟨?_, ?_⟩⟩
  · exact ⟨zero_le_one, by rw [hi]; norm_num⟩
  · rintro p ⟨_, h⟩
    rw [hi] at h
    split at h <;> linarith

end Example

end MathEconLibExamples.SupplierOwnership.SecondBest.Shared
