/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.GoldenInterval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Interval compression of a fixed call surface

The gap of a single cell peaks at its weighted mean. Distinct interval cells
cannot both straddle one strike, so combining consecutive blocks takes a maximum.
The table below stores a report and a worst strike along with the value.
-/
@[expose] public section
namespace MathEconLib.Examples.CompressedCall.IntervalDP
open Finset MathEconLib.Probability

variable {S B α : Type*}

/-- A plan with at most k+1 labels, including a candidate worst strike. -/
structure Plan (S α : Type*) (k : ℕ) where
  value : α
  strike : α
  report : S → Fin (k + 1)

section Algorithm
variable [LinearOrder α] (x : S → α) (block : Finset S → α × α)

/-- A table state immediately after a price. The strict cut preserves ties. -/
def after (all : Finset S) (i : S) := all.filter fun j => x i < x j

/-- The first block of the current suffix, including the pivot. -/
def through (s : Finset S) (i : S) := s.filter fun j => x j ≤ x i

/-- The single-cell alternative also handles the empty suffix. -/
def pool (k : ℕ) (s : Finset S) : Plan S α k :=
  let z := block s
  ⟨z.1, z.2, fun _ => 0⟩

/-- Extend a suffix solution and keep the strike of the more expensive part. -/
def prepend {k : ℕ} (s : Finset S) (i : S) (tail : Plan S α k) : Plan S α (k + 1) :=
  let z := block (through x s i)
  ⟨max z.1 tail.value, if tail.value ≤ z.1 then z.2 else tail.strike,
    fun j => if x j ≤ x i then 0 else (tail.report j).succ⟩

/-- Minimize over one row of candidate cuts. Ties keep the incumbent. -/
def best {k : ℕ} (seed : Plan S α k) : List (Plan S α k) → Plan S α k
  | [] => seed
  | a :: l =>
    let b := best seed l
    if a.value < b.value then a else b

/-- The Bellman table. The previous row is evaluated once on every strict
suffix before the next row is queried. Supply the list of all states.
The block oracle returns the one-cell error and a maximizing strike. -/
def table [DecidableEq S] (all : Finset S) (states : List S) : (k : ℕ) → Finset S → Plan S α k
  | 0 => pool block 0
  | k + 1 =>
    let prev := table all states k
    let row := states.map fun i => (i, prev (after x all i))
    fun s => best (pool block (k + 1) s)
      ((row.filter fun z => decide (z.1 ∈ s)).map fun z => prepend x block s z.1 z.2)
end Algorithm

section TableProof
variable [LinearOrder α] (x : S → α) (block : Finset S → α × α)

private theorem best_spec {k : ℕ} (seed : Plan S α k) (l : List (Plan S α k)) :
    (best seed l = seed ∨ best seed l ∈ l) ∧ (best seed l).value ≤ seed.value ∧
    ∀ a ∈ l, (best seed l).value ≤ a.value := by
  induction l with
  | nil => simp [best]
  | cons a l ih =>
    rw [best]
    split
    · rename_i h
      refine ⟨Or.inr (List.mem_cons_self ..), h.le.trans ih.2.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      exact h.le.trans (ih.2.2 b hb)
    rename_i h
    refine ⟨ih.1.imp_right (List.mem_cons_of_mem _), ih.2.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_of_not_gt h
    exact ih.2.2 b hb

/-- An interval partition of prices, with arbitrary names for the cells. -/
def intervals (r : S → B) : Prop :=
  ∀ i j l, x i ≤ x j → x j ≤ x l → r i = r l → r i = r j

/-- A certificate in terms of the individual blocks. -/
def realizes {k : ℕ} (s : Finset S) (a : Plan S α k) : Prop :=
  intervals x a.report ∧
  (∀ b, (block (s.filter fun j => a.report j = b)).1 ≤ a.value) ∧
    ∃ b, block (s.filter fun j => a.report j = b) = (a.value, a.strike)

/-- Pooling realizes its one-block quote, even with unused labels. -/
theorem pooled (h0 : ∀ s, (block ∅).1 ≤ (block s).1) (s : Finset S) (k : ℕ) :
    realizes x block s (pool block k s) := by
  refine ⟨fun _ _ _ _ _ _ => rfl, fun b => ?_, 0, ?_⟩
  · by_cases e : (0 : Fin (k + 1)) = b
    · simp [pool, e]
    simpa [pool, e] using h0 s
  simp [pool]

/-- Prepending a block preserves the value and strike certificate. -/
theorem join {k : ℕ} (all s : Finset S) (i : S)
    (hs : s ⊆ all) (up : ∀ j ∈ all, x i < x j → j ∈ s) (a : Plan S α k)
    (ha : realizes x block (after x all i) a) :
    realizes x block s (prepend x block s i a) := by
  let t := prepend x block s i a
  have first : (s.filter fun j => t.report j = 0) = through x s i := by
    ext j
    simp [t, prepend, through]
  have rest (b : Fin (k + 1)) : (s.filter fun j => t.report j = b.succ) =
      ((after x all i).filter fun j => a.report j = b) := by
    ext j
    simp only [mem_filter, t, prepend, after]
    by_cases h : x j ≤ x i
    · simp [h, h.not_gt, Ne.symm (Fin.succ_ne_zero b)]
    have lt := lt_of_not_ge h
    simp only [ite_eq_right h, Fin.succ_inj]
    exact ⟨fun e => ⟨⟨hs e.1, lt⟩, e.2⟩, fun e => ⟨up _ e.1.1 lt, e.2⟩⟩
  change intervals x t.report ∧ (∀ b, (block (s.filter fun j => t.report j = b)).1 ≤ t.value) ∧
    ∃ b, block (s.filter fun j => t.report j = b) = (t.value, t.strike)
  refine ⟨?_, ?_, ?_⟩
  · intro l j m lj jm e
    have h := ha.1 l j m lj jm
    simp only [t, prepend] at e ⊢
    split_ifs at * <;> simp_all <;> grind
  · intro b
    cases b using Fin.cases with
    | zero => rw [first]; exact le_max_left _ _
    | succ b => rw [rest]; exact (ha.2.1 b).trans (le_max_right _ _)
  by_cases h : a.value ≤ (block (through x s i)).1
  · exact ⟨0, by rw [first]; simp [t, prepend, h]⟩
  obtain ⟨b, hb⟩ := ha.2.2
  exact ⟨b.succ, by rw [rest, hb]; simp [t, prepend, h, max_eq_right (le_of_not_ge h)]⟩

variable [DecidableEq S] (all : Finset S) (states : List S)

/-- A query is a suffix of the full price order. -/
def suffix (s : Finset S) : Prop :=
  s ⊆ all ∧ ∀ i ∈ s, ∀ j ∈ all, x i < x j → j ∈ s

omit [DecidableEq S] in
private theorem next_suffix (i : S) : suffix x all (after x all i) :=
  ⟨filter_subset _ _, fun _ hj _ hl h =>
    mem_filter.mpr ⟨hl, lt_trans (mem_filter.mp hj).2 h⟩⟩

private theorem step (cover : ∀ i ∈ all, i ∈ states) (k : ℕ) (s : Finset S) (hs : s ⊆ all) :
    let ans := table x block all states (k + 1) s
    let optionAt := fun i => prepend x block s i (table x block all states k (after x all i))
    (ans = pool block (k + 1) s ∨ ∃ i ∈ s, ans = optionAt i) ∧
    ans.value ≤ (block s).1 ∧ ∀ i ∈ s, ans.value ≤ (optionAt i).value := by
  let row := states.map fun i => (i, table x block all states k (after x all i))
  let l := (row.filter fun z => decide (z.1 ∈ s)).map fun z => prepend x block s z.1 z.2
  have mem (a : Plan S α (k + 1)) : a ∈ l ↔
      ∃ i ∈ s, a = prepend x block s i (table x block all states k (after x all i)) := by
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      obtain ⟨hz', hi⟩ := List.mem_filter.mp hz
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz'
      exact ⟨i, of_decide_eq_true hi, rfl⟩
    rintro ⟨i, hi, rfl⟩
    exact List.mem_map.mpr ⟨(i, table x block all states k (after x all i)),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨i, cover _ (hs hi), rfl⟩, decide_eq_true hi⟩, rfl⟩
  have h := best_spec (pool block (k + 1) s) l
  exact ⟨h.1.imp_right (mem _).mp, h.2.1, fun i hi => h.2.2 _ ((mem _).mpr ⟨i, hi, rfl⟩)⟩

/-- The chosen value and strike come from the same returned cell. -/
theorem table_realizes (cover : ∀ i ∈ all, i ∈ states)
    (h0 : ∀ s, (block ∅).1 ≤ (block s).1) (k : ℕ) (s : Finset S) (hs : suffix x all s) :
    realizes x block s (table x block all states k s) := by
  induction k generalizing s with
  | zero => exact pooled x block h0 s 0
  | succ k ih =>
    rcases (step x block all states cover k s hs.1).1 with h | ⟨i, hi, h⟩
    · rw [h]
      exact pooled x block h0 s _
    rw [h]
    exact join x block all s i hs.1 (hs.2 i hi) _ (ih _ (next_suffix x all i))

/-- No interval report using at most k+1 distinct labels on this suffix
can uniformly beat the table's maximum block cost. -/
theorem table_min [DecidableEq B] [Nonempty B] (cover : ∀ i ∈ all, i ∈ states)
    (k : ℕ) (s : Finset S) (hs : suffix x all s) (r : S → B) (hr : intervals x r)
    (count : (s.image r).card ≤ k + 1) {E : α} (empty_le : (block ∅).1 ≤ E)
    (bound : ∀ b, (block (s.filter fun j => r j = b)).1 ≤ E) :
    (table x block all states k s).value ≤ E := by
  induction k generalizing s with
  | zero =>
    obtain ⟨b, hb⟩ : ∃ b, ∀ j ∈ s, r j = b := by
      obtain e | ⟨i, hi⟩ := s.eq_empty_or_nonempty
      · exact ⟨Classical.choice (inferInstance : Nonempty B), by simp [e]⟩
      exact ⟨r i, fun j hj => card_le_one.mp count _ (mem_image_of_mem r hj)
        _ (mem_image_of_mem r hi)⟩
    have eq : (s.filter fun j => r j = b) = s := filter_true_of_mem hb
    simpa only [eq, table, pool] using bound b
  | succ k ih =>
    have st := step x block all states cover k s hs.1
    obtain e | ne := s.eq_empty_or_nonempty
    · exact st.2.1.trans (by simpa [e] using empty_le)
    obtain ⟨l, hl, hmin⟩ := s.exists_min_image x ne
    obtain ⟨i, hi, hmax⟩ := (s.filter fun j => r j = r l).exists_max_image x
      ⟨l, mem_filter.mpr ⟨hl, rfl⟩⟩
    obtain ⟨his, hil⟩ := mem_filter.mp hi
    have first : through x s i = (s.filter fun j => r j = r l) := by
      ext j
      simp only [through, mem_filter]
      exact ⟨fun h => ⟨h.1, (hr l j i (hmin _ h.1) h.2 hil.symm).symm⟩,
        fun h => ⟨h.1, hmax _ (mem_filter.mpr h)⟩⟩
    let t := after x all i
    have sub : t ⊆ s := fun j hj => hs.2 i his j (mem_filter.mp hj).1 (mem_filter.mp hj).2
    have miss : r l ∉ t.image r := by
      intro h
      obtain ⟨j, hj, eq⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2.not_ge (hmax _ (mem_filter.mpr ⟨sub hj, eq⟩))
    have lt : (t.image r).card < (s.image r).card :=
      card_lt_card ⟨image_subset_image sub, fun bad => miss (bad (mem_image_of_mem r hl))⟩
    refine (st.2.2 i his).trans (max_le ?_ ?_)
    · rw [first]
      exact bound _
    apply ih t (next_suffix x all i) (by omega)
    intro b
    by_cases e : b = r l
    · have eq : (t.filter fun j => r j = b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact miss (mem_image.mpr ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2.trans e⟩)
      rw [eq]
      -- The dropped cell is empty in the tail.
      exact empty_le
    have eq : (t.filter fun j => r j = b) = (s.filter fun j => r j = b) := by
      ext j
      simp only [mem_filter]
      refine ⟨fun h => ⟨sub h.1, h.2⟩, fun h => ⟨mem_filter.mpr ⟨hs.1 h.1, ?_⟩, h.2⟩⟩
      exact lt_of_not_ge fun hj => e (h.2.symm.trans
        (hr l j i (hmin _ h.1) hj hil.symm).symm)
    rw [eq]
    exact bound _
end TableProof

/-- One-block cost and its maximizing strike. Zero mass uses the totalized
quotient 0/0 and gives zero error. Also usable with rational data. -/
def quote [Field α] [LinearOrder α] (x w : S → α) (s : Finset S) : α × α :=
  let m := (∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i
  (∑ i ∈ s, w i * max 0 (x i - m), m)

noncomputable section
variable [Fintype S] (x : S → ℝ) (p : FinDist S)

/-- The contribution of one report cell to the valuation gap. -/
def gap (s : Finset S) (K : ℝ) :=
  (∑ i ∈ s, p.pmf i * max 0 (x i - K)) - max 0 (∑ i ∈ s, p.pmf i * (x i - K))

theorem gap_nonneg (s : Finset S) (K : ℝ) : 0 ≤ gap x p s K := by
  apply sub_nonneg.mpr
  exact max_le (sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (le_max_left _ _))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (p.nonneg i))

/-- The one-cell worst case is attained at the weighted mean. -/
theorem peak (s : Finset S) :
    gap x p s (quote x p.pmf s).2 = (quote x p.pmf s).1 ∧
    ∀ K, gap x p s K ≤ (quote x p.pmf s).1 := by
  let m := (quote x p.pmf s).2
  have center : (∑ i ∈ s, p.pmf i * (x i - m)) = 0 := by
    simp only [m, quote, mul_sub, sum_sub_distrib, ← sum_mul]
    by_cases h : (∑ i ∈ s, p.pmf i) = 0
    · have hz := (sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => p.nonneg i)).mp h
      have hx : (∑ i ∈ s, p.pmf i * x i) = 0 :=
        sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
      rw [hx, h, zero_mul, sub_zero]
    rw [mul_div_cancel₀ _ h, sub_self]
  constructor
  · unfold gap
    rw [center, max_self, sub_zero]
    rfl
  intro K
  unfold gap
  rcases le_total m K with h | h
  · apply le_trans (sub_le_self _ (le_max_left _ _))
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub_left h _)) (p.nonneg i)
  apply le_trans (sub_le_sub_left (le_max_right _ _) _)
  change _ ≤ ∑ i ∈ s, p.pmf i * max 0 (x i - m)
  rw [← sub_zero (∑ i ∈ s, p.pmf i * max 0 (x i - m)), ← center,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
  simp only [max_def]
  split_ifs <;> linarith

private theorem crosses {s : Finset S} {K : ℝ} (h : gap x p s K ≠ 0) :
    (∃ i ∈ s, x i < K) ∧ ∃ j ∈ s, K < x j := by
  constructor
  · by_contra! bad
    have eq : (∑ i ∈ s, p.pmf i * max 0 (x i - K)) =
        ∑ i ∈ s, p.pmf i * (x i - K) := sum_congr rfl fun i hi => by
      rw [max_eq_right (sub_nonneg.mpr (bad i hi))]
    apply h
    unfold gap
    rw [eq, max_eq_right (sum_nonneg fun i hi =>
      mul_nonneg (p.nonneg i) (sub_nonneg.mpr (bad i hi))), sub_self]
  by_contra! bad
  apply h
  unfold gap
  have eq : (∑ i ∈ s, p.pmf i * max 0 (x i - K)) = 0 := sum_eq_zero fun i hi => by
    rw [max_eq_left (sub_nonpos.mpr (bad i hi)), mul_zero]
  rw [eq, max_eq_left (sum_nonpos fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (p.nonneg i) (sub_nonpos.mpr (bad i hi))), sub_self]

variable [Fintype B] [DecidableEq B] (r : S → B)

private theorem decompose (K : ℝ) :
    call x p K - compressed x r p K =
      ∑ b, gap x p (univ.filter fun i => r i = b) K := by
  unfold gap compressed
  rw [sum_sub_distrib, sum_fiberwise]
  simp [call, FinDist.expect, smul_eq_mul]

/-- Any individual cell gap lower-bounds the total call error. -/
theorem single (b : B) (K : ℝ) :
    gap x p (univ.filter fun i => r i = b) K ≤ call x p K - compressed x r p K := by
  rw [decompose]
  exact single_le_sum (f := fun c => gap x p (univ.filter fun i => r i = c) K)
    (fun _ _ => gap_nonneg x p _ _) (mem_univ b)

/-- For interval reports, controlling the individual peaks is necessary and
sufficient for a uniform error bound. -/
theorem error_iff [Nonempty B] (hr : IntervalReport x r) (E : ℝ) :
    (∀ K, call x p K - compressed x r p K ≤ E) ↔
      ∀ b, (quote x p.pmf (univ.filter fun i => r i = b)).1 ≤ E := by
  constructor
  · intro h b
    rw [← (peak x p _).1]
    exact (single x p r b _).trans (h _)
  intro h K
  rw [decompose]
  let s := fun b => univ.filter fun i => r i = b
  by_cases nz : ∃ b, gap x p (s b) K ≠ 0
  · obtain ⟨b, hb⟩ := nz
    obtain ⟨⟨i, hi, il⟩, j, hj, ju⟩ := crosses x p hb
    have ri := (mem_filter.mp hi).2
    have rj := (mem_filter.mp hj).2
    rw [sum_eq_single_of_mem b (mem_univ b)]
    · exact ((peak x p _).2 K).trans (h b)
    intro c _ ne
    by_contra hc
    obtain ⟨⟨l, hl, ll⟩, m, hm, mu⟩ := crosses x p hc
    have rl := (mem_filter.mp hl).2
    have rm := (mem_filter.mp hm).2
    apply ne
    rcases le_total (x i) (x l) with e | e
    · exact rl.symm.trans ((hr i l j e (ll.trans ju).le (ri.trans rj.symm)).symm.trans ri)
    exact rl.symm.trans ((hr l i m e (il.trans mu).le (rl.trans rm.symm)).trans ri)
  push Not at nz
  rw [sum_eq_zero (fun b _ => nz b)]
  obtain ⟨b⟩ := ‹Nonempty B›
  exact (gap_nonneg x p (s b) K).trans (((peak x p _).2 K).trans (h b))

variable [DecidableEq S] (states : List S)

/-- Solve the finite fixed-law problem with k+1 available labels. -/
def solve (k : ℕ) := table x (quote x p.pmf) univ states k univ

omit [DecidableEq S] in
private theorem full : suffix x univ univ := ⟨Subset.rfl, fun _ _ _ hj _ => hj⟩

omit [DecidableEq S] in
private theorem free (s : Finset S) : (quote x p.pmf ∅).1 ≤ (quote x p.pmf s).1 := by
  have z : (quote x p.pmf ∅).1 = 0 := by simp [quote]
  rw [z, ← (peak x p s).1]
  exact gap_nonneg x p _ _

/-- Both witnesses are returned: a feasible interval encoder and a strike
at which its uniform valuation loss is attained. -/
theorem attained (cover : ∀ i, i ∈ states) (k : ℕ) :
    let a := solve x p states k
    IntervalReport x a.report ∧
      (∀ K, call x p K - compressed x a.report p K ≤ a.value) ∧
      call x p a.strike - compressed x a.report p a.strike = a.value := by
  let a := solve x p states k
  have h : realizes x (quote x p.pmf) univ a :=
    table_realizes x _ univ states (fun i _ => cover i) (free x p) k univ (full x)
  have hr : IntervalReport x a.report := h.1
  have bound := (error_iff x p a.report hr a.value).mpr h.2.1
  refine ⟨hr, bound, (bound a.strike).antisymm ?_⟩
  obtain ⟨b, hb⟩ := h.2.2
  have eq := (peak x p (univ.filter fun i => a.report i = b)).1
  rw [hb] at eq
  exact eq.symm.le.trans (single x p a.report b a.strike)

/-- Exact minimum over interval reports. The competing alphabet can have
any type with at most k+1 elements. -/
theorem optimal (cover : ∀ i, i ∈ states) (k : ℕ) (size : Fintype.card B ≤ k + 1)
    (hr : IntervalReport x r) {E : ℝ} (h : ∀ K, call x p K - compressed x r p K ≤ E) :
    (solve x p states k).value ≤ E := by
  have : Nonempty S := by
    by_contra! he
    have h1 := p.sum_one
    simp at h1
  have hb : Nonempty B := this.map r
  have cells := (error_iff x p r hr E).mp h
  have count : (univ.image r).card ≤ k + 1 := (card_le_univ _).trans size
  let b := Classical.choice hb
  exact table_min x (quote x p.pmf) univ states (fun i _ => cover i) k univ (full x) r hr count
    ((free x p _).trans (cells b)) cells

open scoped goldenRatio

/-- A certified approximation to the unrestricted optimum on distinct
prices. More generally the competitor may have ties if it respects them. -/
theorem approx (cover : ∀ i, i ∈ states) (k : ℕ) (size : Fintype.card B ≤ k + 1)
    (tie : ∀ i j, x i = x j → r i = r j)
    {E : ℝ} (h : ∀ K, call x p K - compressed x r p K ≤ E) :
    (solve x p states k).value ≤ φ * E := by
  obtain ⟨q, hq, he⟩ := Golden.rounding x r p Real.one_lt_goldenRatio Real.goldenRatio_sq tie h
  exact optimal x p q states cover k size hq he

/-- When arbitrary reports can distinguish tied observations, the same
algorithm has the factor-two guarantee. -/
theorem approx_two (cover : ∀ i, i ∈ states) (k : ℕ) (size : Fintype.card B ≤ k + 1)
    {E : ℝ} (h : ∀ K, call x p K - compressed x r p K ≤ E) :
    (solve x p states k).value ≤ 2 * E := by
  obtain ⟨q, hq, he⟩ := interval_two x r p h
  exact optimal x p q states cover k size hq he

/-- The guarantee is sharp for this very algorithm, even on four strictly
ordered prices. Every smaller factor fails against the alternating report. -/
theorem sharp (C : ℝ) (hc : C < φ) :
    ∃ (x : Fin 4 → ℝ) (p : FinDist (Fin 4)) (E : ℝ), StrictMono x ∧ 0 < E ∧
      (∀ K, call x p K - compressed x Golden.alternate p K ≤ E) ∧
      C * E < (solve x p (List.finRange 4) 1).value := by
  obtain ⟨y, q, E, hy, he, bound, bad⟩ := Golden.sharp C hc
  refine ⟨y, q, E, hy, he, bound, ?_⟩
  let a := solve y q (List.finRange 4) 1
  obtain ⟨hi, hu, -⟩ := attained y q (List.finRange 4) (by simp) 1
  let f : Fin 2 → Bool := fun i => decide (i = 1)
  have inj : Function.Injective f := by
    intro i j e
    simp [f] at e
    omega
  let g := fun i => f (a.report i)
  have hg : IntervalReport y g := fun i j l ij jl e => congrArg f (hi i j l ij jl (inj e))
  obtain ⟨K, hk⟩ := bad g hg
  apply hk.trans_le
  have cells := (error_iff y q a.report hi a.value).mp hu
  suffices ∀ b, (quote y q.pmf (univ.filter fun i => g i = b)).1 ≤ a.value from
    (error_iff y q g hg a.value).mpr this K
  intro b
  obtain ⟨j, rfl⟩ : ∃ j, f j = b := by
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  simpa only [g, inj.eq_iff] using cells j
end

section Rational
variable (x w : S → ℚ)

/-- Cast a computed plan without changing its labels. -/
noncomputable def liftPlan {k : ℕ} (a : Plan S ℚ k) : Plan S ℝ k :=
  ⟨a.value, a.strike, a.report⟩

private theorem lift_best {k : ℕ} (seed : Plan S ℚ k) (l : List (Plan S ℚ k)) :
    liftPlan (best seed l) = best (liftPlan seed) (l.map liftPlan) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [best, List.map_cons, best, ← ih]
    by_cases h : a.value < (best seed l).value <;> simp [liftPlan, h]

/-- A rational cell quote casts exactly, including at zero mass. -/
theorem lift_quote (s : Finset S) :
    quote (fun i => (x i : ℝ)) (fun i => (w i : ℝ)) s =
      (((quote x w s).1 : ℝ), ((quote x w s).2 : ℝ)) := by
  simp only [quote]
  push_cast
  rfl

private theorem lift_prepend {k : ℕ} (s : Finset S) (i : S) (a : Plan S ℚ k) :
    liftPlan (prepend x (quote x w) s i a) =
      prepend (fun j => (x j : ℝ)) (quote (fun j => (x j : ℝ)) (fun j => (w j : ℝ)))
        s i (liftPlan a) := by
  have cut : through (fun j => (x j : ℝ)) s i = through x s i := by
    ext j
    simp [through]
  by_cases h : a.value ≤ (quote x w (through x s i)).1 <;>
    simp only [prepend, liftPlan, cut, lift_quote, Rat.cast_le, Rat.cast_max, h,
      ite_true, ite_false]

variable [DecidableEq S]

/-- Exact rational execution agrees with real execution, including the
chosen policy and strike even when several cuts have the same cost. -/
theorem lift_table (all : Finset S) (states : List S) (k : ℕ) (s : Finset S) :
    liftPlan (table x (quote x w) all states k s) =
      table (fun i => (x i : ℝ)) (quote (fun i => (x i : ℝ)) (fun i => (w i : ℝ)))
        all states k s := by
  induction k generalizing s with
  | zero => simp only [table, pool, liftPlan, lift_quote]
  | succ k ih =>
    rw [table, table, lift_best]
    simp only [List.filter_map, List.map_map, Function.comp_def]
    have seed : liftPlan (pool (quote x w) (k + 1) s) =
        pool (quote (fun i => (x i : ℝ)) (fun i => (w i : ℝ))) (k + 1) s := by
      simp only [pool, liftPlan, lift_quote]
    simp only [seed, lift_prepend, ih, after, Rat.cast_lt]

/-- Executable rational optimizer. List every state at least once. -/
def run [Fintype S] (states : List S) (k : ℕ) :=
  table x (quote x w) univ states k univ

/-- The executable calculation, interpreted in the native fixed-law model. -/
theorem run_eq [Fintype S] (p : FinDist S) (hw : ∀ i, (w i : ℝ) = p.pmf i)
    (states : List S) (k : ℕ) :
    liftPlan (run x w states k) = solve (fun i => (x i : ℝ)) p states k := by
  unfold run solve
  rw [lift_table, funext hw]


/-- Use the executable encoder directly against any tie-respecting competitor.
The data need only be supplied as rational prices and point probabilities
of the given MEL law. No strike grid or tolerance is an input. -/
theorem certified [Fintype S] [Fintype B] [DecidableEq B] (p : FinDist S)
    (hw : ∀ i, (w i : ℝ) = p.pmf i) (states : List S) (cover : ∀ i, i ∈ states)
    (k : ℕ) (r : S → B) (size : Fintype.card B ≤ k + 1)
    (tie : ∀ i j, x i = x j → r i = r j) {E : ℝ}
    (h : ∀ K, call (fun i => (x i : ℝ)) p K -
      compressed (fun i => (x i : ℝ)) r p K ≤ E) :
    let a := run x w states k
    let y := fun i => (x i : ℝ)
    IntervalReport y a.report ∧
      (∀ K, call y p K - compressed y a.report p K ≤ a.value) ∧
      call y p a.strike - compressed y a.report p a.strike = a.value ∧
      (a.value : ℝ) ≤ Real.goldenRatio * E := by
  let y := fun i => (x i : ℝ)
  have t := attained y p states cover k
  have b := approx y p r states cover k size
    (fun i j e => tie i j (Rat.cast_inj.mp e)) h
  rw [← run_eq x w p hw states k] at t b
  exact ⟨t.1, t.2.1, t.2.2, b⟩

end Rational

end MathEconLib.Examples.CompressedCall.IntervalDP
