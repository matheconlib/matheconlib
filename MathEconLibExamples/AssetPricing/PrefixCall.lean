/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.GreedyCall
import Mathlib.Tactic.Linarith

/-!
# Indexed interval compression

Prices are supplied in nondecreasing order on Fin n. Build cumulative mass
and first moment once. All block endpoints are half-open indices. Binary
search finds both the last passing pivot and the first price strictly above
a strike. No sublist or filtered finite set is constructed by the solver.
-/
@[expose] public section
namespace MathEconLib.Examples.CompressedCall.IntervalDP.Indexed
open Finset MathEconLib.Probability
variable {n : ℕ}

/-- A binary search on the implicit index range. The final two arguments
are the starting index and number of remaining candidates. -/
def probe (ok : Fin n → Bool) : ℕ → ℕ → ℕ → Option (Fin n)
  | 0, _, _ => none
  | d + 1, a, len =>
    let m := len / 2
    if len = 0 then none
    else if h : a + m < n then
      let i : Fin n := ⟨a + m, h⟩
      if ok i then some ((probe ok d (a + (m + 1)) (len - (m + 1))).getD i)
      else probe ok d a m
    else none

private theorem probe_list (ok : Fin n → Bool) (d a : ℕ) (l : List (Fin n))
    (idx : ∀ j (h : j < l.length), (l[j]).val = a + j) :
    probe ok d a l.length = seek ok d l := by
  induction d generalizing a l with
  | zero => rfl
  | succ d ih =>
    by_cases z : l.length = 0
    · rw [List.length_eq_zero_iff.mp z]
      simp [probe, seek]
    let m := l.length / 2
    have hm : m < l.length := by unfold m; omega
    have hn : a + m < n := (idx m hm) ▸ l[m].isLt
    have mid : (⟨a + m, hn⟩ : Fin n) = l[m] := Fin.ext (idx m hm).symm
    have left := ih a (l.take m) (by
      intro j hj
      rw [List.getElem_take]
      exact idx _ _)
    have right := ih (a + (m + 1)) (l.drop (m + 1)) (by
      intro j hj
      rw [List.getElem_drop, idx]
      omega)
    rw [List.length_take, min_eq_left hm.le] at left
    rw [List.length_drop] at right
    unfold m at hn mid hm left right
    simp only [probe, seek, ite_eq_right z, dite_eq_left hn, mid,
      List.drop_eq_getElem_cons hm, left, right]

/-- Same branch and tie choices as binary search on the full ordered list. -/
theorem probe_eq (ok : Fin n → Bool) :
    probe ok (n.log2 + 1) 0 n = seek ok (n.log2 + 1) (List.finRange n) := by
  have h := probe_list ok (n.log2 + 1) 0 (List.finRange n) (by simp)
  simpa only [List.length_finRange] using h

variable (x w : Fin n → ℚ)

/-- Half-open endpoint after all occurrences of a price. -/
def upper (t : ℚ) : ℕ :=
  match probe (fun i => decide (x i ≤ t)) (n.log2 + 1) 0 n with
  | none => 0
  | some i => i.val + 1

theorem upper_le (t : ℚ) : upper x t ≤ n := by
  unfold upper
  split
  · exact Nat.zero_le _
  · exact Fin.isLt _

private theorem ordered : (List.finRange n).Pairwise fun i j => i ≤ j := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [List.getElem_finRange, Fin.le_def, Fin.val_cast]
  exact hij.le

/-- The lookup includes every tie and excludes every strictly higher price. -/
theorem upper_spec (hx : Monotone x) (t : ℚ) (i : Fin n) : i.val < upper x t ↔ x i ≤ t := by
  let ok := fun j => decide (x j ≤ t)
  have down (a b : Fin n) (h : a ≤ b) (hb : ok b) : ok a :=
    decide_eq_true ((hx h).trans (of_decide_eq_true hb))
  have hs := seek_spec id ok down (n.log2 + 1) (List.finRange n) ordered
    (by rw [List.length_finRange]; exact Nat.lt_log2_self)
  unfold upper
  rw [probe_eq]
  cases e : seek ok (n.log2 + 1) (List.finRange n) <;> rw [e] at hs
  · exact ⟨fun h => (Nat.not_lt_zero _ h).elim,
      fun h => (hs i (by simp) (decide_eq_true h)).elim⟩
  · rename_i j
    exact ⟨fun h => (hx (show i ≤ j from Nat.le_of_lt_succ h)).trans (of_decide_eq_true hs.2.1),
      fun h => Nat.lt_succ_of_le (hs.2.2 i (by simp) (decide_eq_true h))⟩

/-- Append one running total. -/
def extend (f : Fin n → ℚ) (z : Array ℚ) (i : ℕ) : Array ℚ :=
  z.push (z[i]?.getD 0 + if h : i < n then f ⟨i, h⟩ else 0)

/-- Linear accumulation, including the zero at index zero. -/
def sums (f : Fin n → ℚ) : Array ℚ := (List.range n).foldl (extend f) #[0]

private theorem invariant (f : Fin n → ℚ) (m : ℕ) (hm : m ≤ n) :
    let z := (List.range m).foldl (extend f) #[0]
    z.size = m + 1 ∧ ∀ j ≤ m, z[j]? = some (∑ i : Fin n with i.val < j, f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨sz, entries⟩ := ih (by omega)
    have hi : m < n := hm
    let a : Fin n := ⟨m, hi⟩
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, extend, Array.size_push, sz,
      Array.getElem?_push, entries m le_rfl, Option.getD, dite_eq_left hi]
    refine ⟨trivial, fun j hj => ?_⟩
    by_cases e : j = m + 1
    · subst j
      have eq : (univ.filter fun i : Fin n => i.val < m + 1) =
          insert a (univ.filter fun i => i.val < m) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, a]
        omega
      rw [ite_eq_left rfl, eq, sum_insert (by simp [a]), add_comm]
    rw [ite_eq_right e]
    exact entries j (by omega)

theorem sums_eq (f : Fin n → ℚ) {j : ℕ} (hj : j ≤ n) :
    (sums f)[j]?.getD 0 = ∑ i : Fin n with i.val < j, f i := by
  unfold sums
  rw [(invariant f n le_rfl).2 j hj]
  rfl

/-- Cumulative probability and price-weighted probability. -/
structure Cache where
  mass : Array ℚ
  moment : Array ℚ

/-- Build once for all strikes and label budgets. -/
def prepare : Cache := ⟨sums w, sums fun i => w i * x i⟩

/-- A half-open range sum using two array reads. -/
def diff (z : Array ℚ) (a b : ℕ) : ℚ := z[b]?.getD 0 - z[a]?.getD 0

/-- The reference cell in the finite-state model. -/
def cell (n a b : ℕ) := univ.filter fun i : Fin n => a ≤ i.val ∧ i.val < b

theorem diff_eq (f : Fin n → ℚ) {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n) :
    diff (sums f) a b = ∑ i ∈ cell n a b, f i := by
  rw [diff, sums_eq _ bn, sums_eq _ (ab.trans bn), cell, sum_filter, sum_filter,
    sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> first | omega | simp_all

/-- The full-cell mean and the upper-tail first moment give the exact
worst strike and loss. Clamp the global price cutoff to the cell. -/
def lookup (c : Cache) (a b : ℕ) : ℚ × ℚ :=
  let m := diff c.moment a b / diff c.mass a b
  let u := max a (min b (upper x m))
  (diff c.moment u b - diff c.mass u b * m, m)

private theorem tail_sum (hx : Monotone x) (a b : ℕ) (m : ℚ) :
    (∑ i ∈ cell n (max a (min b (upper x m))) b, w i * (x i - m)) =
      ∑ i ∈ cell n a b, w i * max 0 (x i - m) := by
  simp only [cell, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x i ≤ m
  · have lo := (upper_spec x hx m i).mpr h
    rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
    split_ifs <;> first | rfl | omega
  have hi := mt (upper_spec x hx m i).mp h
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  split_ifs <;> first | rfl | omega

/-- Two prefix tables and one logarithmic search suffice for the joint
quote, including empty cells and cells of probability zero. -/
theorem lookup_eq (hx : Monotone x) {a b : ℕ} (ab : a ≤ b) (bn : b ≤ n) :
    lookup x (prepare x w) a b = quote x w (cell n a b) := by
  simp only [lookup, prepare, diff_eq _ ab bn]
  let m := (quote x w (cell n a b)).2
  let u := max a (min b (upper x m))
  have ub : u ≤ b := max_le ab (min_le_left _ _)
  change (diff (sums fun i => w i * x i) u b - diff (sums w) u b * m, m) =
    (∑ i ∈ cell n a b, w i * max 0 (x i - m), m)
  rw [diff_eq _ ub bn, diff_eq _ ub bn, sum_mul, ← sum_sub_distrib, ← tail_sum x w hx]
  exact congrArg (fun z => (z, m)) (sum_congr rfl fun i _ => (mul_sub _ _ _).symm)

/-- A trial block ending at a price always takes all its ties. -/
def stop (a : ℕ) (i : Fin n) := max a (upper x (x i))

private theorem stop_le {a : ℕ} (ha : a ≤ n) (i : Fin n) : stop x a i ≤ n :=
  max_le ha (upper_le x _)

private theorem first_eq (hx : Monotone x) (a : ℕ) (j : Fin n) :
    through x (cell n a n) j = cell n a (stop x a j) := by
  ext i
  simp only [through, cell, mem_filter, mem_univ, true_and, stop, lt_max_iff, ← upper_spec x hx]
  omega

private theorem rest_eq (hx : Monotone x) (a : ℕ) (j : Fin n) :
    after x (cell n a n) j = cell n (stop x a j) n := by
  ext i
  simp only [after, cell, mem_filter, mem_univ, true_and, stop, max_le_iff]
  have h := upper_spec x hx (x j) i
  rw [← not_le (a := x i) (b := x j), ← h]
  omega

/-- Indexed greedy reconstruction. The suffix is stored as its lower
endpoint and a report is returned as a function, not a label array. -/
def pass (c : Cache) (ok : ℚ → Bool) : (k : ℕ) → ℕ → Plan (Fin n) ℚ k
  | 0, a =>
    let z := lookup x c a n
    ⟨z.1, z.2, fun _ => 0⟩
  | k + 1, a =>
    match probe (fun i => ok (lookup x c a (stop x a i)).1) (n.log2 + 1) 0 n with
    | none =>
      let z := lookup x c a n
      ⟨z.1, z.2, fun _ => 0⟩
    | some i =>
      let b := stop x a i
      let z := lookup x c a b
      let tail := pass c ok k b
      ⟨max z.1 tail.value, if tail.value ≤ z.1 then z.2 else tail.strike,
        fun j => if x j ≤ x i then 0 else (tail.report j).succ⟩

/-- Equality of plans, including both witnesses, for any decision predicate. -/
theorem pass_eq (hx : Monotone x) (ok : ℚ → Bool) (k a : ℕ) (ha : a ≤ n) :
    pass x (prepare x w) ok k a =
      greedy x (quote x w) (List.finRange n) ok k (cell n a n) := by
  induction k generalizing a with
  | zero => simp only [pass, greedy, pool, lookup_eq x w hx ha le_rfl]
  | succ k ih =>
    have con (i : Fin n) : a ≤ stop x a i := le_max_left _ _
    have test : (fun i => ok (lookup x (prepare x w) a (stop x a i)).1) =
        (fun i => ok (quote x w (through x (cell n a n) i)).1) := by
      funext i
      rw [first_eq x hx, lookup_eq x w hx (con i) (stop_le x ha i)]
    rw [pass, greedy, test, probe_eq, List.length_finRange]
    cases seek (fun i => ok (quote x w (through x (cell n a n) i)).1) (n.log2 + 1) (List.finRange n)
    · simp only [pool, lookup_eq x w hx ha le_rfl]
    · rename_i i
      simp only [prepend, first_eq x hx, rest_eq x hx, ih _ (stop_le x ha i),
        lookup_eq x w hx (con i) (stop_le x ha i)]

/-- Query the prepared index at a weak error threshold. -/
def fitsBudget (c : Cache) (k : ℕ) (E : ℚ) :=
  decide ((pass x c (fun v => decide (v ≤ E)) k 0).value ≤ E)

/-- Exact optimization with k+1 available labels. -/
def optimize (c : Cache) (k : ℕ) :=
  pass x c (fun v => decide (v ≤ (pass x c (fun u => decide (u < v)) k 0).value)) k 0

private theorem sorted (hx : Monotone x) : prices x (List.finRange n) = List.finRange n := by
  apply List.mergeSort_of_pairwise
  apply (ordered (n := n)).imp
  exact fun {_ _} h => decide_eq_true (hx h)

private theorem whole : cell n 0 n = univ := by
  ext i
  simp [cell]

theorem fitsBudget_eq (hx : Monotone x) (k : ℕ) (E : ℚ) :
    fitsBudget x (prepare x w) k E = fits x w (List.finRange n) k E := by
  simp only [fitsBudget, fits, feasible, sorted x hx, pass_eq x w hx _ k 0 (Nat.zero_le _), whole]

/-- The indexed and scan-based algorithms return identical plans. -/
theorem optimize_eq (hx : Monotone x) (k : ℕ) :
    optimize x (prepare x w) k = fast x w (List.finRange n) k := by
  simp only [optimize, fast, accelerate, sorted x hx, pass_eq x w hx _ k 0 (Nat.zero_le _), whole]

/-- Native MEL guarantee. The result is Bellman optimal and the returned
strike realizes the uniform bound on all real strikes. -/
theorem exact_plan (hx : Monotone x) (p : FinDist (Fin n)) (hw : ∀ i, (w i : ℝ) = p.pmf i)
    (k : ℕ) :
    let y := fun i => (x i : ℝ)
    let a := optimize x (prepare x w) k
    (a.value : ℝ) = (solve y p (List.finRange n) k).value ∧
      IntervalReport y a.report ∧
      (∀ K, call y p K - compressed y a.report p K ≤ a.value) ∧
      call y p a.strike - compressed y a.report p a.strike = a.value := by
  rw [optimize_eq x w hx]
  simpa only [sorted x hx] using fast_exact x w p hw (List.finRange n) (by simp) k

end MathEconLib.Examples.CompressedCall.IntervalDP.Indexed
