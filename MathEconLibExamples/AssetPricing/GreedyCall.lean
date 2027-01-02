/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.IntervalDP
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Exact interval compression by greedy decision and parametric search

A block can be extended as long as its peak is acceptable. Every shorter
first block leaves a harder suffix. To test whether a candidate cost c is
at most the unknown optimum, ask whether a complete report can have loss
strictly below c, then negate the answer. This needs neither a mesh of
strikes nor a list of all block costs.

For n entries and k+1 labels let d = floor(log₂ n)+1. A greedy call makes
at most k*d predicate tests and k+1 further block quotes to assemble its
plan. Each outer test in accelerate makes one quote and one inner greedy
call. Thus the number of quotes is bounded by k*d*(k*d+k+2)+k+1. These are
oracle counts, not running times: quotes still scan blocks, list splitting
takes linear time, and rational arithmetic has variable cost.
-/
@[expose] public section
namespace MathEconLib.Examples.CompressedCall.IntervalDP
open Finset MathEconLib.Probability
variable {S B α : Type*}

/-- The block cost is monotone under arbitrary inclusion, even though the
strike at which it is attained changes. -/
theorem quote_mono [Fintype S] (x : S → ℝ) (p : FinDist S)
    {s t : Finset S} (h : s ⊆ t) : (quote x p.pmf s).1 ≤ (quote x p.pmf t).1 := by
  rw [← (peak x p s).1]
  refine le_trans ?_ ((peak x p t).2 (quote x p.pmf s).2)
  generalize (quote x p.pmf s).2 = K
  have up := sum_le_sum_of_subset_of_nonneg h (f := fun i => p.pmf i * max 0 (x i - K))
    (fun i _ _ => mul_nonneg (p.nonneg i) (le_max_left _ _))
  have down := sum_le_sum_of_subset_of_nonneg h
    (f := fun i => p.pmf i * max 0 (x i - K) - p.pmf i * (x i - K))
    (fun i _ _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (p.nonneg i)))
  rw [sum_sub_distrib, sum_sub_distrib] at down
  unfold gap
  rw [max_def 0 (∑ i ∈ s, p.pmf i * (x i - K)), max_def 0 (∑ i ∈ t, p.pmf i * (x i - K))]
  split_ifs <;> linarith

/-- Search a sorted list for the final passing pivot. Each recursive
step evaluates the predicate once and discards at least half the list. -/
def seek (ok : S → Bool) : ℕ → List S → Option S
  | 0, _ => none
  | d + 1, l =>
    let mid := l.length / 2
    match l.drop mid with
    | [] => none
    | i :: r =>
      if ok i then some ((seek ok d r).getD i) else seek ok d (l.take mid)

section Order
variable [LinearOrder α] (x : S → α)

/-- Binary search returns the last admissible price, or certifies that none pass. -/
theorem seek_spec (ok : S → Bool) (down : ∀ i j, x i ≤ x j → ok j → ok i)
    (d : ℕ) (l : List S) (ord : l.Pairwise fun i j => x i ≤ x j)
    (len : l.length < 2 ^ d) :
    match seek ok d l with
    | none => ∀ i ∈ l, ¬ ok i
    | some j => j ∈ l ∧ ok j ∧ ∀ i ∈ l, ok i → x i ≤ x j := by
  induction d generalizing l with
  | zero =>
    have e : l = [] := by simpa using len
    simp [e, seek]
  | succ d ih =>
    rw [pow_succ] at len
    let m := l.length / 2
    have cut := List.take_append_drop m l
    simp only [seek]
    cases e : l.drop m with
    | nil =>
      have h := congrArg List.length e
      simp only [List.length_drop, List.length_nil, m] at h
      have z : l = [] := List.length_eq_zero_iff.mp (by omega)
      simp [z]
    | cons j r =>
      rw [e] at cut
      have hr := congrArg List.length e
      simp only [List.length_drop, List.length_cons, m] at hr
      have pa : (l.take m ++ j :: r).Pairwise fun a b => x a ≤ x b := by
        rw [cut]
        exact ord
      have pair := List.pairwise_append.mp pa
      have right := List.pairwise_cons.mp pair.2.1
      have left (i : S) (hi : i ∈ l.take m) : x i ≤ x j :=
        pair.2.2 i hi j (List.mem_cons_self ..)
      have mem (i : S) (hi : i ∈ l) : i ∈ l.take m ∨ i = j ∨ i ∈ r := by
        have h : i ∈ l.take m ++ j :: r := by rw [cut]; exact hi
        simpa only [List.mem_append, List.mem_cons] using h
      have back (i : S) (h : i ∈ l.take m ∨ i = j ∨ i ∈ r) : i ∈ l := by
        have a : i ∈ l.take m ++ j :: r := by
          simpa only [List.mem_append, List.mem_cons] using h
        rw [cut] at a
        exact a
      by_cases pass : ok j
      · have h := ih r right.2 (by omega)
        cases f : seek ok d r with
        | none =>
          rw [f] at h
          simp only [pass, ite_true, f, Option.getD]
          refine ⟨back j (Or.inr (Or.inl rfl)), trivial, fun i hi hp => ?_⟩
          rcases mem i hi with a | rfl | a
          · exact left i a
          · exact le_rfl
          exact (h i a hp).elim
        | some b =>
          rw [f] at h
          have jb : x j ≤ x b := right.1 b h.1
          simp only [pass, ite_true, f, Option.getD]
          refine ⟨back b (Or.inr (Or.inr h.1)), h.2.1, fun i hi hp => ?_⟩
          rcases mem i hi with a | rfl | a
          · exact (left _ a).trans jb
          · exact jb
          exact h.2.2 i a hp
      have h := ih (l.take m) pair.1 (by rw [List.length_take]; unfold m; omega)
      have early (i : S) (hi : i ∈ l) (hp : ok i) : i ∈ l.take m := by
        rcases mem i hi with a | rfl | a
        · exact a
        · contradiction
        exact (pass (down j i (right.1 i a) hp)).elim
      simp only [ite_eq_right pass]
      cases f : seek ok d (l.take m) <;> rw [f] at h
      · exact fun i hi hp => h i (early i hi hp) hp
      exact ⟨back _ (Or.inl h.1), h.2.1, fun i hi hp => h.2.2 i (early i hi hp) hp⟩

variable (block : Finset S → α × α) (l : List S)

/-- Take the longest passing initial block, then recurse on the strict
suffix. With one label left, pool and expose the actual cost. -/
def greedy (ok : α → Bool) : (k : ℕ) → Finset S → Plan S α k
  | 0, s => pool block 0 s
  | k + 1, s =>
    match seek (fun i => ok (block (through x s i)).1) (l.length.log2 + 1) l with
    | none => pool block (k + 1) s
    | some i => prepend x block s i (greedy ok k (after x s i))

/-- Every run is a valid interval plan with a witnessing cell, even if
the requested error tolerance is infeasible. -/
theorem greedy_realizes (mono : Monotone fun s => (block s).1)
    (ok : α → Bool) (k : ℕ) (s : Finset S) :
    realizes x block s (greedy x block l ok k s) := by
  have h0 (t : Finset S) := mono (empty_subset t)
  induction k generalizing s with
  | zero => exact pooled x block h0 s _
  | succ k ih =>
    rw [greedy]
    split
    · exact pooled x block h0 s _
    exact join x block s s _ Subset.rfl (fun _ hj _ => hj) _ (ih _)

variable [DecidableEq B] [Nonempty B]

/-- Completeness for any downward-closed cost test. The first greedy block
swallows the competitor's entire lowest cell. All remaining cells shrink. -/
theorem greedy_complete (mono : Monotone fun s => (block s).1)
    (ord : l.Pairwise fun i j => x i ≤ x j)
    (ok : α → Bool) (down : ∀ a b, a ≤ b → ok b → ok a)
    (k : ℕ) (s : Finset S) (cover : ∀ i ∈ s, i ∈ l)
    (r : S → B) (hr : intervals x r) (count : (s.image r).card ≤ k + 1)
    (bound : ∀ b, ok (block (s.filter fun j => r j = b)).1) :
    ok (greedy x block l ok k s).value := by
  induction k generalizing s with
  | zero =>
    obtain ⟨b, hb⟩ : ∃ b, ∀ j ∈ s, r j = b := by
      obtain e | ⟨i, hi⟩ := s.eq_empty_or_nonempty
      · exact ⟨Classical.choice (inferInstance : Nonempty B), by simp [e]⟩
      exact ⟨r i, fun j hj => card_le_one.mp count _ (mem_image_of_mem r hj)
        _ (mem_image_of_mem r hi)⟩
    have eq : (s.filter fun j => r j = b) = s := filter_true_of_mem hb
    simpa only [eq, greedy, pool] using bound b
  | succ k ih =>
    obtain e | ne := s.eq_empty_or_nonempty
    · have z := bound (Classical.choice (inferInstance : Nonempty B))
      rw [e] at z ⊢
      simp only [filter_empty] at z
      obtain ⟨b, hb⟩ := (greedy_realizes x block l mono ok (k + 1) ∅).2.2
      rw [filter_empty] at hb
      simpa only [hb] using z
    obtain ⟨a, ha, low⟩ := s.exists_min_image x ne
    obtain ⟨i, hi, last⟩ := (s.filter fun j => r j = r a).exists_max_image x
      ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
    obtain ⟨his, hia⟩ := mem_filter.mp hi
    let test := fun u => ok (block (through x s u)).1
    have anti (u v : S) (h : x u ≤ x v) : test v → test u := by
      apply down
      apply mono
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.trans h⟩
    have pass : test i := by
      apply down _ _ _ (bound (r a))
      apply mono
      intro j hj
      obtain ⟨hs, he⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hs, (hr a j i (low _ hs) he hia.symm).symm⟩
    have spec := seek_spec x test anti _ l ord Nat.lt_log2_self
    rw [greedy]
    cases e : seek test (l.length.log2 + 1) l with
    | none =>
      rw [e] at spec
      exact (spec i (cover i his) pass).elim
    | some j =>
      rw [e] at spec
      have le := spec.2.2 i (cover i his) pass
      let t := after x s j
      have sub : t ⊆ s := filter_subset _ _
      have miss : r a ∉ t.image r := by
        intro h
        obtain ⟨u, hu, eq⟩ := mem_image.mp h
        exact (mem_filter.mp hu).2.not_ge ((last u (mem_filter.mpr ⟨sub hu, eq⟩)).trans le)
      have lt : (t.image r).card < (s.image r).card :=
        card_lt_card ⟨image_subset_image sub, fun bad => miss (bad (mem_image_of_mem r ha))⟩
      have tail := ih t (fun u hu => cover u (sub hu)) (by omega) (fun b =>
        down _ _ (mono (filter_subset_filter _ sub)) (bound b))
      change ok (max (block (through x s j)).1 (greedy x block l ok k t).value)
      rw [max_def]
      split
      · exact tail
      exact spec.2.1

variable [DecidableEq S]

/-- The greedy decision agrees with the optimal Bellman value for both
strict and weak thresholds, including the equality case. -/
theorem decision (mono : Monotone fun s => (block s).1)
    (ord : l.Pairwise fun i j => x i ≤ x j)
    (ok : α → Bool) (down : ∀ a b, a ≤ b → ok b → ok a)
    (k : ℕ) (s : Finset S) (cover : ∀ i ∈ s, i ∈ l) :
    ok (greedy x block l ok k s).value ↔ ok (table x block s l k s).value := by
  let a := greedy x block l ok k s
  let b := table x block s l k s
  have hs : suffix x s s := ⟨Subset.rfl, fun _ _ _ hj _ => hj⟩
  have labels (r : S → Fin (k + 1)) : (s.image r).card ≤ k + 1 := by
    simpa using card_le_univ (s.image r)
  constructor
  · intro h
    have ha := greedy_realizes x block l mono ok k s
    exact down _ _ (table_min x block s l cover k s hs a.report ha.1 (labels a.report)
      ((mono (empty_subset _)).trans (ha.2.1 0)) ha.2.1) h
  intro h
  have hb := table_realizes x block s l cover (fun _ => mono (empty_subset _)) k s hs
  exact greedy_complete x block l mono ord ok down k s cover b.report hb.1 (labels b.report)
    (fun j => down _ _ (hb.2.1 j) h)

/-- Weak feasibility test with a returned plan available via greedy. -/
def feasible (k : ℕ) (s : Finset S) (E : α) : Bool :=
  decide ((greedy x block l (fun c => decide (c ≤ E)) k s).value ≤ E)

/-- Strict feasibility decides whether a trial block is too expensive.
The outer search only uses this comparison, never the unknown optimum. -/
def accelerate (k : ℕ) (s : Finset S) : Plan S α k :=
  greedy x block l (fun c =>
    decide (c ≤ (greedy x block l (fun u => decide (u < c)) k s).value)) k s

/-- One greedy pass at tolerance E is necessary and sufficient. -/
theorem feasible_iff (mono : Monotone fun s => (block s).1)
    (ord : l.Pairwise fun i j => x i ≤ x j)
    (k : ℕ) (s : Finset S) (cover : ∀ i ∈ s, i ∈ l) (E : α) :
    feasible x block l k s E ↔ (table x block s l k s).value ≤ E := by
  have h := decision x block l mono ord (fun c => decide (c ≤ E))
    (by simp only [decide_eq_true_eq]; exact fun _ _ => le_trans) k s cover
  simpa only [feasible, decide_eq_true_eq] using h

/-- Exact optimization via nested greedy decisions. The returned report
need not coincide with the Bellman tie break. The optimum always does. -/
theorem accelerated (mono : Monotone fun s => (block s).1)
    (ord : l.Pairwise fun i j => x i ≤ x j)
    (k : ℕ) (s : Finset S) (cover : ∀ i ∈ s, i ∈ l) :
    realizes x block s (accelerate x block l k s) ∧
      (accelerate x block l k s).value = (table x block s l k s).value := by
  let D := (table x block s l k s).value
  let ok := fun c => decide (c ≤ (greedy x block l (fun u => decide (u < c)) k s).value)
  have test (c : α) : ok c ↔ c ≤ D := by
    have h := decision x block l mono ord (fun u => decide (u < c))
      (by simp only [decide_eq_true_eq]; exact fun _ _ => lt_of_le_of_lt) k s cover
    simp only [decide_eq_true_eq] at h
    simp only [ok, decide_eq_true_eq, D, ← not_lt, h]
  have down (a b : α) (ab : a ≤ b) (hb : ok b) : ok a :=
    (test a).mpr (ab.trans ((test b).mp hb))
  have ha := greedy_realizes x block l mono ok k s
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · exact (test _).mp ((decision x block l mono ord ok down k s cover).mpr
      ((test D).mpr le_rfl))
  let a := accelerate x block l k s
  have count : (s.image a.report).card ≤ k + 1 := by simpa using card_le_univ (s.image a.report)
  exact table_min x block s l cover k s ⟨Subset.rfl, fun _ _ _ hj _ => hj⟩ a.report ha.1 count
    ((mono (empty_subset _)).trans (ha.2.1 0)) ha.2.1
end Order

section Rational
variable (x w : S → ℚ)

/-- Sort once, preserving all states. No distinctness assumption is needed. -/
def prices (states : List S) := states.mergeSort fun i j => decide (x i ≤ x j)

private theorem ordered (states : List S) : (prices x states).Pairwise fun i j => x i ≤ x j := by
  have h := List.pairwise_mergeSort (le := fun i j => decide (x i ≤ x j))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) states
  simpa only [prices, decide_eq_true_eq] using h

variable [Fintype S]

/-- Executable exact optimizer with a budget of k+1 labels. -/
def fast (states : List S) (k : ℕ) :=
  accelerate x (quote x w) (prices x states) k univ

/-- Executable one-pass decision at a prescribed tolerance. -/
def fits (states : List S) (k : ℕ) (E : ℚ) :=
  feasible x (quote x w) (prices x states) k univ E

private theorem rational_mono (p : FinDist S) (hw : ∀ i, (w i : ℝ) = p.pmf i) :
    Monotone fun s => (quote x w s).1 := by
  intro s t h
  have a := quote_mono (fun i => (x i : ℝ)) p h
  rw [← funext hw, lift_quote, lift_quote] at a
  exact Rat.cast_le.mp a

variable [DecidableEq S]

/-- A single greedy pass decides the real Bellman budget exactly. -/
theorem fits_iff (p : FinDist S) (hw : ∀ i, (w i : ℝ) = p.pmf i)
    (states : List S) (cover : ∀ i, i ∈ states) (k : ℕ) (E : ℚ) :
    fits x w states k E ↔
      (solve (fun i => (x i : ℝ)) p (prices x states) k).value ≤ E := by
  rw [← run_eq x w p hw]
  have h := feasible_iff x (quote x w) (prices x states) (rational_mono x w p hw)
    (ordered x states) k univ (fun i _ => by simpa [prices] using cover i) E
  simpa only [fits, liftPlan, run, Rat.cast_le] using h

/-- The fast plan may choose different tied cuts from the table but
certifies the same exact value, with its own maximizing strike. -/
theorem fast_exact (p : FinDist S) (hw : ∀ i, (w i : ℝ) = p.pmf i)
    (states : List S) (cover : ∀ i, i ∈ states) (k : ℕ) :
    let y := fun i => (x i : ℝ)
    let a := fast x w states k
    (a.value : ℝ) = (solve y p (prices x states) k).value ∧
      IntervalReport y a.report ∧
      (∀ K, call y p K - compressed y a.report p K ≤ a.value) ∧
      call y p a.strike - compressed y a.report p a.strike = a.value := by
  let y := fun i => (x i : ℝ)
  let a := fast x w states k
  obtain ⟨ha, eq⟩ := accelerated x (quote x w) (prices x states) (rational_mono x w p hw)
    (ordered x states) k univ (fun i _ => by simpa [prices] using cover i)
  have hr : IntervalReport y a.report := fun i j l h g =>
    ha.1 i j l (Rat.cast_le.mp h) (Rat.cast_le.mp g)
  have lift (s : Finset S) : quote y p.pmf s =
      (((quote x w s).1 : ℝ), ((quote x w s).2 : ℝ)) := by
    rw [← funext hw]
    exact lift_quote x w s
  have bound : ∀ K, call y p K - compressed y a.report p K ≤ a.value := by
    apply (error_iff y p a.report hr _).mpr
    intro b
    rw [lift]
    exact Rat.cast_le.mpr (ha.2.1 b)
  refine ⟨?_, hr, bound, (bound a.strike).antisymm ?_⟩
  · rw [← run_eq x w p hw]
    exact congrArg (fun z : ℚ => (z : ℝ)) eq
  obtain ⟨b, hb⟩ := ha.2.2
  have e := (peak y p (univ.filter fun i => a.report i = b)).1
  change quote x w (univ.filter fun i => a.report i = b) = (a.value, a.strike) at hb
  rw [lift, hb] at e
  exact e.symm.le.trans (single y p a.report b a.strike)

omit [DecidableEq S] in
/-- Transfer the sharp golden-ratio guarantee directly to the accelerated
rational plan, against any report that respects tied prices. -/
theorem fast_approx [Fintype B] [DecidableEq B] (p : FinDist S)
    (hw : ∀ i, (w i : ℝ) = p.pmf i) (states : List S) (cover : ∀ i, i ∈ states)
    (k : ℕ) (r : S → B) (size : Fintype.card B ≤ k + 1)
    (tie : ∀ i j, x i = x j → r i = r j) {E : ℝ}
    (h : ∀ K, call (fun i => (x i : ℝ)) p K -
      compressed (fun i => (x i : ℝ)) r p K ≤ E) :
    ((fast x w states k).value : ℝ) ≤ Real.goldenRatio * E := by
  classical
  rw [(fast_exact x w p hw states cover k).1]
  exact approx _ p r (prices x states) (fun i => by simpa [prices] using cover i) k size
    (fun i j e => tie i j (Rat.cast_inj.mp e)) h
end Rational

end MathEconLib.Examples.CompressedCall.IntervalDP
