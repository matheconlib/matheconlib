/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Edmonds
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Separable returns on integral polymatroids

The classical marginal allocation algorithm (Federgruen and Groenevelt, 1986).
A run takes any best feasible nonnegative unit gain and may stop when no positive
gain remains. Zero gains are optional, so even nonunique optima admit a run.
The local certificate tests additions, deletions and transfers against the same
capacity system. Free disposal allows utilities to decrease.

The proofs only need submodularity of the natural-valued bounds. Normalization
and monotonicity need not be separately supplied.
-/

@[expose] public section
namespace MathEconLib.Optimization.Edmonds.Marginal

open Finset MathEconLib.Preferences
variable {V : Type*} [Fintype V] [DecidableEq V]
  {r : Finset V → ℕ} {u : V → ℕ → ℝ} {x y z : V → ℕ} {i : V}

/-- Integral points of the packing region. -/
def feasible (r : Finset V → ℕ) : Set (V → ℕ) :=
  {x | ∀ s : Finset V, ∑ j ∈ s, x j ≤ r s}

omit [Fintype V] [DecidableEq V] in
theorem mem_iff (r : Finset V → ℕ) (x : V → ℕ) :
    x ∈ feasible r ↔ (fun j => (x j : ℝ)) ∈ polymatroid (fun s => (r s : ℝ)) := by
  simp [feasible, polymatroid, ← Nat.cast_sum]

/-- Add one unit at i. -/
def inc (x : V → ℕ) (i j : V) := x j + if j = i then 1 else 0

/-- Separable welfare, including any initial utility. -/
noncomputable def welfare (u : V → ℕ → ℝ) (x : V → ℕ) := ∑ j, u j (x j)

/-- Gain from buying unit k + 1. -/
noncomputable def gain (u : V → ℕ → ℝ) (i : V) (k : ℕ) := u i (k + 1) - u i k

omit [Fintype V] in
private theorem sum_inc (s : Finset V) (x : V → ℕ) (i : V) :
    ∑ j ∈ s, inc x i j = ∑ j ∈ s, x j + if i ∈ s then 1 else 0 := by
  simp [inc, sum_add_distrib]

theorem welfare_inc (u : V → ℕ → ℝ) (x : V → ℕ) (i : V) :
    welfare u (inc x i) = welfare u x + gain u i (x i) := by
  have h : ∀ j, u j (inc x i j) = u j (x j) + if j = i then gain u i (x i) else 0 := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [inc, gain]
    · simp [inc, hj]
  simp [welfare, h, sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
private theorem down (hy : y ∈ feasible r) (h : x ≤ y) : x ∈ feasible r :=
  fun s => (sum_le_sum fun j _ => h j).trans (hy s)

omit [Fintype V] in
private theorem le_inc (x : V → ℕ) (i : V) : x ≤ inc x i :=
  fun _ => Nat.le_add_right _ _

omit [Fintype V] in
private theorem fits (h : x ≤ y) (hi : x i < y i) : inc x i ≤ y := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa [inc] using Nat.succ_le_of_lt hi
  · simpa [inc, hj] using h j

omit [Fintype V] in
private theorem remove (h : x ≤ y) (hi : x i < y i) :
    ∃ b, x ≤ b ∧ inc b i = y := by
  refine ⟨fun j => y j - if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [ite_true]
      omega
    · simpa [hj] using h j
  · funext j
    by_cases hj : j = i
    · subst j
      simp only [inc, ite_true]
      omega
    · simp [inc, hj]

omit [Fintype V] in
/-- If y cannot take the new unit, release a unit above x from a smallest
tight coalition containing i. The same release covers every binding constraint. -/
theorem exchange [Finite V] (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hy : y ∈ feasible r) (h : x ≤ y) (hi : inc x i ∈ feasible r)
    (hb : inc y i ∉ feasible r) :
    ∃ j b, x ≤ b ∧ inc b j = y ∧ inc b i ∈ feasible r := by
  let := Fintype.ofFinite V
  let tight := (univ : Finset (Finset V)).filter fun s => i ∈ s ∧ ∑ j ∈ s, y j = r s
  have ht : ∀ s, s ∈ tight ↔ i ∈ s ∧ ∑ j ∈ s, y j = r s := by simp [tight]
  have hn : tight.Nonempty := by
    by_contra he
    apply hb
    intro s
    rw [sum_inc]
    have ha := hy s
    split
    · rename_i his
      have ne : ∑ j ∈ s, y j ≠ r s := fun eq => he ⟨s, (ht s).mpr ⟨his, eq⟩⟩
      omega
    · exact ha
  obtain ⟨s, hst, hmin⟩ := exists_min_image tight card hn
  obtain ⟨his, he⟩ := (ht s).mp hst
  have hlt : ∑ j ∈ s, x j < ∑ j ∈ s, y j := by
    have hx := hi s
    rw [sum_inc, ite_eq_left his, ← he] at hx
    exact hx
  obtain ⟨j, hj, hjl⟩ : ∃ j ∈ s, x j < y j := by
    by_contra! hn
    exact hlt.not_ge (sum_le_sum hn)
  obtain ⟨b, hxb, hby⟩ := remove h hjl
  refine ⟨j, b, hxb, hby, ?_⟩
  intro t
  rw [sum_inc]
  have hyb := sum_inc t b j
  rw [hby] at hyb
  have hyt := hy t
  by_cases hti : i ∈ t ∧ ∑ k ∈ t, y k = r t
  · have hint : s ∩ t ∈ tight := by
      refine (ht _).mpr ⟨mem_inter.mpr ⟨his, hti.1⟩, ?_⟩
      have hu := hy (s ∪ t)
      have hv := hy (s ∩ t)
      have ha := hs s t
      have hd := sum_union_inter (s₁ := s) (s₂ := t) (f := y)
      omega
    have hjt : j ∈ t := by
      by_contra hn
      exact (hmin _ hint).not_gt (card_lt_card
        ⟨inter_subset_left, fun sub => hn (mem_inter.mp (sub hj)).2⟩)
    rw [ite_eq_left hjt] at hyb
    split <;> omega
  · have hle : ∑ k ∈ t, b k ≤ ∑ k ∈ t, y k := by omega
    split
    · rename_i hit
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hle (lt_of_le_of_ne hyt (fun h => hti ⟨hit, h⟩)))
    · exact hle.trans hyt

/-- A best feasible increment with weakly positive marginal return. -/
def Best (r : Finset V → ℕ) (u : V → ℕ → ℝ) (x : V → ℕ) (i : V) : Prop :=
  inc x i ∈ feasible r ∧ 0 ≤ gain u i (x i) ∧
    ∀ j, inc x j ∈ feasible r → gain u j (x j) ≤ gain u i (x i)

/-- A complete greedy run, including its stopping test. -/
inductive Run (r : Finset V → ℕ) (u : V → ℕ → ℝ) : (V → ℕ) → (V → ℕ) → Prop
  | stop {x : V → ℕ} (done : ∀ i, inc x i ∈ feasible r → gain u i (x i) ≤ 0) : Run r u x x
  | step {x z : V → ℕ} {i : V} (best : Best r u x i) (tail : Run r u (inc x i) z) : Run r u x z

/-- A local check at y. For a deletion or transfer, b is y with one unit removed. -/
def Certificate (r : Finset V → ℕ) (u : V → ℕ → ℝ) (y : V → ℕ) : Prop :=
  y ∈ feasible r ∧ (∀ i, inc y i ∈ feasible r → gain u i (y i) ≤ 0) ∧
    ∀ b j, inc b j = y → 0 ≤ gain u j (b j) ∧
      ∀ i, inc b i ∈ feasible r → gain u i (b i) ≤ gain u j (b j)

private theorem extend (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hd : ∀ j, Antitone (gain u j)) (hi : Best r u x i)
    (hy : y ∈ feasible r) (h : x ≤ y) :
    ∃ b, b ∈ feasible r ∧ inc x i ≤ b ∧ welfare u y ≤ welfare u b := by
  rcases (h i).eq_or_lt with he | hl
  · by_cases ht : inc y i ∈ feasible r
    · refine ⟨inc y i, ht, fun j => Nat.add_le_add_right (h j) _, ?_⟩
      rw [welfare_inc, ← he]
      exact le_add_of_nonneg_right hi.2.1
    obtain ⟨j, b, hb, hby, hbi⟩ := exchange hs hy h hi.1 ht
    have hj := hi.2.2 j (down hy (show inc x j ≤ y by
      rw [← hby]
      exact fun k => Nat.add_le_add_right (hb k) _))
    have hbj := (hd j (hb j)).trans hj
    have hbe : x i = b i := le_antisymm (hb i) (by
      rw [he, ← hby]
      exact le_inc b j i)
    refine ⟨inc b i, hbi, fun k => Nat.add_le_add_right (hb k) _, ?_⟩
    rw [← hby, welfare_inc, welfare_inc, ← hbe]
    exact add_le_add_right hbj _
  · exact ⟨y, hy, fits h hl, le_rfl⟩

/-- Every tie resolution dominates every feasible extension of the starting point. -/
theorem Run.dominates (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hd : ∀ j, Antitone (gain u j)) (run : Run r u x z)
    (hy : y ∈ feasible r) (h : x ≤ y) : welfare u y ≤ welfare u z := by
  induction run generalizing y with
  | @stop x done =>
    apply sum_le_sum
    intro i _
    by_cases he : x i = y i
    · exact le_of_eq (congrArg (u i) he.symm)
    have hn := done i (down hy (fits h (lt_of_le_of_ne (h i) he)))
    suffices ∀ k, x i ≤ k → u i k ≤ u i (x i) from this _ (h i)
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (sub_nonpos.mp ((hd i hk).trans hn)).trans ih
  | step best _ ih =>
    obtain ⟨b, hb, hxb, hw⟩ := extend hs hd best hy h
    exact hw.trans (ih hb hxb)

theorem Run.optimal (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hd : ∀ j, Antitone (gain u j)) (run : Run r u 0 z) :
    z ∈ Choice.maximizers (Preference.ofUtility (welfare u)) (feasible r) := by
  rw [Choice.mem_maximizers_ofUtility]
  have hf : ∀ a b, Run r u a b → a ∈ feasible r → b ∈ feasible r := by
    intro a b hr ha
    induction hr with
    | stop => exact ha
    | step best _ ih => exact ih best.1
  exact ⟨hf _ _ run (by intro s; simp), fun y hy => run.dominates hs hd hy (fun _ => Nat.zero_le _)⟩

/-- Necessary one-unit tests, even without diminishing returns. -/
theorem certificate_of_optimal
    (hy : y ∈ Choice.maximizers (Preference.ofUtility (welfare u)) (feasible r)) :
    Certificate r u y := by
  rw [Choice.mem_maximizers_ofUtility] at hy
  have h : ∀ b ∈ feasible r, welfare u b ≤ welfare u y := fun _ hb => hy.2 hb
  refine ⟨hy.1, fun i hi => ?_, fun b j hj => ?_⟩
  · have ha := h _ hi
    rw [welfare_inc] at ha
    linarith
  · have hb : b ∈ feasible r := down hy.1 (hj ▸ le_inc b j : b ≤ y)
    rw [← hj, welfare_inc] at h
    refine ⟨by linarith [h b hb], fun i hi => ?_⟩
    have ha := h _ hi
    rw [welfare_inc] at ha
    linarith

omit [Fintype V] in
/-- Given a locally certified target, some best increment still fits below it. -/
private theorem best_below [Finite V] (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hd : ∀ j, Antitone (gain u j)) (hy : Certificate r u y)
    (h : x ≤ y) (hne : x ≠ y) : ∃ i, Best r u x i ∧ inc x i ≤ y := by
  let := Fintype.ofFinite V
  have hn : (univ.filter fun j => x j < y j).Nonempty := by
    by_contra hem
    apply hne
    funext j
    exact (h j).eq_or_lt.resolve_right fun hl => hem ⟨j, by simp [hl]⟩
  obtain ⟨i, him, hm⟩ := exists_max_image _ (fun j => gain u j (x j)) hn
  have hi := (mem_filter.mp him).2
  have hiy := fits h hi
  refine ⟨i, ⟨down hy.1 hiy, ?_, ?_⟩, hiy⟩
  · obtain ⟨b, hb, hby⟩ := remove h hi
    exact (hy.2.2 b i hby).1.trans (hd i (hb i))
  intro k hk
  rcases (h k).eq_or_lt with he | hl
  · by_cases ha : inc y k ∈ feasible r
    · obtain ⟨b, hb, hby⟩ := remove h hi
      rw [he]
      exact (hy.2.1 k ha).trans ((hy.2.2 b i hby).1.trans (hd i (hb i)))
    obtain ⟨j, b, hb, hby, hbk⟩ := exchange hs hy.1 h hk ha
    have hj : x j < y j := by
      rw [← hby]
      simpa [inc] using Nat.lt_succ_of_le (hb j)
    have hkb : x k = b k := le_antisymm (hb k) (by
      rw [he, ← hby]
      exact le_inc b j k)
    rw [hkb]
    exact ((hy.2.2 b j hby).2 k hbk).trans
      ((hd j (hb j)).trans (hm j (by simp [hj])))
  · exact hm k (by simp [hl])

omit [Fintype V] in
/-- Every allocation passing the three local tests has a greedy realization. -/
theorem Certificate.run [Finite V] (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hd : ∀ j, Antitone (gain u j)) (hy : Certificate r u y) : Run r u 0 y := by
  let := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ a ≤ y, ∑ j, y j ≤ ∑ j, a j + n → Run r u a y from
    this (∑ j, y j) 0 (fun _ => Nat.zero_le _) (by simp)
  intro n
  induction n with
  | zero =>
    intro a ha h
    have he : a = y := by
      funext i
      exact (ha i).eq_or_lt.resolve_right fun hl =>
        (sum_lt_sum (fun j _ => ha j) ⟨i, mem_univ _, hl⟩).not_ge h
    rw [he]
    exact .stop hy.2.1
  | succ n ih =>
    intro a ha h
    by_cases he : a = y
    · rw [he]
      exact .stop hy.2.1
    obtain ⟨j, hj, hjy⟩ := best_below hs hd hy ha he
    apply Run.step hj
    apply ih _ hjy
    rw [sum_inc, ite_eq_left (mem_univ _)]
    omega

/-- No profitable feasible addition, deletion or transfer iff globally optimal. -/
theorem optimal_iff (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hd : ∀ j, Antitone (gain u j)) (y : V → ℕ) :
    y ∈ Choice.maximizers (Preference.ofUtility (welfare u)) (feasible r) ↔
      Certificate r u y :=
  ⟨certificate_of_optimal, fun h => (h.run hs hd).optimal hs hd⟩

/-- Exactly the maximizing allocations are obtainable by greedy tie choices. -/
theorem run_iff (hs : ∀ a b, r (a ∪ b) + r (a ∩ b) ≤ r a + r b)
    (hd : ∀ j, Antitone (gain u j)) (y : V → ℕ) :
    Run r u 0 y ↔ y ∈ Choice.maximizers (Preference.ofUtility (welfare u)) (feasible r) :=
  ⟨fun h => h.optimal hs hd, fun h => (certificate_of_optimal h).run hs hd⟩

omit [Fintype V] in
/-- A completed run exists even without concavity. Each step consumes one unit
of the remaining grand-coalition bound. -/
theorem exists_run [Finite V] (r : Finset V → ℕ) (u : V → ℕ → ℝ) : ∃ y, Run r u 0 y := by
  classical
  let := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ a ∈ feasible r, r univ ≤ ∑ j, a j + n → ∃ b, Run r u a b from
    this (r univ) 0 (by intro s; simp) (by simp)
  intro n
  induction n with
  | zero =>
    intro a _ h
    refine ⟨a, .stop fun i hi => ?_⟩
    have hi' := hi univ
    rw [sum_inc, ite_eq_left (mem_univ _)] at hi'
    omega
  | succ n ih =>
    intro a _ h
    by_cases done : ∀ i, inc a i ∈ feasible r → gain u i (a i) ≤ 0
    · exact ⟨a, .stop done⟩
    push Not at done
    obtain ⟨i, hi, hp⟩ := done
    let s := univ.filter fun j => inc a j ∈ feasible r
    have hm : ∀ j, j ∈ s ↔ inc a j ∈ feasible r := by simp [s]
    obtain ⟨j, hj, hmax⟩ := exists_max_image s (fun k => gain u k (a k)) ⟨i, (hm i).mpr hi⟩
    obtain ⟨b, hb⟩ := ih (inc a j) ((hm j).mp hj) (by
      rw [sum_inc, ite_eq_left (mem_univ _)]
      omega)
    exact ⟨b, .step (i := j) ⟨(hm j).mp hj, hp.le.trans (hmax i ((hm i).mpr hi)),
      fun k hk => hmax k ((hm k).mpr hk)⟩ hb⟩

end MathEconLib.Optimization.Edmonds.Marginal
