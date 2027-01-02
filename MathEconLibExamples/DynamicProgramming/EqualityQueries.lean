/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Priced sequential equality queries with final inference

A hidden state belongs to a finite menu. Testing equality to a state costs
that state's query price. A positive response terminates the search; a
negative response removes the tested state. Once one candidate remains it
is inferred without a test. A deterministic admissible policy is thus a
list of all but one candidate on the all-negative branch.

The classical sequential-search interchange rule orders the queried states
by decreasing probability per unit price. It applies only after fixing the
inferred state. The exact minimum is an unordered-pair tariff minimized over
the inferred state; the last state in the global density order need not be
optimal to infer.

Weights may be unnormalized; the native FinDist client uses actual
probability masses. No claim about arbitrary subset questions, noisy
tests, differential entropy, or the optimal general prefix-code problem.
The unit-price entropy bound uses Kraft equality and the classical Gibbs
inequality; exact equality is possible for the comb-shaped dyadic prior.
-/

@[expose] public noncomputable section
namespace MathEconLibExamples.EqualityQueries

open MathEconLib.Probability
open scoped BigOperators

variable {I : Type*}

/-- The expected query expenditure on the unique continuing negative branch.
Each query is paid by its own state, all later queried states, and the
inferred state. With normalized weights this is ordinary expected cost. -/
def weightedCost (p c : I → ℝ) (j : I) : List I → ℝ
  | [] => 0
  | a :: l => c a * (p a + p j) +
      (l.map fun b => c a * p b).sum + weightedCost p c j l

/-- Unordered-pair lower tariff for the same queried candidates. Each
unordered queried pair pays the smaller of its two possible order costs. -/
def lowerCost (p c : I → ℝ) (j : I) : List I → ℝ
  | [] => 0
  | a :: l => c a * (p a + p j) +
      (l.map fun b => min (c a * p b) (c b * p a)).sum + lowerCost p c j l

private theorem map_sum_le (f g : I → ℝ) (l : List I)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem map_sum_eq (f g : I → ℝ) (l : List I)
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by
  apply le_antisymm
  · exact map_sum_le f g l fun a ha => (h a ha).le
  · exact map_sum_le g f l fun a ha => (h a ha).ge

private theorem map_sum_mul (p : I → ℝ) (k : ℝ) (l : List I) :
    (l.map fun b => k * p b).sum = k * (l.map p).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

/-- First-query dynamic cost identity: the price is paid precisely on
the remaining probability mass, including the free final inference. -/
theorem weightedCost_step (p c : I → ℝ) (j a : I) (l : List I) :
    weightedCost p c j (a :: l) =
      c a * (p a + p j + (l.map p).sum) + weightedCost p c j l := by
  rw [weightedCost, map_sum_mul]
  ring

/-- The lower tariff is independent of the order representing the unordered
queried set. This equality holds even for lists with repeated entries. -/
theorem lowerCost_perm (p c : I → ℝ) (j : I) {l m : List I} (h : l.Perm m) :
    lowerCost p c j l = lowerCost p c j m := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    have hs := (h.map fun b => min (c a * p b) (c b * p a)).sum_eq
    simp only [lowerCost, hs, ih]
  | swap a b l =>
    simp only [lowerCost, List.map_cons, List.sum_cons]
    rw [min_comm (c b * p a) (c a * p b)]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every order with the same inferred state pays at least the pair tariff. -/
theorem lowerCost_le (p c : I → ℝ) (j : I) (l : List I) :
    lowerCost p c j l ≤ weightedCost p c j l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hs := map_sum_le (fun b => min (c a * p b) (c b * p a))
      (fun b => c a * p b) l (fun b _ => min_le_left _ _)
    simp only [lowerCost, weightedCost]
    linarith

/-- Pairwise density order attains the lower tariff exactly. -/
theorem weightedCost_eq_of_pairwise (p c : I → ℝ) (j : I) (l : List I)
    (h : l.Pairwise fun a b => c a * p b ≤ c b * p a) :
    weightedCost p c j l = lowerCost p c j l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 h
    have hs := map_sum_eq (fun b => c a * p b)
      (fun b => min (c a * p b) (c b * p a)) l (fun b hb => (min_eq_left (ha b hb)).symm)
    simp only [weightedCost, lowerCost, ih hl, hs]

/-- The ordinary density-order comparison as a Boolean for native merge sort. -/
def densityBefore (p c : I → ℝ) (a b : I) : Bool :=
  decide (p b / c b ≤ p a / c a)

/-- Native constructive sort attains the order-independent tariff whenever
each query price is strictly positive. -/
theorem sorted_attains (p c : I → ℝ) (j : I) (l : List I)
    (hc : ∀ a, 0 < c a) :
    (l.mergeSort (densityBefore p c)).Perm l ∧
    weightedCost p c j (l.mergeSort (densityBefore p c)) = lowerCost p c j l := by
  let R := densityBefore p c
  have ht : ∀ a b d : I, R a b → R b d → R a d := by
    intro a b d hab hbd
    simp only [R, densityBefore, decide_eq_true_eq] at *
    exact hbd.trans hab
  have htotal : ∀ a b : I, R a b || R b a := by
    intro a b
    simp only [R, densityBefore, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hperm := List.mergeSort_perm l R
  have hp := List.pairwise_mergeSort ht htotal l
  have hcross : (l.mergeSort R).Pairwise fun a b => c a * p b ≤ c b * p a :=
    hp.imp fun {a b} hab => by
      have hh : p b / c b ≤ p a / c a := by
        simpa only [R, densityBefore, decide_eq_true_eq] using hab
      have hmul := (div_le_div_iff₀ (hc b) (hc a)).mp hh
      simpa only [mul_comm] using hmul
  exact ⟨hperm, (weightedCost_eq_of_pairwise p c j _ hcross).trans
    (lowerCost_perm p c j hperm)⟩

/-- Pair tariff in the alternative experiment where even the final state
is queried, rather than inferred. -/
def allLower (p c : I → ℝ) : List I → ℝ
  | [] => 0
  | a :: l => c a * p a + (l.map fun b => min (c a * p b) (c b * p a)).sum +
      allLower p c l

/-- The exact savings from inference subtract the extra cost of moving
the inferred candidate to the end. The sum ranges over the other candidates. -/
def inferenceSavings (p c : I → ℝ) (j : I) (l : List I) : ℝ :=
  c j * p j - (l.map fun a => max 0 (c a * p j - c j * p a)).sum

private theorem savings_identity (p c : I → ℝ) (j : I) (l : List I) :
    (l.map fun a => min (c j * p a) (c a * p j)).sum + allLower p c l =
      lowerCost p c j l -
        (l.map fun a => max 0 (c a * p j - c j * p a)).sum := by
  induction l with
  | nil => simp [allLower, lowerCost]
  | cons a l ih =>
    have h : min (c j * p a) (c a * p j) =
        c a * p j - max 0 (c a * p j - c j * p a) := by
      rcases le_total (c j * p a) (c a * p j) with hh | hh
      · rw [min_eq_left hh, max_eq_right (sub_nonneg.mpr hh)]
        ring
      · rw [min_eq_right hh, max_eq_left (sub_nonpos.mpr hh)]
        ring
    simp only [List.map_cons, List.sum_cons, allLower, lowerCost, h]
    linarith only [ih]

/-- Exact alternative tariff: all-query minimum minus inference savings.
This uses a representation with the inferred mark first, not a proposed
query order; the actual query order is chosen separately by sorting. -/
theorem inferred_eq_allLower_sub_savings (p c : I → ℝ) (j : I) (l : List I) :
    lowerCost p c j l = allLower p c (j :: l) - inferenceSavings p c j l := by
  simp only [allLower, inferenceSavings]
  linarith only [savings_identity p c j l]

section Finite

variable [DecidableEq I]

/-- Actual path expenditure conditional on a hidden state. The terminal
empty query list has zero further cost. -/
def pathCost (c : I → ℝ) (x : I) : List I → ℝ
  | [] => 0
  | a :: l => c a + if x = a then 0 else pathCost c x l

omit [DecidableEq I] in
private theorem map_sum_add (f g : I → ℝ) (l : List I) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- The recursion really is the weighted expectation of the path cost,
not merely a bound. Each hidden state is represented once, including the
free final inference. No assumption of equal query prices is needed. -/
theorem weightedCost_eq_path_expect (p c : I → ℝ) (j : I) (l : List I)
    (hd : l.Nodup) (hj : j ∉ l) :
    weightedCost p c j l =
      (l.map fun x => p x * pathCost c x l).sum + p j * pathCost c j l := by
  induction l with
  | nil => simp [weightedCost, pathCost]
  | cons a l ih =>
    have hn : a ∉ l := (List.nodup_cons.mp hd).1
    have hja : j ≠ a := fun h => hj (by simp [h])
    have hjl : j ∉ l := fun h => hj (by simp [h])
    have hs := map_sum_eq
      (fun x => p x * pathCost c x (a :: l))
      (fun x => c a * p x + p x * pathCost c x l) l (fun x hx => by
        have hxa : x ≠ a := fun h => hn (h ▸ hx)
        simp only [pathCost, ite_eq_right hxa]
        ring)
    simp only [weightedCost, List.map_cons, List.sum_cons]
    rw [hs, map_sum_add, ih (List.nodup_cons.mp hd).2 hjl]
    simp only [pathCost, ite_true, ite_eq_right hja]
    ring

/-- Unit query costs count the number of tests; every state takes at most
the length of the query list. -/
theorem unit_path_le_length (x : I) (l : List I) :
    pathCost (fun _ => 1) x l ≤ (l.length : ℝ) := by
  induction l with
  | nil => simp [pathCost]
  | cons a l ih =>
    simp only [pathCost, List.length_cons, Nat.cast_succ]
    split
    · have hn : 0 ≤ (l.length : ℝ) := Nat.cast_nonneg _
      linarith
    · linarith

/-- The inferred state takes exactly that many tests. -/
theorem inferred_unit_path (j : I) (l : List I) (hj : j ∉ l) :
    pathCost (fun _ => 1) j l = (l.length : ℝ) := by
  induction l with
  | nil => simp [pathCost]
  | cons a l ih =>
    have hja : j ≠ a := fun h => hj (by simp [h])
    have hjl : j ∉ l := fun h => hj (by simp [h])
    simp only [pathCost, ite_eq_right hja, List.length_cons, Nat.cast_succ, ih hjl]
    ring

/-- Number of paid queries on the deterministic path of a hidden state. -/
def pathDepth (x : I) : List I → ℕ
  | [] => 0
  | a :: l => if x = a then 1 else pathDepth x l + 1

/-- The unit-price path cost is exactly the natural query depth. -/
theorem unit_pathCost_eq_depth (x : I) (l : List I) :
    pathCost (fun _ => 1) x l = (pathDepth x l : ℝ) := by
  induction l with
  | nil => simp [pathCost, pathDepth]
  | cons a l ih =>
    by_cases h : x = a
    · simp [pathCost, pathDepth, h]
    · simp only [pathCost, pathDepth, ite_eq_right h, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- Complete singleton-query trees are combs: each nonterminal step
has one positive branch and one continuing negative branch. Their
binary Kraft sum is identically one, including the empty-query boundary. -/
theorem kraft_eq_one (j : I) (l : List I) (hd : l.Nodup) (hj : j ∉ l) :
    (l.map fun x => (1 / 2 : ℝ) ^ pathDepth x l).sum +
      (1 / 2 : ℝ) ^ pathDepth j l = 1 := by
  induction l with
  | nil => simp [pathDepth]
  | cons a l ih =>
    have hn : a ∉ l := (List.nodup_cons.mp hd).1
    have hja : j ≠ a := fun h => hj (by simp [h])
    have hjl : j ∉ l := fun h => hj (by simp [h])
    have hs := map_sum_eq (fun x => (1 / 2 : ℝ) ^ pathDepth x (a :: l))
      (fun x => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ pathDepth x l) l
      (fun x hx => by
        have hxa : x ≠ a := fun h => hn (h ▸ hx)
        simp only [pathDepth, ite_eq_right hxa, pow_succ]
        ring)
    simp only [List.map_cons, List.sum_cons]
    rw [hs, map_sum_mul]
    simp only [pathDepth, ite_true, ite_eq_right hja, pow_succ]
    linarith only [ih (List.nodup_cons.mp hd).2 hjl]

/-- Single-state Gibbs tariff in natural-log units. The dyadic mass is
strictly positive even for large depths. -/
theorem entropy_term_le (p : ℝ) (hp : 0 < p) (d : ℕ) :
    -p * Real.log p ≤ p * (d : ℝ) * Real.log 2 + (1 / 2 : ℝ)^d - p := by
  let q : ℝ := (1 / 2 : ℝ)^d
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hlog : Real.log q = -(d : ℝ) * Real.log 2 := by
    dsimp [q]
    rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  have hc : p * (q / p - 1) = q - p := by
    rw [mul_sub, mul_div_cancel₀ q hp.ne', mul_one]
  rw [Real.log_div hq.ne' hp.ne', hlog, hc] at h
  change -p * Real.log p ≤ p * (d : ℝ) * Real.log 2 + q - p
  linarith only [h]

omit [DecidableEq I] in
private theorem map_sum_sub (f g : I → ℝ) (l : List I) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Binary Shannon entropy on the enumerated candidates, in bits. -/
def entropyBits (p : I → ℝ) (j : I) (l : List I) : ℝ :=
  ((l.map fun x => -p x * Real.log (p x)).sum - p j * Real.log (p j)) /
    Real.log 2

omit [DecidableEq I] in
/-- Shannon lower bound on the mean number of paid queries. Positivity and
normalization refer to exactly the enumerated states, including inference.
The proof sums the pointwise Gibbs inequality and cancels the Kraft sum. -/
theorem entropyBits_le_weightedCost (p : I → ℝ) (j : I) (l : List I)
    (hd : l.Nodup) (hj : j ∉ l) (hp : ∀ x, 0 < p x)
    (hnorm : (l.map p).sum + p j = 1) :
    entropyBits p j l ≤ weightedCost p (fun _ => 1) j l := by
  classical
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f := fun x => p x * (pathDepth x l : ℝ)
  let q := fun x => (1 / 2 : ℝ) ^ pathDepth x l
  have hs := map_sum_le (fun x => -p x * Real.log (p x))
    (fun x => Real.log 2 * f x + q x - p x) l (fun x _ => by
      have ht := entropy_term_le (p x) (hp x) (pathDepth x l)
      dsimp [f, q]
      linarith only [ht])
  rw [map_sum_sub, map_sum_add, map_sum_mul] at hs
  have hk : (l.map q).sum + q j = 1 := kraft_eq_one j l hd hj
  have ht : -p j * Real.log (p j) ≤ Real.log 2 * f j + q j - p j := by
    have ht := entropy_term_le (p j) (hp j) (pathDepth j l)
    dsimp [f, q]
    linarith only [ht]
  have he := weightedCost_eq_path_expect p (fun _ => 1) j l hd hj
  simp only [unit_pathCost_eq_depth] at he
  change weightedCost p (fun _ => 1) j l = (l.map f).sum + f j at he
  unfold entropyBits
  apply (div_le_iff₀ hlog).2
  rw [he]
  linarith only [hs, hk, ht, hnorm]

/-- The native finite distribution's full entropy is bounded by the
expected depth of every exhaustive equality-query policy. -/
theorem finDist_entropy_le_weightedCost [Fintype I] (p : FinDist I)
    (hp : ∀ x, 0 < p.pmf x) (j : I) (l : List I)
    (hl : l.Perm (Finset.univ.erase j).toList) :
    (∑ x, -p.pmf x * Real.log (p.pmf x)) / Real.log 2 ≤
      weightedCost p.pmf (fun _ => 1) j l := by
  have hd := hl.nodup_iff.mpr (Finset.nodup_toList _)
  have hj : j ∉ l := by
    intro hh
    have hm := hl.mem_iff.mp hh
    simp at hm
  have hs (f : I → ℝ) : (l.map f).sum + f j = ∑ x, f x := by
    rw [(hl.map f).sum_eq, Finset.sum_map_toList]
    exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
  have hh := entropyBits_le_weightedCost p.pmf j l hd hj hp
    ((hs p.pmf).trans p.sum_one)
  unfold entropyBits at hh
  rw [← hs (fun x => -p.pmf x * Real.log (p.pmf x))]
  simpa only [neg_mul, sub_eq_add_neg] using hh

/-- Exact minimum conditional on the chosen final inferred candidate.
The Finset enumeration is arbitrary; the pair tariff is symmetric. -/
def inferredMinimum (p c : I → ℝ) (s : Finset I) (j : I) : ℝ :=
  lowerCost p c j (s.erase j).toList

/-- A policy testing each noninferred candidate once is optimal exactly
when its expected cost attains the lower tariff; such a policy always exists. -/
theorem inferredMinimum_attained (p c : I → ℝ) (s : Finset I) (j : I)
    (hc : ∀ a, 0 < c a) :
    (∃ l : List I, l.Perm (s.erase j).toList ∧
      weightedCost p c j l = inferredMinimum p c s j) ∧
    ∀ l : List I, l.Perm (s.erase j).toList →
      inferredMinimum p c s j ≤ weightedCost p c j l := by
  constructor
  · exact ⟨_, sorted_attains p c j (s.erase j).toList hc⟩
  · intro l hl
    rw [inferredMinimum, ← lowerCost_perm p c j hl]
    exact lowerCost_le p c j l

/-- The global optimum is the minimum of the exact fixed-inference tariffs.
A complete certificate includes an inferred state, its attaining sorted
query list, and a bound against every feasible policy. -/
theorem global_attained (p c : I → ℝ) (s : Finset I) (hs : s.Nonempty)
    (hc : ∀ a, 0 < c a) :
    ∃ j ∈ s, ∃ l : List I, l.Perm (s.erase j).toList ∧
      weightedCost p c j l = inferredMinimum p c s j ∧
      ∀ k ∈ s, ∀ m : List I, m.Perm (s.erase k).toList →
        weightedCost p c j l ≤ weightedCost p c k m := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s (inferredMinimum p c s) hs
  obtain ⟨l, hl, he⟩ := (inferredMinimum_attained p c s j hc).1
  refine ⟨j, hj, l, hl, he, ?_⟩
  intro k hk m hm
  rw [he]
  exact (hmin k hk).trans ((inferredMinimum_attained p c s k hc).2 m hm)

/-- Actual finite probability client: for a positive-cost identification
experiment on all possible states, there is an attaining expected-cost
minimizer given by the exact unordered tariff. -/
theorem finDist_global_attained [Fintype I] (p : FinDist I) (c : I → ℝ)
    (hc : ∀ a, 0 < c a) :
    ∃ j : I, ∃ l : List I, l.Perm (Finset.univ.erase j).toList ∧
      weightedCost p.pmf c j l = inferredMinimum p.pmf c Finset.univ j ∧
      ∀ k : I, ∀ m : List I, m.Perm (Finset.univ.erase k).toList →
        weightedCost p.pmf c j l ≤ weightedCost p.pmf c k m := by
  obtain ⟨a, _⟩ := p.exists_pmf_pos
  obtain ⟨j, _, l, hl, he, hopt⟩ := global_attained p.pmf c Finset.univ
    ⟨a, Finset.mem_univ a⟩ hc
  exact ⟨j, l, hl, he, fun k m hm => hopt k (Finset.mem_univ k) m hm⟩

/-- A singleton needs no paid query. -/
theorem singleton_free (p c : I → ℝ) (j : I) :
    inferredMinimum p c {j} j = 0 := by
  simp [inferredMinimum, lowerCost]

end Finite
end MathEconLibExamples.EqualityQueries
