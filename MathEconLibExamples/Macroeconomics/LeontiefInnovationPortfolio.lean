/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefOverlap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Interacting industrial innovation portfolios

A finite catalogue of additive nonnegative cuts in input coefficients is jointly
feasible if removing the whole catalogue leaves nonnegative technology.
Productivity, final demands, resource intensities and nonnegative resource prices
are fixed. The existing two-cut overlap theorem is applied at each current
portfolio, so resource savings are monotone with diminishing marginal returns.

The finite marginal certificate and one-step greedy bound are the classical
submodular maximization argument, here with the concrete Leontief valuation.

## References

G. L. Nemhauser, L. A. Wolsey and M. L. Fisher (1978),
*An analysis of approximations for maximizing submodular set functions—I*,
Mathematical Programming 14, 265–294.
[DOI: 10.1007/BF01588971](https://doi.org/10.1007/BF01588971).
No claim of mathematical novelty or empirical investment recommendation is made.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Leontief.InnovationPortfolio

open Matrix Finset

variable {I R J : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq J]
  (A : Matrix I I ℝ) (E : J → Matrix I I ℝ)

/-- Technology after applying the selected coefficient reductions. -/
def tech (S : Finset J) : Matrix I I ℝ :=
  Matrix.of fun i j => A i j - ∑ q ∈ S, E q i j

/-- Feasibility of all the cuts together and nonnegativity of each cut. -/
def FeasibleCuts (U : Finset J) : Prop :=
  (∀ q ∈ U, ∀ i j, 0 ≤ E q i j) ∧ ∀ i j, (∑ q ∈ U, E q i j) ≤ A i j

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq J] in
theorem tech_empty : tech A E ∅ = A := by
  ext i j
  simp [tech]

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq J] in
theorem tech_nonneg {U S : Finset J} (h : FeasibleCuts A E U) (hS : S ⊆ U) :
    ∀ i j, 0 ≤ tech A E S i j := by
  intro i j
  have hl : (∑ q ∈ S, E q i j) ≤ ∑ q ∈ U, E q i j :=
    sum_le_sum_of_subset_of_nonneg hS fun q hq _ => h.1 q hq i j
  exact sub_nonneg.mpr (hl.trans (h.2 i j))

omit [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq J] in
theorem tech_mono {U S T : Finset J} (h : FeasibleCuts A E U)
    (hST : S ⊆ T) (hT : T ⊆ U) (i j : I) : tech A E T i j ≤ tech A E S i j := by
  have hl : (∑ q ∈ S, E q i j) ≤ ∑ q ∈ T, E q i j :=
    sum_le_sum_of_subset_of_nonneg hST fun q hq _ => h.1 q (hT hq) i j
  exact sub_le_sub_left hl _

omit [Fintype I] [DecidableEq I] [Fintype R] in
theorem tech_insert {S : Finset J} {q : J} (hq : q ∉ S) :
    tech A E S - tech A E (insert q S) = E q := by
  ext i j
  simp only [tech, Matrix.sub_apply, Matrix.of_apply, sum_insert hq]
  ring

omit [Fintype R] [DecidableEq I] [DecidableEq J] in
theorem tech_productive {U S : Finset J} (h : FeasibleCuts A E U)
    (hS : S ⊆ U) (hp : Productive A) : Productive (tech A E S) := by
  apply productive_of_reduction hp
  intro i j
  have hle := tech_mono A E h (empty_subset S) hS i j
  simpa only [tech_empty] using hle

variable (B : Matrix R I ℝ) (d : I → ℝ) (p : R → ℝ)

/-- Primary resource bill at fixed nonnegative prices. -/
def bill (S : Finset J) : ℝ :=
  ∑ r, p r * ((B * (1 - tech A E S)⁻¹) *ᵥ d) r

/-- Gross savings compared with the unmodified productive economy. -/
def value (S : Finset J) : ℝ := bill A E B d p ∅ - bill A E B d p S

omit [DecidableEq J] in
/-- The empty portfolio has zero value. -/
theorem value_empty : value A E B d p ∅ = 0 := by simp [value]

omit [DecidableEq J] in
/-- All jointly feasible coefficient cuts weakly reduce primary resource bills. -/
theorem value_mono {U S T : Finset J} (h : FeasibleCuts A E U) (hST : S ⊆ T)
    (hT : T ⊆ U) (hp : Productive A) (hb : ∀ r i, 0 ≤ B r i)
    (hd : 0 ≤ d) (hprice : ∀ r, 0 ≤ p r) :
    value A E B d p S ≤ value A E B d p T := by
  have hr := resource_mono (tech_nonneg A E h hT) (tech_mono A E h hST hT)
    (tech_productive A E h (hST.trans hT) hp) hb hd
  have hl : bill A E B d p T ≤ bill A E B d p S :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hr r) (hprice r)
  unfold value
  linarith

/-- Full diminishing returns: the original two-cut substitute theorem
is evaluated at the current smaller portfolio, not at the initial technology. -/
theorem diminishing_returns {U S T : Finset J} {q : J}
    (h : FeasibleCuts A E U) (hST : S ⊆ T) (hT : T ⊆ U)
    (hq : q ∈ U) (hqt : q ∉ T) (hp : Productive A) (hb : ∀ r i, 0 ≤ B r i)
    (hd : 0 ≤ d) (hprice : ∀ r, 0 ≤ p r) :
    value A E B d p (insert q T) - value A E B d p T ≤
      value A E B d p (insert q S) - value A E B d p S := by
  have hqS : q ∉ S := fun hq' => hqt (hST hq')
  have hqT : insert q T ⊆ U := insert_subset hq hT
  have hsub : insert q S ⊆ insert q T := insert_subset_insert q hST
  have hr := savings_substitutes (A := tech A E S) (X := tech A E (insert q S))
    (Y := tech A E T) (Z := tech A E (insert q T))
    (tech_productive A E h (hST.trans hT) hp)
    (tech_nonneg A E h hqT) (tech_mono A E h hsub hqT)
    (tech_mono A E h (subset_insert q T) hqT)
    ((tech_insert A E hqS).trans (tech_insert A E hqt).symm) hb hd
  have hl : bill A E B d p T - bill A E B d p (insert q T) ≤
      bill A E B d p S - bill A E B d p (insert q S) := by
    unfold bill
    simp only [← sum_sub_distrib, ← mul_sub]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hr r) (hprice r)
  unfold value
  linarith

section Bound

variable {U : Finset J} (h : FeasibleCuts A E U) (hp : Productive A)
    (hb : ∀ r i, 0 ≤ B r i) (hd : 0 ≤ d) (hprice : ∀ r, 0 ≤ p r)
include h hp hb hd hprice

/-- Any nonnegative upper bound on all remaining singleton marginals
bounds the extra value of adding a competing finite portfolio. -/
theorem union_gain_bound {S O : Finset J} (hS : S ⊆ U) (hO : O ⊆ U)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hm : ∀ q ∈ U, q ∉ S →
      value A E B d p (insert q S) - value A E B d p S ≤ δ) :
    value A E B d p (S ∪ O) ≤ value A E B d p S + (O.card : ℝ) * δ := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have hT : T ⊆ U := (subset_insert q T).trans hO
    have hqU : q ∈ U := hO (mem_insert_self _ _)
    have hST : S ∪ T ⊆ U := union_subset hS hT
    have hi := ih hT
    have he : S ∪ insert q T = insert q (S ∪ T) := by
      ext x
      simp only [mem_union, mem_insert]
      tauto
    rw [he, card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
    by_cases hqST : q ∈ S ∪ T
    · rw [insert_eq_of_mem hqST]
      nlinarith
    · have hqS : q ∉ S := fun hq' => hqST (mem_union_left _ hq')
      have hr := diminishing_returns A E B d p h (subset_union_left : S ⊆ S ∪ T)
        hST hqU hqST hp hb hd hprice
      have hmax := hm q hqU hqS
      linarith

/-- A global upper certificate for every alternative portfolio of size
at most k, regardless of how the current portfolio was obtained. -/
theorem portfolio_upper {S O : Finset J} (hS : S ⊆ U) (hO : O ⊆ U) (k : ℕ)
    (hk : O.card ≤ k) (δ : ℝ) (hδ : 0 ≤ δ)
    (hm : ∀ q ∈ U, q ∉ S →
      value A E B d p (insert q S) - value A E B d p S ≤ δ) :
    value A E B d p O ≤ value A E B d p S + (k : ℝ) * δ := by
  have h₁ := value_mono A E B d p h (subset_union_right : O ⊆ S ∪ O)
    (union_subset hS hO) hp hb hd hprice
  have h₂ := union_gain_bound A E B d p h hp hb hd hprice hS hO δ hδ hm
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (O.card : ℝ) ≤ k) hδ
  linarith

/-- A largest-marginal greedy step contracts the gap to every size-k
alternative by the classical factor 1 - 1/k. No iteration is assumed. -/
theorem greedy_step {S O : Finset J} {q : J} (hS : S ⊆ U) (hO : O ⊆ U)
    (hq : q ∈ U) (k : ℕ) (hk : 0 < k) (hc : O.card ≤ k)
    (hm : ∀ j ∈ U, j ∉ S →
      value A E B d p (insert j S) - value A E B d p S ≤
        value A E B d p (insert q S) - value A E B d p S) :
    value A E B d p O - value A E B d p (insert q S) ≤
      (1 - 1 / (k : ℝ)) * (value A E B d p O - value A E B d p S) := by
  have hδ : 0 ≤ value A E B d p (insert q S) - value A E B d p S :=
    sub_nonneg.mpr (value_mono A E B d p h (subset_insert q S)
      (insert_subset hq hS) hp hb hd hprice)
  have hup := portfolio_upper A E B d p h hp hb hd hprice hS hO k hc _ hδ hm
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hg : (value A E B d p O - value A E B d p S) / (k : ℝ) ≤
      value A E B d p (insert q S) - value A E B d p S :=
    (div_le_iff₀ hkr).mpr (by linarith [hup])
  have he : (1 - 1 / (k : ℝ)) * (value A E B d p O - value A E B d p S) =
      (value A E B d p O - value A E B d p S) -
        (value A E B d p O - value A E B d p S) / (k : ℝ) := by ring
  rw [he]
  linarith

/-- Iterating actual largest-marginal steps gives the finite greedy guarantee
against every alternative of size at most k. The supplied trace fixes all ties
and permits repeated zero-marginal steps only if they satisfy the same maximum
condition. Taking n = k gives the usual cardinality-budget approximation. -/
theorem greedy_iteration {O : Finset J} (hO : O ⊆ U) (k : ℕ) (hk : 0 < k)
    (hc : O.card ≤ k) (path : ℕ → Finset J) (h0 : path 0 = ∅) (n : ℕ)
    (hsub : ∀ m ≤ n, path m ⊆ U)
    (hstep : ∀ m < n, ∃ q ∈ U, path (m + 1) = insert q (path m) ∧
      ∀ j ∈ U, j ∉ path m →
        value A E B d p (insert j (path m)) - value A E B d p (path m) ≤
          value A E B d p (insert q (path m)) - value A E B d p (path m)) :
    value A E B d p O - value A E B d p (path n) ≤
      (1 - 1 / (k : ℝ)) ^ n * value A E B d p O := by
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfactor : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hkr).mpr (by simpa using hk1))
  induction n with
  | zero => simp [h0, value_empty]
  | succ n ih =>
    have hi := ih (fun m hm => hsub m (by omega)) (fun m hm => hstep m (by omega))
    obtain ⟨q, hq, hnext, hmax⟩ := hstep n (by omega)
    rw [hnext]
    calc
      _ ≤ (1 - 1 / (k : ℝ)) * (value A E B d p O - value A E B d p (path n)) :=
        greedy_step A E B d p h hp hb hd hprice (hsub n (by omega)) hO hq k hk hc hmax
      _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ n * value A E B d p O) :=
        mul_le_mul_of_nonneg_left hi hfactor
      _ = _ := by rw [pow_succ]; ring

end Bound

/-! ## Concrete competing retrofit portfolios -/

namespace Competing

/-- A two-link serial supply chain and one independent direct supplier. -/
def chain (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 2 then b
    else if i = 0 ∧ j = 3 then c else 0

/-- Only the first sector consumes the priced primary resource. Final
orders for the two finished products are each one unit. -/
def cost (a b c : ℝ) : ℝ :=
  ((1 - chain a b c)⁻¹ *ᵥ (fun i => if i = 2 ∨ i = 3 then 1 else 0)) 0

/-- The exact primary resource bill includes both paths. -/
theorem cost_eq (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    cost a b c = a * b + c := by
  have hn : ∀ i j, 0 ≤ chain a b c i j := by
    intro i j
    simp only [chain, Matrix.of_apply]
    split_ifs <;> first | exact ha | exact hb | exact hc | exact le_rfl
  have hp : Productive (chain a b c) := by
    refine ⟨fun i => if i = 0 then a * (b + 1) + c + 1 else
      if i = 1 then b + 1 else 1, ?_, ?_⟩
    · intro i
      have h := mul_nonneg ha (add_nonneg hb zero_le_one)
      fin_cases i <;> norm_num <;> linarith
    · intro i
      fin_cases i <;> norm_num [chain, mulVec, dotProduct, Fin.sum_univ_succ]
  let x : Fin 4 → ℝ := fun i => if i = 0 then a * b + c else if i = 1 then b else 1
  have hx := (output_iff hn hp x (fun i => if i = 2 ∨ i = 3 then 1 else 0)).mp (by
    funext i
    fin_cases i <;> norm_num [x, chain, mulVec, dotProduct, Fin.sum_univ_succ])
  exact congrFun hx.symm 0

/-- Ranking standalone retrofits selects both serial links, with nominal
savings 2 but actual savings 1. Combining either serial retrofit with
the independent half-unit retrofit saves all 3/2 units. -/
theorem competing_retrofits :
    cost 1 1 (1/2) - cost 0 1 (1/2) = 1 ∧
    cost 1 1 (1/2) - cost 1 0 (1/2) = 1 ∧
    cost 1 1 (1/2) - cost 1 1 0 = 1/2 ∧
    cost 1 1 (1/2) - cost 0 0 (1/2) = 1 ∧
    cost 1 1 (1/2) - cost 0 1 0 = 3/2 := by
  norm_num [cost_eq]

end Competing

end MathEconLibExamples.Leontief.InnovationPortfolio
