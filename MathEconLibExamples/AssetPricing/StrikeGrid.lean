/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Algebra.BigOperators.Fin
import MathEconLib.ForMathlib.Order.WeightedShortfall
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact call-price inversion on a finite strike grid

The terminal price is supported on the entire supplied grid (some masses may
be zero). Quotes are normalized expectations, not discounted present values.
Adjacent call secants are survival probabilities. Differences recover every
state mass, including the two endpoint masses. The terminal call is zero;
secants lie in [0,1] and decrease. These conditions are both necessary and
sufficient for a unique native finite law on the specified grid.

This is the finite-state version of strike differentiation, not a continuous
density theorem or a claim about strict positivity of state prices.
See Breeden and Litzenberger (1978), DOI 10.1086/296025, and Davis and Hobson
(2007), DOI 10.1111/j.1467-9965.2007.00291.x, formulas (3.1)-(3.2).
-/

namespace MathEconLibExamples.AssetPricing.StrikeGrid

open MathEconLib.Probability FinDist
open BigOperators

@[expose] public noncomputable section

/-- The finite initial segment of a strike schedule is strictly increasing
and starts at zero. Values after the final strike are immaterial. -/
def Grid (n : ℕ) (K : ℕ → ℝ) : Prop :=
  K 0 = 0 ∧ ∀ i j : ℕ, i < j → j ≤ n → K i < K j

/-- A normalized European call on the specified terminal support. -/
def call (K : ℕ → ℝ) {n : ℕ} (p : FinDist (Fin (n + 1))) (i : ℕ) : ℝ :=
  p.expect (fun j ↦ max 0 (K j.val - K i))

/-- Survival mass including the state at index i. -/
def tail {n : ℕ} (p : FinDist (Fin (n + 1))) (i : ℕ) : ℝ :=
  ∑ j, if i ≤ j.val then p.pmf j else 0

/-- Negative slope between consecutive strikes. -/
def secant (K c : ℕ → ℝ) (i : ℕ) : ℝ :=
  (c i - c (i + 1)) / (K (i + 1) - K i)

/-- Exact grid quote conditions. Bounds at every slope plus adjacent
monotonicity are equivalent to the endpoint bounds and ordered slopes. -/
def Admissible (n : ℕ) (K c : ℕ → ℝ) : Prop :=
  c n = 0 ∧ (∀ i < n, 0 ≤ secant K c i ∧ secant K c i ≤ 1) ∧
    ∀ i, i + 1 < n → secant K c (i + 1) ≤ secant K c i

/-- A weak comparison follows from strict order on distinct indices. -/
theorem grid_le {n : ℕ} {K : ℕ → ℝ} (hK : Grid n K) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : K i ≤ K j := by
  rcases lt_or_eq_of_le hij with h | h
  · exact (hK.2 i j h hj).le
  · rw [h]

/-- The terminal strike is at least every terminal state. -/
theorem call_last {n : ℕ} {K : ℕ → ℝ} (hK : Grid n K)
    (p : FinDist (Fin (n + 1))) : call K p n = 0 := by
  unfold call
  have h : (fun j : Fin (n + 1) ↦ max 0 (K j.val - K n)) = fun _ ↦ 0 := by
    funext j
    exact max_eq_left (sub_nonpos.mpr (grid_le hK (Nat.le_of_lt_succ j.isLt) le_rfl))
  rw [h, expect_const]

/-- All survival mass is included at index zero. -/
theorem tail_zero {n : ℕ} (p : FinDist (Fin (n + 1))) : tail p 0 = 1 := by
  simp [tail]

/-- Beyond the grid there is no survival mass. -/
theorem tail_after {n : ℕ} (p : FinDist (Fin (n + 1))) : tail p (n + 1) = 0 := by
  unfold tail
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (not_le.mpr j.isLt)

/-- Survival probabilities lie between zero and one. -/
theorem tail_bounds {n : ℕ} (p : FinDist (Fin (n + 1))) (i : ℕ) :
    0 ≤ tail p i ∧ tail p i ≤ 1 := by
  unfold tail
  constructor
  · apply Finset.sum_nonneg
    intro j _
    split
    · exact p.nonneg j
    · exact le_rfl
  · rw [← p.sum_one]
    apply Finset.sum_le_sum
    intro j _
    split
    · exact le_rfl
    · exact p.nonneg j

/-- Increasing a tail threshold cannot increase its mass. -/
theorem tail_antitone {n : ℕ} (p : FinDist (Fin (n + 1))) :
    Antitone (tail p) := by
  intro i k hik
  unfold tail
  apply Finset.sum_le_sum
  intro j _
  by_cases hk : k ≤ j.val
  · rw [ite_eq_left hk, ite_eq_left (hik.trans hk)]
  · rw [ite_eq_right hk]
    split
    · exact p.nonneg j
    · exact le_rfl

/-- Consecutive survival masses differ by exactly the intervening atom. -/
theorem tail_step {n : ℕ} (p : FinDist (Fin (n + 1))) (i : Fin (n + 1)) :
    tail p i.val - tail p (i.val + 1) = p.pmf i := by
  unfold tail
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin (n + 1), if j = i then p.pmf j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp
      · have hne : j.val ≠ i.val := fun e ↦ h (Fin.ext e)
        by_cases hlt : j.val < i.val
        · have hn : ¬ i.val + 1 ≤ j.val := by omega
          simp [h, not_le.mpr hlt, hn]
        · have hh : i.val + 1 ≤ j.val := by omega
          simp [h, hh, show i.val ≤ j.val by omega]
    _ = _ := by simp

/-- A call-price drop equals the strike gap times the survival mass.
The identity holds for arbitrary uneven grids. -/
theorem call_drop {n : ℕ} {K : ℕ → ℝ} (hK : Grid n K)
    (p : FinDist (Fin (n + 1))) {i : ℕ} (hi : i < n) :
    call K p i - call K p (i + 1) =
      (K (i + 1) - K i) * tail p (i + 1) := by
  have upper (j : Fin (n + 1)) : K (i + 1) ≤ K j.val ↔ i + 1 ≤ j.val := by
    refine ⟨fun h ↦ le_of_not_gt fun hj ↦ ?_, fun h ↦ grid_le hK h (by omega)⟩
    exact (hK.2 _ _ hj hi).not_ge h
  have exactDrop := (MathEconLib.WeightedShortfall.loss_sub_eq_iff p.pmf
    (fun j ↦ K j.val) p.nonneg (hK.2 i (i + 1) (by omega) hi).le).2
    (fun j _ hj ↦ (upper j).2 (by
      by_contra! h
      exact hj.not_ge (grid_le hK (by omega) hi.le)))
  rw [mul_comm]
  simpa only [MathEconLib.WeightedShortfall.loss, call, expect_eq_sum, smul_eq_mul, max_comm,
    Finset.sum_filter, upper, tail] using exactDrop

/-- Observed consecutive call secants exactly equal the law's survival masses. -/
theorem secant_of_quotes {n : ℕ} {K c : ℕ → ℝ} (hK : Grid n K)
    {p : FinDist (Fin (n + 1))} (hquotes : ∀ i ≤ n, call K p i = c i)
    {i : ℕ} (hi : i < n) : secant K c i = tail p (i + 1) := by
  unfold secant
  rw [← hquotes i hi.le, ← hquotes (i + 1) (by omega), call_drop hK p hi]
  have hgap : K i < K (i + 1) := hK.2 _ _ (by omega) (by omega)
  apply (div_eq_iff (ne_of_gt (sub_pos.mpr hgap))).2
  ring

/-- Necessity of every grid quote condition. -/
theorem admissible_of_quotes {n : ℕ} {K c : ℕ → ℝ} (hK : Grid n K)
    {p : FinDist (Fin (n + 1))} (hquotes : ∀ i ≤ n, call K p i = c i) :
    Admissible n K c := by
  refine ⟨(hquotes n le_rfl).symm.trans (call_last hK p), ?_, ?_⟩
  · intro i hi
    rw [secant_of_quotes hK hquotes hi]
    exact tail_bounds p _
  · intro i hi
    rw [secant_of_quotes hK hquotes hi, secant_of_quotes hK hquotes (by omega : i < n)]
    exact tail_antitone p (by omega)

/-- The proposed survival curve has one at zero, observed slopes in the
interior, and zero immediately after the last state. -/
def proposedTail (n : ℕ) (K c : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if i ≤ n then secant K c (i - 1) else 0

/-- Left endpoint of the proposed survival curve. -/
theorem proposed_zero (n : ℕ) (K c : ℕ → ℝ) : proposedTail n K c 0 = 1 := by
  simp [proposedTail]

/-- Right endpoint of the proposed survival curve. -/
theorem proposed_after (n : ℕ) (K c : ℕ → ℝ) : proposedTail n K c (n + 1) = 0 := by
  simp [proposedTail]

/-- Adjacent call slopes fill the interior survival entries. -/
theorem proposed_succ {n : ℕ} {K c : ℕ → ℝ} {i : ℕ} (hi : i < n) :
    proposedTail n K c (i + 1) = secant K c i := by
  simp [proposedTail, Nat.succ_le_iff.mpr hi]

/-- Admissible quotes make every reconstructed atom nonnegative. -/
theorem proposed_decreasing {n : ℕ} {K c : ℕ → ℝ} (ha : Admissible n K c)
    {i : ℕ} (hi : i ≤ n) : proposedTail n K c (i + 1) ≤ proposedTail n K c i := by
  cases i with
  | zero =>
      rw [proposed_zero]
      by_cases hn : n = 0
      · subst n
        rw [proposed_after]
        norm_num
      · rw [proposed_succ (Nat.pos_of_ne_zero hn)]
        exact (ha.2.1 0 (Nat.pos_of_ne_zero hn)).2
  | succ i =>
      have hprev : i < n := by omega
      rw [proposed_succ hprev]
      by_cases h : i + 1 < n
      · rw [proposed_succ h]
        exact ha.2.2 i h
      · have he : i + 1 = n := by omega
        rw [he, proposed_after]
        exact (ha.2.1 i hprev).1

/-- Differences of consecutive survival entries give the native finite law. -/
def lawOfQuotes (n : ℕ) (K c : ℕ → ℝ) (ha : Admissible n K c) :
    FinDist (Fin (n + 1)) :=
  ⟨fun i ↦ proposedTail n K c i.val - proposedTail n K c (i.val + 1), by
    constructor
    · intro i
      exact sub_nonneg.mpr (proposed_decreasing ha (Nat.le_of_lt_succ i.isLt))
    · change (∑ i : Fin (n + 1),
          (proposedTail n K c i.val - proposedTail n K c (i.val + 1))) = 1
      rw [← Finset.sum_range (fun i ↦ proposedTail n K c i - proposedTail n K c (i + 1))]
      rw [Finset.sum_range_sub', proposed_zero, proposed_after, sub_zero]⟩

/-- The reconstructed masses are exactly the adjacent survival differences. -/
theorem reconstructed_pmf {n : ℕ} {K c : ℕ → ℝ} (ha : Admissible n K c)
    (i : Fin (n + 1)) :
    (lawOfQuotes n K c ha).pmf i =
      proposedTail n K c i.val - proposedTail n K c (i.val + 1) := rfl

/-- The first mass is one minus the first adjacent call secant. -/
theorem reconstructed_first {n : ℕ} {K c : ℕ → ℝ} (ha : Admissible n K c)
    (hn : 0 < n) :
    (lawOfQuotes n K c ha).pmf 0 = 1 - secant K c 0 := by
  rw [reconstructed_pmf]
  change proposedTail n K c 0 - proposedTail n K c (0 + 1) = _
  rw [proposed_zero, proposed_succ hn]

/-- Each strictly interior mass is the difference of adjacent secants. -/
theorem reconstructed_interior {n : ℕ} {K c : ℕ → ℝ} (ha : Admissible n K c)
    (i : Fin (n + 1)) (hi₀ : 0 < i.val) (hi : i.val < n) :
    (lawOfQuotes n K c ha).pmf i = secant K c (i.val - 1) - secant K c i.val := by
  have hleft : proposedTail n K c i.val = secant K c (i.val - 1) := by
    calc
      _ = proposedTail n K c ((i.val - 1) + 1) := by
        exact congrArg (proposedTail n K c) (by omega)
      _ = _ := proposed_succ (by omega)
  rw [reconstructed_pmf, hleft, proposed_succ hi]

/-- The last mass is the last adjacent call secant. -/
theorem reconstructed_last {n : ℕ} {K c : ℕ → ℝ} (ha : Admissible n K c)
    (hn : 0 < n) :
    (lawOfQuotes n K c ha).pmf (Fin.last n) = secant K c (n - 1) := by
  have hleft : proposedTail n K c n = secant K c (n - 1) := by
    calc
      _ = proposedTail n K c ((n - 1) + 1) := by
        congr 1
        omega
      _ = _ := proposed_succ (by omega)
  rw [reconstructed_pmf]
  change proposedTail n K c n - proposedTail n K c (n + 1) = _
  rw [hleft, proposed_after, sub_zero]

/-- The reconstructed probability law realizes every survival entry. -/
theorem reconstructed_tail {n : ℕ} {K c : ℕ → ℝ} (ha : Admissible n K c) :
    ∀ i ≤ n + 1, tail (lawOfQuotes n K c ha) i = proposedTail n K c i := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [tail_zero, proposed_zero]
  | succ i ih =>
      intro hi
      let j : Fin (n + 1) := ⟨i, by omega⟩
      have h := tail_step (lawOfQuotes n K c ha) j
      rw [reconstructed_pmf] at h
      change tail (lawOfQuotes n K c ha) i - tail (lawOfQuotes n K c ha) (i + 1) =
        proposedTail n K c i - proposedTail n K c (i + 1) at h
      linarith [ih (by omega)]

/-- The reconstructed law reproduces every quoted call, on an arbitrary
strictly increasing grid including a grid consisting of one point. -/
theorem lawOfQuotes_reproduces {n : ℕ} {K c : ℕ → ℝ} (hK : Grid n K)
    (ha : Admissible n K c) : ∀ i ≤ n, call K (lawOfQuotes n K c ha) i = c i := by
  let p := lawOfQuotes n K c ha
  have hdiff (i : ℕ) (hi : i < n) : call K p i - call K p (i + 1) = c i - c (i + 1) := by
    rw [call_drop hK p hi, reconstructed_tail ha (i + 1) (by omega), proposed_succ hi]
    unfold secant
    have hgap : K i < K (i + 1) := hK.2 _ _ (by omega) (by omega)
    rw [mul_comm (K (i + 1) - K i), div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hgap))]
  have hshift : ∀ i ≤ n, call K p i - c i = call K p 0 - c 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        linarith [hdiff i (by omega), ih (by omega)]
  have hz := hshift n le_rfl
  rw [call_last hK p, ha.1] at hz
  intro i hi
  have h := hshift i hi
  change call K p i = c i
  linarith

/-- Equal complete grid quotes imply equality of every finite state mass,
including null states. -/
theorem quotes_unique {n : ℕ} {K c : ℕ → ℝ} (hK : Grid n K)
    {p q : FinDist (Fin (n + 1))}
    (hp : ∀ i ≤ n, call K p i = c i) (hq : ∀ i ≤ n, call K q i = c i) :
    p = q := by
  have ht (i : ℕ) (hi : i ≤ n + 1) : tail p i = tail q i := by
    cases i with
    | zero => rw [tail_zero, tail_zero]
    | succ i =>
        by_cases h : i < n
        · rw [← secant_of_quotes hK hp h, ← secant_of_quotes hK hq h]
        · have he : i = n := by omega
          rw [he, tail_after, tail_after]
  apply FinDist.ext
  intro j
  have h₁ := tail_step p j
  have h₂ := tail_step q j
  rw [ht j.val (by omega), ht (j.val + 1) (by omega)] at h₁
  linarith

/-- Exact necessary and sufficient condition for a unique normalized
terminal probability law supported on the supplied grid. -/
theorem admissible_iff_existsUnique {n : ℕ} {K c : ℕ → ℝ} (hK : Grid n K) :
    Admissible n K c ↔ ∃! p : FinDist (Fin (n + 1)), ∀ i ≤ n, call K p i = c i := by
  constructor
  · intro ha
    refine ⟨lawOfQuotes n K c ha, lawOfQuotes_reproduces hK ha, ?_⟩
    intro q hq
    exact quotes_unique hK hq (lawOfQuotes_reproduces hK ha)
  · rintro ⟨p, hp, _⟩
    exact admissible_of_quotes hK hp

/-- The unit-spaced grid used only for the worked incompatibility example. -/
def exampleGrid : ℕ → ℝ := fun i ↦ i

/-- Nonnegative decreasing quotes with a failed joint butterfly condition. -/
def exampleQuotes (i : ℕ) : ℝ :=
  if i = 0 then 3 / 2 else if i = 1 then 3 / 5 else if i = 2 then 1 / 2 else 0

/-- The four-point worked grid satisfies the required strict order. -/
private theorem example_grid_valid : Grid 3 exampleGrid := by
  refine ⟨by norm_num [exampleGrid], ?_⟩
  intro i j hij _
  change (i : ℝ) < (j : ℝ)
  exact_mod_cast hij

/-- A normalized law matching the first nonzero strike quote. -/
private def individualA : FinDist (Fin 4) :=
  ⟨![1 / 10, 3 / 10, 3 / 5, 0], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

/-- A normalized law matching the second nonzero strike quote. -/
private def individualB : FinDist (Fin 4) :=
  ⟨![1 / 2, 0, 0, 1 / 2], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]⟩

/-- Explicit expectation formula for the first worked law. -/
private theorem individualA_call (i : ℕ) :
    call exampleGrid individualA i =
      ∑ j : Fin 4, (![1 / 10, 3 / 10, 3 / 5, 0] : Fin 4 → ℝ) j *
        max 0 ((j.val : ℝ) - (i : ℝ)) := by
  rfl

/-- Explicit expectation formula for the second worked law. -/
private theorem individualB_call (i : ℕ) :
    call exampleGrid individualB i =
      ∑ j : Fin 4, (![1 / 2, 0, 0, 1 / 2] : Fin 4 → ℝ) j *
        max 0 ((j.val : ℝ) - (i : ℝ)) := by
  simp only [call, expect_eq_sum, smul_eq_mul]
  rfl

/-- Every separate quote has a matching law with the same zero-strike quote
(mean 3/2), despite failure of joint replication. -/
theorem separate_quotes_feasible :
    ∀ i ≤ 3, ∃ p : FinDist (Fin 4),
      call exampleGrid p 0 = 3 / 2 ∧ call exampleGrid p i = exampleQuotes i := by
  intro i hi
  interval_cases i
  · exact ⟨individualA, by norm_num [individualA_call, Fin.sum_univ_succ, max_def],
      by norm_num [individualA_call, exampleQuotes, Fin.sum_univ_succ, max_def]⟩
  · exact ⟨individualA, by norm_num [individualA_call, Fin.sum_univ_succ, max_def],
      by norm_num [individualA_call, exampleQuotes, Fin.sum_univ_succ, max_def]⟩
  · exact ⟨individualB, by norm_num [individualB_call, Fin.sum_univ_succ, max_def],
      by norm_num [individualB_call, exampleQuotes, Fin.sum_univ_succ, max_def]⟩
  · exact ⟨individualB, by norm_num [individualB_call, Fin.sum_univ_succ, max_def],
      by norm_num [individualB_call, exampleQuotes, Fin.sum_univ_succ, max_def]⟩

/-- The worked quote grid passes nonnegativity and monotone-price checks. -/
theorem example_quotes_monotone :
    (∀ i ≤ 3, 0 ≤ exampleQuotes i) ∧ ∀ i < 3, exampleQuotes (i + 1) ≤ exampleQuotes i := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [exampleQuotes]
  · intro i hi
    interval_cases i <;> norm_num [exampleQuotes]

/-- The same grid fails joint feasibility: slopes at 1 and 2 are 1/10 and 1/2. -/
theorem example_quotes_not_joint :
    ¬ ∃ p : FinDist (Fin 4), ∀ i ≤ 3, call exampleGrid p i = exampleQuotes i := by
  rintro ⟨p, hp⟩
  have h := (admissible_of_quotes example_grid_valid hp).2.2 1 (by norm_num)
  norm_num [secant, exampleGrid, exampleQuotes] at h

end

end MathEconLibExamples.AssetPricing.StrikeGrid
