/-
Copyright (c) 2027 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
import Mathlib.Tactic

/-!
# Stress-run reserve ambiguity as finite-horizon Bellman feasibility

A fixed number of stress periods and positive stress episodes does not
identify the peak liquidity drawdown when each episode has a full reset.
A cap of M stress units is feasible for r episodes and n stress periods
exactly when r ≤ n ≤ r*M. Requiring the first episode to attain M
characterizes the entire possible peak spectrum.

This is a finite-horizon deterministic feasibility problem: the state records
remaining periods, with an explicit failed state; an action chooses a positive
episode length at most M. Terminal reward is one for zero remaining stress.
Use the native finite-menu Bellman operator at unit discount (no infinite
horizon contraction claim). From initial n only n+2 states are reachable.

Inspired by Keske, Steffen and Parsons, MIT CEEPR WP 2026-03,
<https://ceepr.mit.edu/wp-content/uploads/2026/02/MIT-CEEPR-WP-2026-03.pdf>,
and the EnergyLib drought-run development at
<https://github.com/Svyable/EnergyLib/commit/da7a26c193f403bd31aec1ac3cd1fab1b7d66a3f>.
This is a synthetic model, not a reproduction of the paper's data.
-/

@[expose] public section
namespace MathEconLibExamples.StressRunReserve

open MathEconLib.DynamicProgramming

/-- Native deterministic decision model. An overdraw enters the failed state. -/
def model (M : ℕ) (hM : 0 < M) : FiniteDecisionProblem (Option ℕ) ℕ where
  feasible := fun _ => Finset.Icc 1 M
  feasible_nonempty := fun _ => ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩⟩
  reward := fun _ _ => 0
  transition := fun s k =>
    s.bind fun n => if k ≤ n then some (n - k) else none

/-- An arithmetic certificate for exactly r remaining positive episodes. -/
def possible (M r : ℕ) : Option ℕ → Prop
  | none => False
  | some n => r ≤ n ∧ n ≤ r * M

/-- Exact finite-horizon terminal-feasibility value, with unit discount. -/
noncomputable def value (M : ℕ) (hM : 0 < M) : ℕ → Option ℕ → ℝ
  | 0 => fun s => if s = some 0 then 1 else 0
  | r + 1 => (model M hM).bellman 1 (value M hM r)

/-- The native transition admits a feasible continuation exactly for the
arithmetic interval. -/
theorem possible_step (M : ℕ) (hM : 0 < M) (r : ℕ) (s : Option ℕ) :
    possible M (r + 1) s ↔
      ∃ k ∈ (model M hM).feasible s,
        possible M r ((model M hM).transition s k) := by
  cases s with
  | none => simp [possible, model]
  | some n =>
    change (r + 1 ≤ n ∧ n ≤ (r + 1) * M) ↔
      ∃ k ∈ Finset.Icc 1 M,
        possible M r (if k ≤ n then some (n - k) else none)
    constructor
    · rintro ⟨hl, hu⟩
      let k := min M (n - r)
      have hkM : k ≤ M := min_le_left _ _
      have hkn : k ≤ n - r := min_le_right _ _
      have hk : 1 ≤ k := by
        dsimp [k]
        omega
      have hkN : k ≤ n := by omega
      have hr : r ≤ n-k := by omega
      have hupper : n-k ≤ r*M := by
        rw [Nat.add_mul, Nat.one_mul] at hu
        rcases le_total M (n-r) with h | h
        · have e : k = M := min_eq_left h
          omega
        · have e : k = n-r := min_eq_right h
          have hmul : r ≤ r*M := by
            simpa using Nat.mul_le_mul_left r (show 1 ≤ M by omega)
          omega
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk,hkM⟩, by simp [hkN, possible, hr, hupper]⟩
    · rintro ⟨k, hk, h⟩
      have hk' := Finset.mem_Icc.mp hk
      by_cases hkn : k ≤ n
      · simp only [hkn, ite_true, possible] at h
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp [hkn, possible] at h

/-- The native Bellman recursion is exactly the indicator of the arithmetic
feasibility certificate; neither a relaxed nor heuristic value. -/
theorem value_eq (M : ℕ) (hM : 0 < M) (r : ℕ) (s : Option ℕ) :
    value M hM r s = @ite ℝ (possible M r s) (Classical.propDecidable _) 1 0 := by
  classical
  induction r generalizing s with
  | zero =>
    cases s with
    | none => simp [value, possible]
    | some n => simp [value, possible]
  | succ r ih =>
    rw [value]
    by_cases hs : possible M (r+1) s
    · obtain ⟨k,hk,hgood⟩ := (possible_step M hM r s).mp hs
      simp only [hs, ite_true]
      have hobj : ∀ j : ℕ,
          (model M hM).objective 1 (value M hM r) s j =
            if possible M r ((model M hM).transition s j) then 1 else 0 := by
        intro j
        change 0 + (1 : ℝ) * value M hM r ((model M hM).transition s j) = _
        rw [zero_add, one_mul]
        exact ih _
      have hkval : (model M hM).objective 1 (value M hM r) s k = 1 := by
        rw [hobj]
        simp only [hgood, ite_true]
      rw [(model M hM).bellman_eq_of_isMax 1 _ s hk, hkval]
      intro j _
      rw [hobj, hkval]
      split <;> norm_num
    · simp only [hs, ite_false]
      obtain ⟨k,hk,hval⟩ := (model M hM).exists_bellman_eq 1 (value M hM r) s
      have hbad : ¬ possible M r ((model M hM).transition s k) :=
        fun h => hs ((possible_step M hM r s).mpr ⟨k,hk,h⟩)
      rw [hval]
      change 0 + (1 : ℝ) * value M hM r ((model M hM).transition s k) = 0
      rw [zero_add, one_mul, ih]
      simp [hbad]

/-- A positive integer cap is feasible exactly between the two total bounds. -/
theorem value_one_iff (M : ℕ) (hM : 0 < M) (r n : ℕ) :
    value M hM r (some n) = 1 ↔ r ≤ n ∧ n ≤ r*M := by
  rw [value_eq]
  constructor
  · intro h
    by_contra hn
    have hb : ¬ possible M r (some n) := hn
    simp [hb] at h
  · intro h
    have hb : possible M r (some n) := h
    simp [hb]

/-- An attained peak M is possible exactly when a first episode of that
length can be followed by r-1 capped positive episodes. Every peak of an
unordered episode family can be moved first without changing its count. -/
theorem attained_peak_iff (M : ℕ) (hM : 0 < M) (r n : ℕ) (hr : 0 < r) :
    (M ≤ n ∧ value M hM (r-1) (some (n-M)) = 1) ↔
      n ≤ r*M ∧ M + r ≤ n+1 := by
  rw [value_one_iff]
  have hmul : r*M = (r-1)*M + M := by
    calc
      _ = (r-1+1)*M := by congr 1; omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The worst possible peak over all positive episode lists is attained at
n-r+1; this is the exact robust integer liquidity cap in the full-reset model. -/
theorem maximal_peak (r n : ℕ) (hr : 0 < r) (hn : r ≤ n) :
    ∃ hM : 0 < n-r+1,
      (n-r+1 ≤ n ∧ value (n-r+1) hM (r-1) (some (n-(n-r+1))) = 1) ∧
        ∀ M : ℕ, (hM' : 0 < M) →
          M ≤ n ∧ value M hM' (r-1) (some (n-M)) = 1 → M ≤ n-r+1 := by
  refine ⟨by omega, ?_, ?_⟩
  · apply (attained_peak_iff _ _ r n hr).mpr
    have hmul : n-r ≤ r*(n-r) := by
      simpa using Nat.mul_le_mul_right (n-r) (show 1 ≤ r by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro M hM' h
    have hb := (attained_peak_iff M hM' r n hr).mp h
    omega

/-- The sharp minimax absolute prediction error when only the total number
of stress periods and positive episodes is reported. Here m is the certified
ceiling of n/r (expressed without division). The midpoint of the two
attainable endpoints is optimal among all real predictions. -/
theorem summary_only_minimax (r n m : ℕ) (hr : 0 < r) (hn : r ≤ n)
    (hm : 0 < m) (hl : r * (m - 1) < n) (hu : n ≤ r * m) :
    (∀ M : ℕ, (hM : 0 < M) →
      M ≤ n ∧ value M hM (r-1) (some (n-M)) = 1 →
      |((m:ℝ)+(↑(n-r+1):ℝ))/2 - M| ≤ ((↑(n-r+1):ℝ)-m)/2) ∧
    ∀ z e : ℝ,
      (∀ M : ℕ, (hM : 0 < M) →
        M ≤ n ∧ value M hM (r-1) (some (n-M)) = 1 → |z-M| ≤ e) →
      ((↑(n-r+1):ℝ)-m)/2 ≤ e := by
  obtain ⟨hhi, hhit, hmax⟩ := maximal_peak r n hr hn
  have hmin : ∀ M : ℕ, (hM : 0 < M) →
      M ≤ n ∧ value M hM (r-1) (some (n-M)) = 1 → m ≤ M := by
    intro M hM h
    have hb := (attained_peak_iff M hM r n hr).mp h
    by_contra hlt
    have hmul := Nat.mul_le_mul_left r (show M ≤ m-1 by omega)
    omega
  have hmhi : m ≤ n-r+1 := hmin _ hhi hhit
  have hmt : m ≤ n ∧ value m hm (r-1) (some (n-m)) = 1 :=
    (attained_peak_iff m hm r n hr).mpr ⟨hu, by omega⟩
  constructor
  · intro M hM h
    have ha : (m:ℝ) ≤ M := by exact_mod_cast hmin M hM h
    have hb : (M:ℝ) ≤ (↑(n-r+1):ℝ) := by exact_mod_cast hmax M hM h
    rw [abs_le]
    constructor <;> linarith
  · intro z e h
    have ha := (abs_le.mp (h m hm hmt)).2
    have hb := (abs_le.mp (h _ hhi hhit)).1
    linarith

/-- For two positive episodes totaling four stress periods, the least
possible integer reserve capacity is two units. -/
theorem best_two_episode_cap :
    value 2 (by decide) 2 (some 4) = 1 ∧ value 1 (by decide) 2 (some 4) = 0 := by
  constructor
  · exact (value_one_iff 2 (by decide) 2 4).mpr (by decide)
  · rw [value_eq]
    norm_num [possible]

/-- The adversarial peak in this same population is exactly three units:
three is attainable, and an attained peak above three is impossible. -/
theorem worst_two_episode_cap :
    (3 ≤ 4 ∧ value 3 (by decide) (2-1) (some (4-3)) = 1) ∧
      ∀ M : ℕ, (hM : 0 < M) →
        M ≤ 4 ∧ value M hM (2-1) (some (4-M)) = 1 → M ≤ 3 := by
  constructor
  · exact (attained_peak_iff 3 (by decide) 2 4 (by decide)).mpr (by decide)
  · intro M hM h
    have hb := (attained_peak_iff M hM 2 4 (by decide)).mp h
    omega

/-- Pair-count summary for two padded episodes. Each episode consists of
positive stress slots followed by positive reset slots. The four cyclic edge
counts are stress/stress, stress/reset, reset/stress, reset/reset. -/
def pairCounts (day : ℕ) (x y : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((x-1)+(y-1), 2, 2, (day-x-1)+(day-y-1))

/-- Two concrete histories have identical counts, yet their full-reset
liquidity requirements differ by one unit of per-period spending. -/
theorem same_pairs_different_reserve (spending : ℝ) (h : 0 < spending) :
    pairCounts 4 1 3 = pairCounts 4 2 2 ∧
      (max (1:ℝ) 3) * spending > (max (2:ℝ) 2) * spending := by
  constructor
  · decide
  · norm_num
    linarith

end MathEconLibExamples.StressRunReserve
