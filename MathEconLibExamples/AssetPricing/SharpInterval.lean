/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.IntervalRounding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The factor two is best possible when states can share a terminal price

Two equally priced states have small positive mass each. A state report can send
them to opposite endpoints. Any interval report must keep them together.
This argument does not establish sharpness for injective price maps.
-/
@[expose] public noncomputable section
namespace MathEconLib.Examples.CompressedCall.Sharp
open MathEconLib.Probability Finset

/-- The two middle states both settle at one. -/
def price (i : Fin 4) : ℝ := if i = 0 then 0 else if i = 3 then 2 else 1

/-- Split the middle atom across the two labels. -/
def divide (i : Fin 4) := decide (2 ≤ i)

variable {δ : ℝ}

/-- Each middle state has mass δ/4. -/
def prior (h : δ ∈ Set.Ioo (0 : ℝ) 1) : FinDist (Fin 4) :=
  ⟨fun i => if i = 0 ∨ i = 3 then 1/2 - δ/4 else δ/4,
    by
      intro i
      dsimp only
      split <;> linarith [h.1, h.2],
    by norm_num [Fin.sum_univ_four]⟩

set_option maxHeartbeats 2000000 in
-- Resolve the payoff signs and normalize the resulting polynomial inequalities.
theorem split_bound (h : δ ∈ Set.Ioo (0 : ℝ) 1) (K : ℝ) :
    call price (prior h) K - compressed price divide (prior h) K ≤ δ/4 := by
  simp only [call, compressed, FinDist.expect, FinDist.pmf, prior, smul_eq_mul]
  norm_num [price, divide, Fin.sum_univ_four, Fintype.univ_bool, sum_filter]
  have hp := h.1
  have hq := h.2
  simp only [max_def]
  split_ifs <;> nlinarith

set_option maxHeartbeats 4000000 in
-- The binary cases each contain several positive parts at the two test strikes.
theorem lump_bound (h : δ ∈ Set.Ioo (0 : ℝ) 1) (r : Fin 4 → Bool) (hr : IntervalReport price r) :
    ∃ K, 2 * (1 - δ) * (δ/4) ≤ call price (prior h) K - compressed price r (prior h) K := by
  have tie : r 1 = r 2 := hr 1 2 1 (by norm_num [price]) (by norm_num [price]) rfl
  have h0 := h.1
  have h1 := h.2
  have h2 := sq_nonneg δ
  have h3 : δ * δ ≤ δ := by nlinarith
  by_cases left : r 0 = r 1
  · refine ⟨δ, ?_⟩
    simp only [call, compressed, FinDist.expect, FinDist.pmf, prior, smul_eq_mul]
    norm_num [price, Fin.sum_univ_four, Fintype.univ_bool, sum_filter, left, ← tie]
    cases a : r 1 <;> cases b : r 3 <;> simp only [max_def] <;>
      split_ifs <;> first | contradiction | linarith
  have right : r 3 = r 1 := by
    have ne : r 0 ≠ r 3 := fun e => left (hr 0 1 3 (by norm_num [price]) (by norm_num [price]) e)
    cases a : r 0 <;> cases b : r 1 <;> cases c : r 3 <;> simp_all
  refine ⟨2 - δ, ?_⟩
  simp only [call, compressed, FinDist.expect, FinDist.pmf, prior, smul_eq_mul]
  norm_num [price, Fin.sum_univ_four, Fintype.univ_bool, sum_filter, right, ← tie]
  cases a : r 0 <;> cases b : r 1 <;> simp only [max_def] <;>
      split_ifs <;> first | contradiction | linarith

/-- The denominator in the approximation ratio stays strictly positive.
Every feasible uniform error bound is at least half the interval obstruction. -/
theorem positive_floor (h : δ ∈ Set.Ioo (0 : ℝ) 1) (r : Fin 4 → Bool) {ε : ℝ}
    (he : ∀ K, call price (prior h) K - compressed price r (prior h) K ≤ ε) :
    0 < (1 - δ) * (δ/4) ∧ (1 - δ) * (δ/4) ≤ ε := by
  obtain ⟨q, hq, hε⟩ := interval_two price r (prior h) he
  obtain ⟨K, hk⟩ := lump_bound h q hq
  exact ⟨mul_pos (sub_pos.mpr h.2) (div_pos h.1 (by norm_num)), by linarith [hε K]⟩

/-- No constant below two can replace two in interval_two. -/
theorem sharp (C : ℝ) (hc : C < 2) :
    ∃ (p : FinDist (Fin 4)) (ε : ℝ), 0 < ε ∧
      (∀ K, call price p K - compressed price divide p K ≤ ε) ∧
      ∀ q : Fin 4 → Bool, IntervalReport price q →
        ∃ K, C * ε < call price p K - compressed price q p K := by
  let t := min (1/2 : ℝ) ((2-C)/4)
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_min (by norm_num) (by linarith), (min_le_left _ _).trans_lt (by norm_num)⟩
  refine ⟨prior ht, t/4, by linarith [ht.1], split_bound ht, fun q hq => ?_⟩
  obtain ⟨K, hk⟩ := lump_bound ht q hq
  have e : C < 2 * (1-t) := by
    have : t ≤ (2-C)/4 := min_le_right _ _
    linarith
  exact ⟨K, (mul_lt_mul_of_pos_right e (by linarith [ht.1])).trans_le hk⟩


/-- The least universal multiplicative guarantee is exactly two. Already
four states and two labels force the lower bound. -/
theorem least_factor :
    IsLeast {C : ℝ | ∀ {S B : Type} [Fintype S] [Fintype B] [DecidableEq B]
      (x : S → ℝ) (r : S → B) (p : FinDist S) (ε : ℝ),
      (∀ K, call x p K - compressed x r p K ≤ ε) →
        ∃ q : S → B, IntervalReport x q ∧
          ∀ K, call x p K - compressed x q p K ≤ C * ε} 2 := by
  constructor
  · intro S B _ _ _ x r p ε hε
    exact interval_two x r p hε
  · intro C good
    by_contra! hc
    obtain ⟨p, ε, -, hε, bad⟩ := sharp C hc
    obtain ⟨q, hq, bound⟩ := good price divide p ε hε
    obtain ⟨K, hk⟩ := bad q hq
    exact hk.not_ge (bound K)


/-! ## Strictly ordered prices

The sharp family above uses ties. The following separate lower bound survives
when every price is different. Two strikes near the endpoints suffice.
-/
namespace Distinct

/-- Strictly increasing terminal prices. -/
def x (i : Fin 4) : ℝ := if i = 0 then 0 else if i = 1 then 1300 else if i = 2 then 1301 else 2101

theorem ordered : StrictMono x := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [x] at *

/-- Large endpoint masses and two relatively rare middle states. -/
def law : FinDist (Fin 4) :=
  ⟨fun i => (if i = 1 then 13 else if i = 2 then 8 else 1000000) / 2000021,
    by intro i; dsimp only; split_ifs <;> norm_num,
    by norm_num [Fin.sum_univ_four]⟩

/-- Pair the first price with the third and the second with the fourth. -/
def alternate (i : Fin 4) := decide (i = 1 ∨ i = 3)

set_option maxHeartbeats 2000000 in
-- Resolve the finitely many signs of the four payoffs and two net values.
theorem upper (K : ℝ) :
    call x law K - compressed x alternate law K ≤ 10413 / 2000021 := by
  simp only [call, compressed, FinDist.expect, FinDist.pmf, law, smul_eq_mul]
  norm_num [x, alternate, Fin.sum_univ_four, Fintype.univ_bool, sum_filter]
  simp only [max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 2000000 in
-- Simplify two exact rational strikes for each binary assignment.
/-- A contiguous report must incur a large error at one of two test strikes. -/
theorem lower (r : Fin 4 → Bool) (hr : IntervalReport x r) :
    ∃ K, 16812 / 2000021 ≤ call x law K - compressed x r law K := by
  have h : r 0 = r 2 → r 0 = r 1 := hr 0 1 2 (by norm_num [x]) (by norm_num [x])
  suffices
      16812 / 2000021 ≤ call x law (17/1000) - compressed x r law (17/1000) ∨
      16812 / 2000021 ≤ call x law (2101 - 17/1000) - compressed x r law (2101 - 17/1000) by
    exact this.elim (fun e => ⟨_, e⟩) (fun e => ⟨_, e⟩)
  simp only [call, compressed, FinDist.expect, FinDist.pmf, law, smul_eq_mul]
  norm_num [x, Fin.sum_univ_four, Fintype.univ_bool, sum_filter, max_def]
  cases a : r 0 <;> cases b : r 1 <;> cases c : r 2 <;> cases d : r 3 <;>
    norm_num [max_def] <;> simp_all

/-- More than 61 percent excess even with distinct prices. -/
theorem penalty (r : Fin 4 → Bool) (hr : IntervalReport x r) :
    ∃ K, ∀ L, 161/100 * (call x law L - compressed x alternate law L) <
      call x law K - compressed x r law K := by
  obtain ⟨K, hk⟩ := lower r hr
  exact ⟨K, fun L => by linarith [upper L]⟩

end Distinct

end MathEconLib.Examples.CompressedCall.Sharp
