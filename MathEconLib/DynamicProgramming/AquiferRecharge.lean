/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Pigou
public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A reserve for one more acre

The state is full (true) or empty. Pumping (true) uses the reserve. A full reserve left
untouched earns a service flow and stays full. After pumping or while empty, the same
recharge lottery determines next period's state. An empty reserve earns zero.
The irrigation return is net of incremental external damage at fixed background pumping.
-/

@[expose] public noncomputable section

open MathEconLib.Probability MathEconLib.Competition NNReal

namespace MathEconLib.DynamicProgramming.AquiferRecharge

open StochasticBellman

/-- Service flow and net crop return are in the same per-period units. -/
def reservoir (row : FinDist Bool) (service net : ℝ) : Model Bool Bool where
  menu full := if full then {false, true} else {false}
  available := by intro full; cases full <;> simp
  reward full pump := if full then (if pump then net else service) else 0
  row full pump := if full && !pump then FinDist.pure true else row

/-- Conservation score less irrigation score at the discounted optimal continuation. -/
def advantage (row : FinDist Bool) (β : ℝ≥0) (hβ : β < 1) (service net : ℝ) : ℝ :=
  let M := reservoir row service net
  gap M β (valueFunction M β hβ) true false true

private theorem signs {full empty keep pump a u t : ℝ} (ht : t < 1)
    (hbest : full = keep ∨ full = pump) (hp : pump = u + empty)
    (hgap : keep - pump = a - u + t * (full - empty)) :
    (0 < keep - pump ↔ (1 - t) * u < a) ∧
    (keep - pump < 0 ↔ a < (1 - t) * u) := by
  rcases hbest with hk | hi
  · rw [hk] at hgap
    rw [hp] at hgap ⊢
    have he : (1 - t) * (keep - (u + empty)) = a - (1 - t) * u := by
      linarith only [hgap]
    have hd := sub_pos.mpr ht
    constructor
    · rw [← mul_lt_mul_iff_right₀ hd, mul_zero, he, sub_pos]
    · rw [← mul_lt_mul_iff_right₀ hd, mul_zero, he, sub_neg]
  · rw [hi, hp] at hgap
    rw [hp]
    constructor <;> constructor <;> intro h <;> linarith only [hgap, h]

/-- The expected waiting cost is summarized by the discounted probability of staying dry.
Both strict comparisons hold, so equality gives a tie. -/
theorem advantage_iff (row : FinDist Bool) (β : ℝ≥0) (hβ : β < 1) (a u : ℝ) :
    (0 < advantage row β hβ a u ↔ (1 - (β : ℝ) * (1 - row.pmf true)) * u < a) ∧
    (advantage row β hβ a u < 0 ↔ a < (1 - (β : ℝ) * (1 - row.pmf true)) * u) := by
  let M := reservoir row a u
  let v := valueFunction M β hβ
  have best (s : Bool) : ∃ b ∈ M.menu s, v s = score M β v s b := by
    obtain ⟨b, hb, he⟩ := attained M β v s
    exact ⟨b, hb, (congrFun (fixed M β hβ) s).symm.trans he⟩
  have he : v false = (β : ℝ) * row.expect v := by
    obtain ⟨b, hb, hv⟩ := best false
    change b ∈ ({false} : Finset Bool) at hb
    have : b = false := Finset.mem_singleton.mp hb
    subst b
    change v false = 0 + (β : ℝ) * row.expect v at hv
    rwa [zero_add] at hv
  have hp : score M β v true true = u + v false := by
    change u + (β : ℝ) * row.expect v = u + v false
    rw [← he]
  have hc : score M β v true false = a + (β : ℝ) * v true := by
    change a + (β : ℝ) * (FinDist.pure true).expect v = _
    rw [FinDist.expect_pure]
  have hd : (β : ℝ) * (1 - row.pmf true) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right β.coe_nonneg
      (sub_le_self _ (row.nonneg true))) (show (β : ℝ) < 1 from hβ)
  change (0 < score M β v true false - score M β v true true ↔ _) ∧
    (score M β v true false - score M β v true true < 0 ↔ _)
  refine signs (full := v true) (empty := v false) hd ?_ hp ?_
  · obtain ⟨b, _, hv⟩ := best true
    cases b
    · exact Or.inl hv
    · exact Or.inr hv
  · rw [hc, hp]
    have hm := row.sum_one
    rw [Fintype.sum_bool] at hm
    have hf : row.pmf false = 1 - row.pmf true := by linarith
    rw [FinDist.expect, Fintype.sum_bool, smul_eq_mul, smul_eq_mul, hf] at he
    linarith only [he]

/-- Supporting prices before and after the extra acre bound the discrete damage.
The lower price suffices to certify conservation and the upper to certify pumping. -/
theorem fee_tests {I : Type*} (P : Pigou.Problem I) {q lo hi : ℝ} (hq : 0 ≤ q)
    (hl : P.SupportsDamageAt lo q) (hh : P.SupportsDamageAt hi (q + 1))
    (row : FinDist Bool) (β : ℝ≥0) (hβ : β < 1) (a g : ℝ) :
    let net := g - (P.damage (q + 1) - P.damage q)
    let d := 1 - (β : ℝ) * (1 - row.pmf true)
    (d * (g - lo) < a → 0 < advantage row β hβ a net) ∧
    (a < d * (g - hi) → advantage row β hβ a net < 0) := by
  have lower := (Pigou.Problem.supportsDamageAt_iff.mp hl) (q + 1) (by linarith)
  have upper := (Pigou.Problem.supportsDamageAt_iff.mp hh) q hq
  have hd : 0 ≤ 1 - (β : ℝ) * (1 - row.pmf true) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right β.coe_nonneg
      (sub_le_self _ (row.nonneg true))).trans (show (β : ℝ) ≤ 1 from hβ.le))
  dsimp only
  rw [(advantage_iff row β hβ _ _).1, (advantage_iff row β hβ _ _).2]
  constructor
  · exact fun h => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [lower]) hd) h
  · exact fun h => lt_of_lt_of_le h (mul_le_mul_of_nonneg_left (by linarith only [upper]) hd)

-- The same crop and reserve values switch the decision as recharge improves.
example (dry wet : FinDist Bool) (β : ℝ≥0) (hβ : β < 1) (hb : (β : ℝ) = 4 / 5)
    (hd : dry.pmf true = 1 / 4) (hw : wet.pmf true = 3 / 4) :
    0 < advantage dry β hβ 5 10 ∧ advantage wet β hβ 5 10 < 0 := by
  rw [(advantage_iff dry β hβ 5 10).1, (advantage_iff wet β hβ 5 10).2, hb, hd, hw]
  norm_num

end MathEconLib.DynamicProgramming.AquiferRecharge
