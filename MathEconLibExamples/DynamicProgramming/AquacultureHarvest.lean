/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith

/-!
# When can a farm decide to harvest from one period of data?

A farmer sells the cohort once or pays the current carrying cost and waits. A live state
specifies biomass and net price per unit. The next state law jointly describes growth,
mortality (none) and price changes. No independence or monotonicity is required. A sale
ends the problem with no restocking or salvage. Time is discrete and the horizon infinite.

On a region closed under surviving transitions, the one-period sale comparison is exact
for deciding whether to harvest throughout the region. The premium bound quantifies what
is lost if the comparison holds only approximately. Outside the region, a favorable
one-period return still suffices to rule out harvesting.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.Examples.AquacultureHarvest

open MathEconLib.DynamicProgramming.StochasticBellman

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Economic inputs at each live state. A transition to none loses the cohort. -/
structure Farm (S : Type*) [Fintype S] where
  biomass : S → ℝ
  price : S → ℝ
  cost : S → ℝ
  next : S → FinDist (Option S)

variable (F : Farm S) (β : ℝ≥0) (hβ : β < 1)

/-- Immediate sale proceeds, extended by zero after death or sale. -/
def sale : Option S → ℝ
  | none => 0
  | some s => F.biomass s * F.price s

/-- True harvests and false waits. Both actions are inert after exit. -/
def model : Model (Option S) Bool where
  menu _ := Finset.univ
  available _ := ⟨true, Finset.mem_univ _⟩
  reward x a := if a then sale F x else x.elim 0 (fun s ↦ -F.cost s)
  row x a := if a then FinDist.pure none else x.elim (FinDist.pure none) F.next

/-- Optimal discounted receipts net of carrying costs. -/
def value := valueFunction (model F) β hβ

private theorem update (x : Option S) :
    value F β hβ x = max (score (model F) β (value F β hβ) x true)
      (score (model F) β (value F β hβ) x false) := by
  have eq : bellman (model F) β (value F β hβ) x = value F β hβ x :=
    congrFun (fixed (model F) β hβ) x
  rw [← eq]
  refine le_antisymm ?_ (max_le (score_le_bellman _ _ _ _ (Finset.mem_univ _))
    (score_le_bellman _ _ _ _ (Finset.mem_univ _)))
  obtain ⟨a, _, ha⟩ := attained (model F) β (value F β hβ) x
  rw [ha]
  cases a
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem exit_value : value F β hβ none = 0 := by
  have h := update F β hβ none
  simp only [score, model, sale, FinDist.expect_pure, ite_true, Bool.false_eq_true, ite_false,
    Option.elim_none, zero_add, max_self] at h
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  exact (mul_eq_zero.mp (show (1 - (β : ℝ)) * value F β hβ none = 0 by linarith)).resolve_left
    (sub_pos.mpr hb).ne'

theorem live_value (s : S) :
    value F β hβ (some s) = max (sale F (some s))
      (-F.cost s + (β : ℝ) * (F.next s).expect (value F β hβ)) := by
  simpa only [score, model, ite_true, Bool.false_eq_true, ite_false, Option.elim_some,
    FinDist.expect_pure, exit_value, mul_zero, add_zero] using update F β hβ (some s)

/-- Harvest attains the optimal value exactly above the continuation threshold, including ties. -/
theorem harvest_iff (s : S) :
    value F β hβ (some s) = sale F (some s) ↔
      -F.cost s + (β : ℝ) * (F.next s).expect (value F β hβ) ≤ sale F (some s) := by
  rw [live_value, max_eq_left_iff]

/-- Waiting also attains the optimal value at equality. -/
theorem wait_iff (s : S) :
    value F β hβ (some s) = -F.cost s + (β : ℝ) * (F.next s).expect (value F β hβ) ↔
      sale F (some s) ≤ -F.cost s + (β : ℝ) * (F.next s).expect (value F β hβ) := by
  rw [live_value, max_eq_right_iff]

/-- Advantage of waiting one period and selling any surviving cohort then. -/
def gain (s : S) : ℝ :=
  -F.cost s + (β : ℝ) * (F.next s).expect (sale F) - sale F (some s)

theorem sale_le_value (x : Option S) : sale F x ≤ value F β hβ x := by
  cases x with
  | none => rw [exit_value, sale]
  | some s => rw [live_value]; exact le_max_left _ _

/-- A strictly profitable one-period delay rules out immediate sale. -/
theorem gain_le_premium (s : S) :
    gain F β s ≤ value F β hβ (some s) - sale F (some s) := by
  unfold gain
  refine sub_le_sub ?_ le_rfl
  rw [live_value]
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ((F.next s).expect_mono _ _ (sale_le_value F β hβ))
      β.coe_nonneg) _) (le_max_right _ _)

variable (R : Finset S) (closed : ∀ s ∈ R, ∀ t, some t ∈ (F.next s).support → t ∈ R)

include closed in
/-- Uniform one-period errors bound the full value of delaying harvest on a region
closed under surviving transitions. No bound is required in unreachable states. -/
theorem premium_bound {ε : ℝ} (hε : 0 ≤ ε) (test : ∀ s ∈ R, gain F β s ≤ ε)
    {s : S} (hs : s ∈ R) :
    value F β hβ (some s) - sale F (some s) ≤ ε / (1 - (β : ℝ)) := by
  let d := fun t ↦ value F β hβ (some t) - sale F (some t)
  obtain ⟨i, hi, hm⟩ := R.exists_max_image d ⟨s, hs⟩
  have hd : 0 ≤ d i := sub_nonneg.mpr (sale_le_value F β hβ _)
  have he : (F.next i).expect (value F β hβ) - (F.next i).expect (sale F) ≤ d i := by
    rw [← FinDist.expect_sub]
    refine le_trans ((F.next i).expect_mono_of_support _ (fun _ ↦ d i) ?_)
      ((F.next i).expect_const _).le
    rintro (_ | t) ht
    · rw [exit_value, sale, sub_zero]; exact hd
    · exact hm t (closed i hi t ht)
  have hu : d i ≤ ε + (β : ℝ) * d i := by
    have hg := test i hi
    unfold gain at hg
    change value F β hβ (some i) - sale F (some i) ≤ _
    rw [live_value, sub_le_iff_le_add]
    apply max_le
    · exact le_add_of_nonneg_left (add_nonneg hε (mul_nonneg β.coe_nonneg hd))
    · linarith only [hg, mul_le_mul_of_nonneg_left he β.coe_nonneg]
  have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
  exact (hm s hs).trans ((le_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith only [hu]))

include closed in
/-- Immediate sale is optimal throughout a closed region iff no state in it gains from
a single period of waiting followed by sale. -/
theorem harvest_region_iff :
    (∀ s ∈ R, value F β hβ (some s) = sale F (some s)) ↔
      ∀ s ∈ R, gain F β s ≤ 0 := by
  constructor
  · intro h s hs
    simpa only [h s hs, sub_self] using gain_le_premium F β hβ s
  · intro h s hs
    have hu := premium_bound F β hβ R closed le_rfl h hs
    rw [zero_div] at hu
    exact le_antisymm (sub_nonpos.mp hu) (sale_le_value F β hβ _)

omit [DecidableEq S] in
/-- The live-state probabilities already include survival. Multiplying by a further
survival factor would count mortality twice. -/
theorem gain_eq_sum (s : S) :
    gain F β s = -F.cost s + (β : ℝ) *
      (∑ t, (F.next s).pmf (some t) * (F.biomass t * F.price t)) -
        F.biomass s * F.price s := by
  simp only [gain, FinDist.expect_eq_sum, Fintype.sum_option, sale, smul_eq_mul,
    mul_zero, zero_add]

/-- If the states passing the one-period test are closed under survival, the test
decides harvest optimality state by state, including indifference. -/
theorem harvest_iff_gain_nonpos
    (stable : ∀ s, gain F β s ≤ 0 → ∀ t, some t ∈ (F.next s).support → gain F β t ≤ 0)
    (s : S) : value F β hβ (some s) = sale F (some s) ↔ gain F β s ≤ 0 := by
  let A := Finset.univ.filter (fun t ↦ gain F β t ≤ 0)
  have mem (t : S) : t ∈ A ↔ gain F β t ≤ 0 := by simp [A]
  constructor
  · intro h
    simpa only [h, sub_self] using gain_le_premium F β hβ s
  · intro h
    have hc : ∀ i ∈ A, ∀ j, some j ∈ (F.next i).support → j ∈ A :=
      fun i hi j hj ↦ (mem j).mpr (stable i ((mem i).mp hi) j hj)
    exact (harvest_region_iff F β hβ A hc).mpr (fun i ↦ (mem i).mp) s ((mem s).mpr h)

/-- Without closure, one-period advice can reverse. With proceeds 1, 1, 8 on a
certain path, zero costs and half discount, waiting twice is worth at least 2 today. -/
example (s t u : S) (hb : (β : ℝ) = 1 / 2)
    (hs : sale F (some s) = 1) (ht : sale F (some t) = 1) (hu : sale F (some u) = 8)
    (cs : F.cost s = 0) (ct : F.cost t = 0)
    (st : F.next s = FinDist.pure (some t)) (tu : F.next t = FinDist.pure (some u)) :
    gain F β s < 0 ∧ sale F (some s) < value F β hβ (some s) := by
  have h := gain_le_premium F β hβ t
  rw [gain, ct, hb, tu, FinDist.expect_pure, hu, ht] at h
  constructor
  · rw [gain, cs, hb, st, FinDist.expect_pure, ht, hs]
    linarith
  · rw [live_value, cs, st, FinDist.expect_pure, hs, hb]
    exact lt_of_lt_of_le (b := -0 + 1 / 2 * value F β hβ (some t)) (by linarith) (le_max_right _ _)

end MathEconLib.Examples.AquacultureHarvest
