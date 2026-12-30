/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Production.FreeDisposal
public import MathEconLib.Production.Technology
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A one-for-one production process with an output capacity

For a netput `(a, b)`, the firm consumes `-a ≥ 0` units of input and can produce up to
one unit of output per unit of input consumed.
Disposal is free, and output cannot exceed capacity `K ≥ 0`. At input price one and
output price two, operating at capacity earns profit `K`. A firm with strictly positive
capacity therefore earns positive profit even though every feasible plan can be scaled down.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.Production.Capacity

open MathEconLib MathEconLib.Production

/-- The application combines standard technology properties with its own capacity restriction. -/
structure Assumptions (K : ℝ) (Y : Set (ℝ × ℝ)) : Prop where
  closed : IsClosed Y
  convex : Convex ℝ Y
  freeDisposal : IsLowerSet Y
  inaction : Technology.Inaction Y
  noFreeLunch : Technology.NoFreeLunch Y
  capacity : ∀ y ∈ Y, y.2 ≤ K

/-- The input cannot be produced. Output is limited by input consumption and capacity. -/
def technology {K : ℝ} (hK : 0 ≤ K) : Technology (ℝ × ℝ) (Assumptions K) := by
  refine ⟨{y | y.1 ≤ 0 ∧ y.1 + y.2 ≤ 0 ∧ y.2 ≤ K}, ?_⟩
  constructor
  · exact (isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        (isClosed_le continuous_snd continuous_const))
  · exact (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
      ((convex_halfSpace_le IsLinearMap.isLinearMap_add 0).inter
        (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear K))
  · intro x y hxy hy
    exact ⟨hxy.1.trans hy.1, (add_le_add hxy.1 hxy.2).trans hy.2.1, hxy.2.trans hy.2.2⟩
  · exact ⟨le_rfl, by simp, hK⟩
  · rintro ⟨a, b⟩ ⟨_, hab, _⟩ ⟨ha, hb⟩
    change a + b ≤ 0 at hab
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    exact Prod.ext (by change a = 0; linarith) (by change b = 0; linarith)
  · exact fun _ hy ↦ hy.2.2

/-- The input price is one and the output price is two. -/
def price : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • LinearMap.snd ℝ ℝ ℝ

variable {K : ℝ}

/-- At the plan `(-K, K)` both the material balance and the capacity constraint bind. -/
theorem attainsProfit (hK : 0 ≤ K) : Firm.AttainsProfit price (technology hK).val K := by
  have hvalue : price (-K, K) = K := by change -K + 2 * K = K; ring
  refine ⟨(-K, K), Firm.mem_profitMaximizers_iff.2
    ⟨⟨neg_nonpos.mpr hK, by simp, le_rfl⟩, ?_⟩, hvalue⟩
  intro y hy
  rw [hvalue]
  change y.1 + 2 * y.2 ≤ K
  have hbalance : y.1 + y.2 ≤ 0 := hy.2.1
  linarith [(technology hK).property.capacity y hy]

/-- Convexity and feasible inaction let the firm run at any smaller scale. -/
theorem nonincreasingReturns (hK : 0 ≤ K) : Technology.NonincreasingReturns (technology hK).val :=
  Technology.nonincreasingReturns_of_convex_of_inaction
    (technology hK).property.convex (technology hK).property.inaction

/-- At positive capacity, the firm's positive attained profit rules out unrestricted scale-up. -/
theorem not_nondecreasingReturns (hK : 0 < K) :
    ¬ Technology.NondecreasingReturns (technology hK.le).val := fun h ↦
  hK.ne' (Technology.attained_profit_eq_zero (technology hK.le).property.inaction h
    (attainsProfit hK.le))

/-- At zero capacity the technology has constant returns. -/
theorem constantReturns_zero :
    Technology.ConstantReturns (technology (K := 0) le_rfl).val := by
  intro y hy t ht
  change t * y.1 ≤ 0 ∧ t * y.1 + t * y.2 ≤ 0 ∧ t * y.2 ≤ 0
  exact ⟨mul_nonpos_of_nonneg_of_nonpos ht hy.1,
    by simpa only [mul_add] using mul_nonpos_of_nonneg_of_nonpos ht hy.2.1,
    mul_nonpos_of_nonneg_of_nonpos ht hy.2.2⟩

/-- MWG Proposition 5.B.1 supplies additivity at zero capacity. -/
theorem additive_zero : Technology.Additive (technology (K := 0) le_rfl).val :=
  (Technology.additive_nonincreasingReturns_iff_convex_constantReturns.mpr
    ⟨(technology (K := 0) le_rfl).property.convex, constantReturns_zero⟩).1

/-- At positive capacity, MWG's equivalence would turn additivity and scale-down
into constant returns, contradicting the positive-profit scale-up obstruction. -/
theorem not_additive (hK : 0 < K) : ¬ Technology.Additive (technology hK.le).val := by
  intro ha
  have hc := (Technology.additive_nonincreasingReturns_iff_convex_constantReturns.mp
    ⟨ha, nonincreasingReturns hK.le⟩).2
  exact not_nondecreasingReturns hK (Technology.constantReturns_iff.mp hc).2

/-- The lone attained price bound permits an infeasible bundle: full-bound recovery
must not be read as identification from this one observation. -/
theorem single_price_bound_not_identifying (hK : 0 ≤ K) :
    (1, -1) ∈ observedHull (fun _ : Unit ↦ price) (fun _ ↦ K) ∧
      (1, -1) ∉ (technology hK).val := by
  constructor
  · intro _
    change 1 + 2 * (-1 : ℝ) ≤ K
    linarith
  · intro h
    have hx : (1 : ℝ) ≤ 0 := h.1
    norm_num at hx

/-- All valid continuous price bounds recover this capacity-constrained technology. -/
theorem eq_observedHull (hK : 0 ≤ K) :
    (technology hK).val = observedHull
      (fun b : ValidPriceBound (technology hK).val ↦ b.val.1.toLinearMap) (fun b ↦ b.val.2) :=
  eq_observedHull_validPriceBounds (technology hK).property.closed (technology hK).property.convex

/-- Every continuous price with bounded profit respects the coordinatewise order on netputs. -/
theorem monotone_of_mem_profitDomain (hK : 0 ≤ K) {p : (ℝ × ℝ) →L[ℝ] ℝ}
    (hp : p ∈ profitDomain (technology hK).val) : Monotone p := by
  have h := (technology hK).property
  exact (isLowerSet_iff_monotone_of_mem_profitDomain ⟨0, h.inaction⟩ h.closed h.convex).mp
    h.freeDisposal p hp

end MathEconLibExamples.Production.Capacity
