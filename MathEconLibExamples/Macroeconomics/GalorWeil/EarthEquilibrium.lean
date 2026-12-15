/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthClearing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spot production equilibrium with a renewable quota

The household owns both producers and the renewable use rights. Its preferences
rank feasible bundles by services, conditional on covering essential use.
The numeraire is a unit of service. Producers take the permit price as given.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def income (A μ a B : ℝ) (w : Allocation) :=
  w.price * B + profit A μ w.price 1 w.ordinary + profit A μ w.price a w.research

structure SpotEquilibrium (A μ a N b B : ℝ) (w : Allocation) : Prop where
  positive : 0 < w.price
  ordinaryNonneg : 0 ≤ w.ordinary
  researchNonneg : 0 ≤ w.research
  ordinaryMax : ∀ x : ℝ, 0 ≤ x → profit A μ w.price 1 x ≤ profit A μ w.price 1 w.ordinary
  researchMax : ∀ e : ℝ, 0 ≤ e → profit A μ w.price a e ≤ profit A μ w.price a w.research
  essential : b * N ≤ w.direct
  nonneg : 0 ≤ w.service
  budget : w.service + w.price * w.direct ≤ income A μ a B w
  consumerMax : ∀ c d : ℝ, 0 ≤ c → b * N ≤ d → c + w.price * d ≤ income A μ a B w →
    c ≤ w.service
  flowClears : w.direct + load A μ 1 w.ordinary + load A μ a w.research = B
  goodsClear : w.service = output A 1 w.ordinary + output A a w.research

theorem sector_gap {A μ p z : ℝ} (hp : p * (z + μ * A) = A) (k x : ℝ) :
    profit A μ p k (k * z) - profit A μ p k x = p / 2 * (x - k * z) ^ 2 := by
  have h : A - p * μ * A = p * z := by linarith
  unfold profit load output
  calc
    _ = (A - p * μ * A) * k * (k * z - x) - p / 2 * ((k * z) ^ 2 - x ^ 2) := by ring
    _ = _ := by rw [h]; ring

theorem sector_optimal {A μ p z : ℝ} (hp : 0 < p) (hz : p * (z + μ * A) = A)
    (k x : ℝ) : profit A μ p k x ≤ profit A μ p k (k * z) := by
  apply sub_nonneg.mp
  rw [sector_gap hz]
  positivity

theorem markets_balance {A μ a N b B : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (hS : 0 < B - b * N) :
    let w := allocation A μ a N b B
    w.direct + load A μ 1 w.ordinary + load A μ a w.research = B ∧
    w.service = output A 1 w.ordinary + output A a w.research := by
  dsimp only [allocation]
  have h := activity_clears (a := a) hA hμ hS
  unfold useAt weight at h
  unfold load output services weight
  constructor
  · linarith only [h]
  · ring

theorem budget_identity {A μ a B : ℝ} {w : Allocation}
    (hF : w.direct + load A μ 1 w.ordinary + load A μ a w.research = B)
    (hC : w.service = output A 1 w.ordinary + output A a w.research) :
    w.service + w.price * w.direct = income A μ a B w := by
  unfold income profit
  rw [← hF, hC]
  ring

theorem allocation_is_equilibrium {A μ a N b B : ℝ}
    (hA : 0 < A) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hS : 0 < B - b * N) :
    SpotEquilibrium A μ a N b B (allocation A μ a N b B) := by
  have hz := activity_pos (a := a) hA hμ hS
  have hp := rent_pos (a := a) hA hμ hS
  have hi := rent_identity (a := a) hA hμ hS
  obtain ⟨hf, hc⟩ := markets_balance (a := a) hA hμ hS
  have he := budget_identity hf hc
  refine ⟨hp, hz.le, mul_nonneg ha hz.le, ?_, ?_, le_rfl, ?_, he.le, ?_, hf, hc⟩
  · intro x _
    simpa only [allocation, one_mul] using sector_optimal hp hi 1 x
  · intro e _
    exact sector_optimal hp hi a e
  · exact (mul_pos (mul_pos hA (weight_pos a)) hz).le
  · intro c d _ hd hc'
    rw [← he] at hc'
    exact le_of_add_le_add_right (le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      hd hp.le) c) hc')

/-- Spending above the direct minimum is dominated at a strictly positive price. -/
theorem SpotEquilibrium.direct_eq {A μ a N b B : ℝ} {w : Allocation}
    (h : SpotEquilibrium A μ a N b B w) : w.direct = b * N := by
  have hsave := mul_nonneg h.positive.le (sub_nonneg.mpr h.essential)
  have hc := h.consumerMax (w.service + w.price * (w.direct - b * N)) (b * N)
    (add_nonneg h.nonneg hsave) le_rfl (by linarith only [h.budget])
  exact le_antisymm (le_of_mul_le_mul_left (by linarith only [hc]) h.positive) h.essential

/-- The equilibrium permit price supports the attainable service frontier globally.
The comparison plan can have a different total flow B'. -/
theorem SpotEquilibrium.shadow {A μ a N b B : ℝ} {w : Allocation}
    (h : SpotEquilibrium A μ a N b B w) {x e B' : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    (hF : b * N + load A μ 1 x + load A μ a e ≤ B') :
    output A 1 x + output A a e ≤ w.service + w.price * (B' - B) := by
  have h1 := h.ordinaryMax x hx
  have h2 := h.researchMax e he
  unfold profit at h1 h2
  have hclear := h.flowClears
  rw [h.direct_eq] at hclear
  rw [h.goodsClear]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left hF h.positive.le,
    congrArg (fun v => w.price * v) hclear]

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
