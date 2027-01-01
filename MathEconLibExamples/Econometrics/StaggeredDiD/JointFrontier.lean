/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Identification.DepartureBudget
public import MathEconLibExamples.Econometrics.StaggeredDiD.JointIdentification
import Mathlib.Tactic.Linarith

/-!
# Which restrictions sustain an effect above a benchmark?

The benchmark can be zero. Robustness requires an attainable effect, so an
inconsistent model never receives a positive verdict. Endpoints are included.
-/

@[expose] public section

open MathEconLib.Identification

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint

/-- Require model compatibility as well as a strict lower guarantee. -/
def Above (E : Set ℝ) (τ : ℝ) : Prop := E.Nonempty ∧ ∀ θ ∈ E, τ < θ

theorem above_Icc_iff (L U τ : ℝ) : Above (Set.Icc L U) τ ↔ L ≤ U ∧ τ < L := by
  constructor
  · rintro ⟨h, hp⟩
    have hle := Set.nonempty_Icc.mp h
    exact ⟨hle, hp L ⟨le_rfl, hle⟩⟩
  · exact fun ⟨h, hp⟩ ↦ ⟨Set.nonempty_Icc.mpr h, fun _ hθ ↦ hp.trans_le hθ.1⟩

/-- Reflect the range of possible bias about the observed contrast, inverting endpoints. -/
theorem att_of_bias_interval (y : Cells Unit) (S : Set Departure) (l u : ℝ)
    (h : Departure.bias '' S = Set.Icc l u) :
    identify (single S) Effect.att y = Set.Icc (y.contrast () - u) (y.contrast () - l) := by
  rw [single_att, h]
  ext θ
  constructor
  · rintro ⟨b, ⟨hl, hu⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨y.contrast () - θ, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Simultaneous symmetric bounds without any further restrictions. -/
theorem att_box (y : Cells Unit) {r a c : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    identify (single (box r a c)) Effect.att y =
      Set.Icc (y.contrast () - (r + a + c)) (y.contrast () + (r + a + c)) := by
  rw [att_of_bias_interval y _ _ _ (bias_box r a c hr ha hc), sub_neg_eq_add]

/-- Link the errors before bounding the effect. Perfect cancellation corresponds to k = 0. -/
theorem att_linked (y : Cells Unit) {r a c k : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    identify (single (linked r a c k)) Effect.att y =
      Set.Icc (y.contrast () - (a + min (r + c) k))
        (y.contrast () + (a + min (r + c) k)) := by
  rw [att_of_bias_interval y _ _ _ (bias_linked r a c k hr ha hc hk), sub_neg_eq_add]

/-- The equality boundary admits the benchmark and hence loses strict robustness. -/
theorem box_frontier (y : Cells Unit) (τ : ℝ) {r a c : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Above (identify (single (box r a c)) Effect.att y) τ ↔
      r + a + c < y.contrast () - τ := by
  rw [att_box y hr ha hc, above_Icc_iff]
  constructor
  · exact fun h ↦ by linarith [h.2]
  · intro h
    constructor <;> linarith

/-- Once the linked bound binds, increasing either marginal allowance has no further effect. -/
theorem linked_frontier (y : Cells Unit) (τ : ℝ) {r a c k : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    Above (identify (single (linked r a c k)) Effect.att y) τ ↔
      a + min (r + c) k < y.contrast () - τ := by
  rw [att_linked y hr ha hc hk, above_Icc_iff]
  have hm : 0 ≤ min (r + c) k := le_min (add_nonneg hr hc) hk
  constructor
  · exact fun h ↦ by linarith [h.2]
  · intro h
    constructor <;> linarith

/-- Holding all marginal allowances fixed, exactly when does the link sustain
the strict conclusion by itself? -/
theorem link_pivotal_iff (y : Cells Unit) (τ : ℝ) {r a c k : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    (Above (identify (single (linked r a c k)) Effect.att y) τ ∧
      ¬ Above (identify (single (box r a c)) Effect.att y) τ) ↔
      a + k < y.contrast () - τ ∧ y.contrast () - τ ≤ r + a + c := by
  rw [linked_frontier y τ hr ha hc hk, box_frontier y τ hr ha hc, not_lt]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨?_, h'⟩
    rcases le_total (r + c) k with hle | hle
    · rw [min_eq_left hle] at h
      linarith
    · rwa [min_eq_right hle] at h
  · rintro ⟨h, h'⟩
    exact ⟨by linarith [min_le_right (r + c) k], h'⟩

section Drivers

variable {I : Type*} [Fintype I] (y : Cells Unit) (f : (I → ℝ) → Departure) (w : I → ℝ)
  (hf : ∀ z, (f z).bias = DepartureBudget.bias w z) {r : I → ℝ}

include hf

/-- A single primitive disturbance can affect several departures. Sum its signed
effects before applying absolute values. Only the net bias needs to be linear. -/
theorem att_drivers (hr : ∀ i, 0 ≤ r i) :
    identify (single (f '' DepartureBudget.departures r)) Effect.att y =
      Set.Icc (y.contrast () - DepartureBudget.total w r)
        (y.contrast () + DepartureBudget.total w r) := by
  have he : Departure.bias '' (f '' DepartureBudget.departures r) =
      Set.Icc (-(DepartureBudget.total w r)) (DepartureBudget.total w r) := by
    rw [Set.image_image]
    change (fun z ↦ (f z).bias) '' DepartureBudget.departures r = _
    rw [funext hf, DepartureBudget.image_eq_Icc w hr]
  rw [att_of_bias_interval y _ _ _ he, sub_neg_eq_add]

/-- The entire box of drivers is feasible. The three induced errors can be dependent. -/
theorem drivers_frontier (hr : ∀ i, 0 ≤ r i) (τ : ℝ) :
    Above (identify (single (f '' DepartureBudget.departures r)) Effect.att y) τ ↔
      DepartureBudget.total w r < y.contrast () - τ := by
  rw [att_drivers y f w hf hr, above_Icc_iff]
  have ht := DepartureBudget.total_nonneg w hr
  constructor
  · exact fun h ↦ by linarith [h.2]
  · intro h
    constructor <;> linarith

/-- A restriction carries the conclusion at the given allowances if imposing it
exactly restores a strict guarantee that otherwise fails. Several may do so. -/
theorem driver_pivotal_iff (hr : ∀ i, 0 ≤ r i) (τ : ℝ) (j : I) :
    (Above (identify (single (f '' DepartureBudget.departures (DepartureBudget.exactAt r j)))
      Effect.att y) τ ∧
      ¬ Above (identify (single (f '' DepartureBudget.departures r)) Effect.att y) τ) ↔
      DepartureBudget.total w r - |w j| * r j < y.contrast () - τ ∧
        y.contrast () - τ ≤ DepartureBudget.total w r := by
  have hr' : ∀ i, 0 ≤ DepartureBudget.exactAt r j i := by
    intro i
    unfold DepartureBudget.exactAt
    split
    · exact le_rfl
    · exact hr i
  rw [drivers_frontier y f w hf hr' τ, drivers_frontier y f w hf hr τ, not_lt,
    DepartureBudget.total_exactAt]

end Drivers

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint
