/-
Copyright (c) 2027 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact joint sensitivity bounds

The bias image of a rectangular departure set is an interval. A restriction on
the trend-minus-comparison departure truncates its radius before the baseline
radius is added. Interval decomposition constructs every point in both images.
These statements concern real-number geometry, without application premises.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint

/-- The three additive departures entering a comparison's bias. -/
structure Departure where
  trend : ℝ
  baseline : ℝ
  comparison : ℝ

/-- Bias contributed by the three departures. -/
def Departure.bias (z : Departure) : ℝ := z.trend - z.baseline - z.comparison

/-- Separate absolute bounds on the three departures. -/
def box (r a c : ℝ) : Set Departure :=
  {z | |z.trend| ≤ r ∧ |z.baseline| ≤ a ∧ |z.comparison| ≤ c}

/-- Separate bounds together with a bound linking trend and comparison. -/
def linked (r a c k : ℝ) : Set Departure :=
  {z | z ∈ box r a c ∧ |z.trend - z.comparison| ≤ k}

/-- Construct a difference of two points in arbitrary nonempty intervals. -/
private theorem exists_sub_mem_Icc (l₁ u₁ l₂ u₂ x : ℝ)
    (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂)
    (hx : x ∈ Set.Icc (l₁ - u₂) (u₁ - l₂)) :
    ∃ y ∈ Set.Icc l₁ u₁, ∃ z ∈ Set.Icc l₂ u₂, y - z = x := by
  let y := max l₁ (x + l₂)
  have hy₁ : l₁ ≤ y := le_max_left _ _
  have hy₂ : x + l₂ ≤ y := le_max_right _ _
  have hy₃ : y ≤ u₁ := max_le h₁ (by linarith [hx.2])
  have hy₄ : y ≤ x + u₂ := max_le (by linarith [hx.1]) (by linarith)
  exact ⟨y, ⟨hy₁, hy₃⟩, y - x, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Every residual within the linked radius is realized by bounded departures. -/
theorem exists_residual (r c k e : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (he : |e| ≤ min (r + c) k) :
    ∃ t q : ℝ, |t| ≤ r ∧ |q| ≤ c ∧ t - q = e := by
  have he' := abs_le.mp he
  obtain ⟨t, ht, q, hq, htq⟩ :=
    exists_sub_mem_Icc (-r) r (-c) c e (by linarith) (by linarith)
      ⟨by linarith [he'.1, min_le_left (r + c) k],
        by linarith [he'.2, min_le_left (r + c) k]⟩
  exact ⟨t, q, abs_le.mpr ht, abs_le.mpr hq, htq⟩

theorem residual_bound {r a c : ℝ} {z : Departure}
    (hz : z ∈ box r a c) : |z.trend - z.comparison| ≤ r + c := by
  obtain ⟨ht, _, hc⟩ := hz
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  apply abs_le.mpr
  constructor <;> linarith

/-- The linked restriction gives an exact bias interval, including every interior point. -/
theorem bias_linked (r a c k : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c) (hk : 0 ≤ k) :
    Departure.bias '' linked r a c k =
      Set.Icc (-(a + min (r + c) k)) (a + min (r + c) k) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hd : |z.trend - z.comparison| ≤ min (r + c) k :=
      le_min (residual_bound hz.1) hz.2
    obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hz.1.2.1
    change -(a + min (r + c) k) ≤ z.trend - z.baseline - z.comparison ∧
      z.trend - z.baseline - z.comparison ≤ a + min (r + c) k
    constructor <;> linarith
  · intro hx
    have hm : 0 ≤ min (r + c) k := le_min (by linarith) hk
    obtain ⟨d, hd, b, hb, hdb⟩ :=
      exists_sub_mem_Icc (-(min (r + c) k)) (min (r + c) k) (-a) a x
        (by linarith) (by linarith) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨t, q, ht, hq, htq⟩ := exists_residual r c k d hr hc (abs_le.mpr hd)
    refine ⟨⟨t, b, q⟩, ?_, ?_⟩
    · change (|t| ≤ r ∧ |b| ≤ a ∧ |q| ≤ c) ∧ |t - q| ≤ k
      refine ⟨⟨ht, abs_le.mpr hb, hq⟩, ?_⟩
      rw [htq]
      exact (abs_le.mpr hd).trans (min_le_right (r + c) k)
    · change t - b - q = x
      linarith

/-- Cartesian departure bounds give the exact sum-of-radii bias interval. -/
theorem bias_box (r a c : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Departure.bias '' box r a c = Set.Icc (-(r + a + c)) (r + a + c) := by
  have hlinked : linked r a c (r + c) = box r a c := by
    ext z
    exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, residual_bound hz⟩⟩
  have h := bias_linked r a c (r + c) hr ha hc (by linarith)
  rw [hlinked, min_self] at h
  have hsum : a + (r + c) = r + a + c := by linarith
  simpa only [hsum] using h

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity.Joint
