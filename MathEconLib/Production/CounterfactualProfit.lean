/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Production.FiniteTechnology

/-! # Feasibility of counterfactual profits

A single production set must realize the baseline profits and support the specified
counterfactual netput at its proposed price. This is a one-price application of the
rationalization argument in Aguiar, Kashaev and Allen, *Prices, Profits, Proxies, and
Production* (2023), Proposition 1 and its counterfactual extension.
[Journal article](https://doi.org/10.1016/j.jeconom.2022.06.007).
When the counterfactual netput is unobserved, the feasibility test uses the proposed
profit and the faces of the baseline envelope.
-/

@[expose] public section

namespace MathEconLib.Production

/-- A proposed counterfactual is feasible for some production set exactly when its
netput respects the baseline bounds and some jointly fitting baseline netputs respect
the counterfactual bound. The counterfactual profit must equal the value of its netput. -/
theorem exists_counterfactual_iff {T E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : T → E →ₗ[ℝ] ℝ) (v : T → ℝ) (q : E →ₗ[ℝ] ℝ) (z : E) (w : ℝ) :
    (∃ Y : Set E, AttainsReports p v Y ∧ z ∈ Firm.profitMaximizers q Y ∧ q z = w) ↔
      q z = w ∧ (∀ t, p t z ≤ v t) ∧
        ∃ y : T → E, CandidateFits p v y ∧ ∀ t, q (y t) ≤ w := by
  constructor
  · rintro ⟨Y, hY, hz, hw⟩
    obtain ⟨hzY, hmax⟩ := Firm.mem_profitMaximizers_iff.1 hz
    have hsub := subset_observedHull_of_attainsReports p v hY hzY
    choose y hy he using hY
    refine ⟨hw, hsub, y,
      (exists_rationalizing_set_iff_candidateFits p v y).1 ⟨Y, fun t ↦ ⟨hy t, he t⟩⟩, ?_⟩
    exact fun t ↦ (hmax (Firm.mem_profitMaximizers_iff.1 (hy t)).1).trans_eq hw
  · rintro ⟨hw, hz, y, ⟨he, hcross⟩, hq⟩
    let Y := observedHull p v ∩ {x : E | q x ≤ w}
    refine ⟨Y, (attainsReports_iff_subset_and_hits p v).2
      ⟨Set.inter_subset_left, fun t ↦ ⟨y t, ⟨hcross t, hq t⟩, he t⟩⟩, ?_, hw⟩
    exact Firm.mem_profitMaximizers_iff.2 ⟨⟨hz, hw.le⟩, fun _ hx ↦ hx.2.trans_eq hw.symm⟩

/-- For finite data on finite-dimensional netputs and monotone prices, the same test
characterizes rationalization by a nonempty closed convex free-disposal technology
bounded above coordinatewise. Baseline netputs are existential witnesses. -/
theorem exists_admissible_counterfactual_iff {T D : Type*} [Finite T] [Finite D]
    (p : T → (D → ℝ) →ₗ[ℝ] ℝ) (v : T → ℝ) (q : (D → ℝ) →ₗ[ℝ] ℝ) (z : D → ℝ) (w : ℝ)
    (hp : ∀ t, Monotone (p t)) (hq : Monotone q) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧ AttainsReports p v Y ∧ z ∈ Firm.profitMaximizers q Y ∧ q z = w) ↔
      q z = w ∧ (∀ t, p t z ≤ v t) ∧
        ∃ y : T → D → ℝ, CandidateFits p v y ∧ ∀ t, q (y t) ≤ w := by
  constructor
  · rintro ⟨Y, _, _, _, _, _, h⟩
    exact (exists_counterfactual_iff p v q z w).1 ⟨Y, h⟩
  · rintro ⟨hw, hz, y, ⟨he, hcross⟩, hy⟩
    let prices : Option T → (D → ℝ) →ₗ[ℝ] ℝ := Option.elim' q p
    let profits : Option T → ℝ := Option.elim' w v
    let netputs : Option T → D → ℝ := Option.elim' z y
    have hmono : ∀ i, Monotone (prices i) := by
      rintro (_ | t)
      exacts [hq, hp t]
    have hfit : CandidateFits prices profits netputs := by
      constructor
      · rintro (_ | t)
        exacts [hw, he t]
      · rintro (_ | s) (_ | t)
        exacts [hw.le, hz t, hy s, hcross s t]
    obtain ⟨Y, hne, hc, hconv, hlow, hb, h⟩ :=
      (exists_admissible_technology_iff_candidateFits prices profits netputs hmono).2 hfit
    exact ⟨Y, hne, hc, hconv, hlow, hb, fun t ↦ ⟨y t, h (some t)⟩, h none⟩

/-- A scalar counterfactual profit is feasible exactly when some netput in the baseline envelope
has that value at the proposed price and every observed face contains a netput valued at most
that profit. -/
theorem exists_admissible_counterfactual_profit_iff
    {T D : Type*} [Finite T] [Finite D]
    (p : T → (D → ℝ) →ₗ[ℝ] ℝ) (v : T → ℝ) (q : (D → ℝ) →ₗ[ℝ] ℝ) (w : ℝ)
    (hp : ∀ t, Monotone (p t)) (hq : Monotone q) :
    (∃ Y : Set (D → ℝ), Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧ IsLowerSet Y ∧
      BddAbove Y ∧ AttainsReports p v Y ∧ Firm.AttainsProfit q Y w) ↔
      (∃ z ∈ observedHull p v, q z = w) ∧
      ∀ t, ∃ y ∈ observedHull p v, p t y = v t ∧ q y ≤ w := by
  constructor
  · rintro ⟨Y, hne, hc, hconv, hfree, hb, hbase, z, hz, hw⟩
    obtain ⟨hzw, hzbound, y, ⟨hown, hcross⟩, hqy⟩ :=
      (exists_admissible_counterfactual_iff p v q z w hp hq).mp
        ⟨Y, hne, hc, hconv, hfree, hb, hbase, hz, hw⟩
    exact ⟨⟨z, hzbound, hzw⟩, fun t ↦ ⟨y t, hcross t, hown t, hqy t⟩⟩
  · rintro ⟨⟨z, hz, hzw⟩, h⟩
    choose y hy hown hqy using h
    obtain ⟨Y, hne, hc, hconv, hfree, hb, hbase, hza, hzv⟩ :=
      (exists_admissible_counterfactual_iff p v q z w hp hq).mpr ⟨hzw, hz, y, ⟨hown, hy⟩, hqy⟩
    exact ⟨Y, hne, hc, hconv, hfree, hb, hbase, z, hza, hzv⟩

end MathEconLib.Production
