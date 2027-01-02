/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting prices for finitely many concave constraints

For a concave maximization problem with attained optimum and a strictly feasible
point, construct nonnegative multipliers by eliminating one inequality at a time.
The domain D remains in force when prices replace resource restrictions.
No differentiability is needed. See Boyd and Vandenberghe, Convex Optimization,
§5.2.3, for Slater's condition.
-/

@[expose] public section

namespace MathEconLib.Optimization.ConstrainedProgram

variable {X I : Type*} [AddCommMonoid X] [Module ℝ X] {D : Set X}

private theorem one_price {f g : X → ℝ} {u : ℝ} {z : X}
    (hf : ConcaveOn ℝ D f) (hg : ConcaveOn ℝ D g) (hz : z ∈ D) (hpos : 0 < g z)
    (hb : ∀ x ∈ D, 0 ≤ g x → f x ≤ u) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ x ∈ D, f x + p * g x ≤ u := by
  let S := {t : ℝ | t = 0 ∨ ∃ x ∈ D, g x < 0 ∧ t = (f x - u) / (-g x)}
  have h0 : (0 : ℝ) ∈ S := Or.inl rfl
  have ub (y : X) (hy : y ∈ D) (k : 0 < g y) : (u - f y) / g y ∈ upperBounds S := by
    rintro t (rfl | ⟨x, hx, h, rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (hb y hy k.le)) k.le
    have hd := sub_pos.mpr (h.trans k)
    let a := g y / (g y - g x)
    let b := -g x / (g y - g x)
    have ha : 0 ≤ a := div_nonneg k.le hd.le
    have hb' : 0 ≤ b := div_nonneg (neg_nonneg.mpr h.le) hd.le
    have hab : a + b = 1 := by
      unfold a b
      rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
    have hw := hf.1 hx hy ha hb' hab
    have hwg := hg.2 hx hy ha hb' hab
    have hwf := hf.2 hx hy ha hb' hab
    simp only [smul_eq_mul] at hwg hwf
    have he : a * g x + b * g y = 0 := by
      unfold a b
      field_simp
      ring
    have hh := hwf.trans (hb _ hw (he ▸ hwg))
    unfold a b at hh
    field_simp at hh
    rw [div_le_div_iff₀ (neg_pos.mpr h) k]
    linarith
  have hbd : BddAbove S := ⟨_, ub z hz hpos⟩
  refine ⟨sSup S, le_csSup hbd h0, fun x hx ↦ ?_⟩
  rcases lt_trichotomy (g x) 0 with h | h | h
  · have ht : (f x - u) / (-g x) ≤ sSup S := le_csSup hbd (Or.inr ⟨x, hx, h, rfl⟩)
    linarith [(div_le_iff₀ (neg_pos.mpr h)).mp ht]
  · simpa [h] using hb x hx h.ge
  · linarith [(le_div_iff₀ h).mp (csSup_le ⟨_, h0⟩ (ub x hx h))]

private theorem price_finite (s : Finset I) (g : I → X → ℝ) {f : X → ℝ} {u : ℝ}
    (hf : ConcaveOn ℝ D f) (hg : ∀ i, ConcaveOn ℝ D (g i))
    {z : X} (hz : z ∈ D) (hpos : ∀ i, 0 < g i z)
    (hb : ∀ x ∈ D, (∀ i ∈ s, 0 ≤ g i x) → f x ≤ u) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ x ∈ D, f x + ∑ i ∈ s, p i * g i x ≤ u := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun x hx ↦ by
      simpa using hb x hx (by simp)⟩
  | @insert i s hi ih =>
    let E := {x ∈ D | ∀ j ∈ s, 0 ≤ g j x}
    have he : E ⊆ D := fun _ h ↦ h.1
    have hc : Convex ℝ E := by
      intro x hx y hy a b ha hb' hab
      refine ⟨hf.1 hx.1 hy.1 ha hb' hab, fun j hj ↦ ?_⟩
      exact le_trans (add_nonneg (mul_nonneg ha (hx.2 j hj)) (mul_nonneg hb' (hy.2 j hj)))
        ((hg j).2 hx.1 hy.1 ha hb' hab)
    have hE : z ∈ E := ⟨hz, fun j _ ↦ (hpos j).le⟩
    obtain ⟨a, ha, ht⟩ := one_price (hf.subset he hc) ((hg i).subset he hc) hE (hpos i)
      (u := u) (fun x hx k ↦ hb x hx.1 (by
        simp only [Finset.mem_insert, forall_eq_or_imp]
        exact ⟨k, hx.2⟩))
    obtain ⟨p, hp, h⟩ := ih (hf.add ((hg i).smul ha)) (fun x hx k ↦ ht x ⟨hx, k⟩)
    refine ⟨Function.update p i a, fun j ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases k : j = i
      · subst j; simpa using ha
      · simpa [k] using hp j
    · rw [Finset.sum_insert hi, Function.update_self]
      have heq : ∑ j ∈ s, Function.update p i a j * g j x = ∑ j ∈ s, p j * g j x :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]
      rw [heq, ← add_assoc]
      exact h x hx

variable [Fintype I] (P : ConstrainedProgram X I Empty)

/-- Slater necessity on a retained domain. Prices make the Lagrangian maximal
on all of D, including plans that violate the priced inequalities. -/
theorem exists_prices_of_slater (hf : ConcaveOn ℝ D P.objective)
    (hg : ∀ i, ConcaveOn ℝ D (P.ineq i))
    (strict : ∃ z ∈ D, ∀ i, 0 < P.ineq i z)
    {x : X} (hx : x ∈ D ∩ P.feasible) (best : IsMaxOn P.objective (D ∩ P.feasible) x) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, p i * P.ineq i x = 0) ∧
      IsMaxOn (P.lagrangian p 0) D x := by
  obtain ⟨z, hz, hs⟩ := strict
  obtain ⟨p, hp, h⟩ := price_finite Finset.univ P.ineq hf hg hz hs
    (u := P.objective x) (fun y hy k ↦ best
      (show y ∈ D ∩ P.feasible from ⟨hy, fun i ↦ k i (Finset.mem_univ i), nofun⟩))
  have hn := fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg (hp i) (hx.2.1 i)
  have he : ∑ i, p i * P.ineq i x = 0 :=
    le_antisymm (by linarith [h x hx.1]) (Finset.sum_nonneg hn)
  have cs : ∀ i, p i * P.ineq i x = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hn).mp he i (Finset.mem_univ i)
  refine ⟨p, hp, cs, fun y hy ↦ ?_⟩
  change P.lagrangian p 0 y ≤ P.lagrangian p 0 x
  rw [P.lagrangian_eq_objective 0 cs hx.2]
  simpa [lagrangian] using h y hy

/-- Strong duality with an attained primal solution. The dual minimizes real
upper bounds on the Lagrangian, avoiding suprema of unbounded objectives. -/
theorem strong_duality_of_slater (hf : ConcaveOn ℝ D P.objective)
    (hg : ∀ i, ConcaveOn ℝ D (P.ineq i))
    (strict : ∃ z ∈ D, ∀ i, 0 < P.ineq i z)
    {x : X} (hx : x ∈ D ∩ P.feasible) (best : IsMaxOn P.objective (D ∩ P.feasible) x) :
    IsLeast {u : ℝ | ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧
      ∀ y ∈ D, P.lagrangian p 0 y ≤ u} (P.objective x) := by
  obtain ⟨p, hp, cs, hm⟩ := P.exists_prices_of_slater hf hg strict hx best
  refine ⟨⟨p, hp, fun y hy ↦ ?_⟩, ?_⟩
  · exact (show P.lagrangian p 0 y ≤ P.lagrangian p 0 x from hm hy).trans_eq
      (P.lagrangian_eq_objective 0 cs hx.2)
  · rintro u ⟨q, hq, h⟩
    exact (P.objective_le_lagrangian 0 hq hx.2).trans (h x hx.1)

/-- A compact feasible region and continuous objective supply primal attainment.
Neither the retained domain nor the price space needs to be compact. -/
theorem exists_saddle_of_slater [TopologicalSpace X]
    (hf : ConcaveOn ℝ D P.objective) (hg : ∀ i, ConcaveOn ℝ D (P.ineq i))
    (strict : ∃ z ∈ D, ∀ i, 0 < P.ineq i z)
    (hc : IsCompact (D ∩ P.feasible)) (ho : ContinuousOn P.objective (D ∩ P.feasible)) :
    ∃ x ∈ D ∩ P.feasible, ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧
      (∀ y ∈ D, P.lagrangian p 0 y ≤ P.objective x) ∧
      ∀ q : I → ℝ, (∀ i, 0 ≤ q i) → P.objective x ≤ P.lagrangian q 0 x := by
  obtain ⟨z, hz, hs⟩ := strict
  obtain ⟨x, hx, best⟩ := hc.exists_isMaxOn ⟨z, hz, fun i ↦ (hs i).le, nofun⟩ ho
  obtain ⟨p, hp, h⟩ := (P.strong_duality_of_slater hf hg ⟨z, hz, hs⟩ hx best).1
  exact ⟨x, hx, p, hp, h, fun _ hq ↦ P.objective_le_lagrangian 0 hq hx.2⟩

end MathEconLib.Optimization.ConstrainedProgram
