/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ComparativeStatics.Topkis
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# When are quotas complements?

A fleet chooses one plan `x` with catch requirements `d x ≤ q` under a bundle of species
quotas `q`. Include every available combination of trips as a plan if trips can be combined.
Profits are fixed across quota regimes. The model concerns operating value before paying
for quotas and abstracts from stock dynamics.

Nested catch requirements guarantee supermodular operating value even for nonmonotone
profits. Conversely, two incomparable gear profiles suffice to reverse the inequality
for a binary profit schedule. The converse assumes an idle option and quantifies only
over attained value functions. Its witness attains a maximum even on infinite menus.

Topkis (1998), *Supermodularity and Complementarity*, §2.7.2
([DOI](https://doi.org/10.1515/9781400822539)), studies preservation under maximization.
Here the plan space itself need not be a lattice. Ordering just the two chosen catch
bundles suffices. We then apply the product theorem in `ComparativeStatics.Topkis`.
-/

public section

namespace MathEconLib.ComparativeStatics.Quota

variable {X Q V : Type*} [Lattice Q] [AddCommMonoid V] [PartialOrder V]
  [IsOrderedCancelAddMonoid V]

/-- The less demanding optimizer fits both quotas and the other fits their join. -/
theorem supermodular_of_nested {d : X → Q} (hd : ∀ x y, d x ≤ d y ∨ d y ≤ d x)
    {profit : X → V} {v : Q → V}
    (hv : ∀ q, IsGreatest (profit '' {x | d x ≤ q}) (v q)) (s t : Q) :
    v s + v t ≤ v (s ⊔ t) + v (s ⊓ t) := by
  obtain ⟨x, hx, hxs⟩ := (hv s).1
  obtain ⟨y, hy, hyt⟩ := (hv t).1
  change d x ≤ s at hx
  change d y ≤ t at hy
  rw [← hxs, ← hyt]
  rcases hd x y with h | h
  · rw [add_comm (profit x)]
    exact add_le_add ((hv _).2 ⟨y, hy.trans le_sup_right, rfl⟩)
      ((hv _).2 ⟨x, le_inf hx (h.trans hy), rfl⟩)
  · exact add_le_add ((hv _).2 ⟨x, hx.trans le_sup_left, rfl⟩)
      ((hv _).2 ⟨y, le_inf (h.trans hx) hy, rfl⟩)

/-- A larger bycatch allowance raises the incremental value of target quota. -/
theorem increasingDifferences_of_nested {A B : Type*} [Lattice A] [Lattice B]
    {d : X → A × B} (hd : ∀ x y, d x ≤ d y ∨ d y ≤ d x)
    {profit : X → V} {v : A × B → V}
    (hv : ∀ q, IsGreatest (profit '' {x | d x ≤ q}) (v q))
    {a a' : A} {b b' : B} (ha : a ≤ a') (hb : b ≤ b') :
    v (a', b) + v (a, b') ≤ v (a', b') + v (a, b) :=
  increasingDifferences_of_supermodular_prod (supermodular_of_nested hd hv) ha hb

/-- With an always feasible plan, universal supermodularity for natural profits is
equivalent to nested requirements. Paying one for either of two incomparable plans
gives values one, one, one and zero at their quotas, join and meet respectively. -/
theorem forall_supermodular_iff_nested {d : X → Q} {idle : X} (hi : ∀ q, d idle ≤ q) :
    (∀ (profit : X → ℕ) (v : Q → ℕ),
      (∀ q, IsGreatest (profit '' {x | d x ≤ q}) (v q)) →
      ∀ s t, v s + v t ≤ v (s ⊔ t) + v (s ⊓ t)) ↔
    ∀ x y, d x ≤ d y ∨ d y ≤ d x := by
  classical
  refine ⟨fun h x y ↦ ?_, fun hd _ _ hv ↦ supermodular_of_nested hd hv⟩
  let profit : X → ℕ := fun z ↦ if z = x ∨ z = y then 1 else 0
  let v : Q → ℕ := fun q ↦ if d x ≤ q ∨ d y ≤ q then 1 else 0
  have hv (q : Q) : IsGreatest (profit '' {z | d z ≤ q}) (v q) := by
    constructor
    · by_cases hq : d x ≤ q ∨ d y ≤ q
      · rw [show v q = 1 from if_pos hq]
        rcases hq with hx | hy
        · exact ⟨x, hx, if_pos (Or.inl rfl)⟩
        · exact ⟨y, hy, if_pos (Or.inr rfl)⟩
      · refine ⟨idle, hi q, ?_⟩
        have hn : ¬(idle = x ∨ idle = y) := by
          rintro (rfl | rfl)
          · exact hq (.inl (hi q))
          · exact hq (.inr (hi q))
        exact (if_neg hn).trans (if_neg hq).symm
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hz' : z = x ∨ z = y
      · have hq : d x ≤ q ∨ d y ≤ q := by
          rcases hz' with rfl | rfl
          · exact .inl hz
          · exact .inr hz
        simp only [profit, v, if_pos hz', if_pos hq, le_refl]
      · rw [show profit z = 0 from if_neg hz']
        exact Nat.zero_le _
  by_contra hn
  have hm : ¬(d x ≤ d x ⊓ d y ∨ d y ≤ d x ⊓ d y) :=
    fun hq ↦ hn (hq.imp (fun hx ↦ hx.trans inf_le_right) (fun hy ↦ hy.trans inf_le_left))
  have bad := h profit v hv (d x) (d y)
  simp [v, hm, le_sup_left] at bad

end MathEconLib.ComparativeStatics.Quota
