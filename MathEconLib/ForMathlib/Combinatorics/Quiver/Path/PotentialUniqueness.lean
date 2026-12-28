/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith

/-!
# Extremal potentials and uniqueness

Let `w` weight the arrows of a strongly connected quiver by real numbers, with no closed path of
negative weight, and fix an anchor `a`. Write `d s t` for `Quiver.pathPotential w s t`, the infimum
of the weights of the paths from `s` to `t`. Among the potentials that vanish at `a`, the function
`t ↦ d a t` is the largest and `t ↦ -d t a` is the smallest. Their convex combinations are
potentials too, so the values at `t` of these potentials fill the interval `[-d t a, d a t]`.

It follows that the potential vanishing at `a` is unique exactly when `d a t + d t a = 0` for every
`t`. Equivalently, any two potentials differ by a constant.

## Main statements

* `Quiver.HasNoNegativeCycle.neg_pathPotential_sub_le`: `t ↦ -d t a` satisfies the constraint of
  an arrow whose source is reachable from the anchor and whose target can return to it.
* `Quiver.neg_pathPotential_le`: every potential, normalized at the anchor, lies above `t ↦ -d t a`.
* `Quiver.HasNoNegativeCycle.exists_potential_eq_iff`: the values at `t` of the potentials that
  vanish at `a` are exactly those in `[-d t a, d a t]`.
* `Quiver.HasNoNegativeCycle.existsUnique_potential_iff`: exactly one potential vanishes at `a` if
  and only if `d a t + d t a = 0` for every `t`.
* `Quiver.HasNoNegativeCycle.forall_potential_eq_add_const_iff`: the same criterion characterizes
  uniqueness of potentials up to an additive constant.

## Tags

shortest path, potential, negative cycle, difference constraints, uniqueness
-/

@[expose] public section

namespace Quiver

variable {V : Type*} [Quiver V] {w : ∀ {i j : V}, (i ⟶ j) → ℝ}

/-- Every potential, normalized at the anchor `a`, lies above the negative of the path potential
back to `a`. -/
theorem neg_pathPotential_le {φ : V → ℝ} (hφ : ∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e)
    {a t : V} [Nonempty (Path t a)] : -pathPotential w t a ≤ φ t - φ a := by
  linarith [le_pathPotential hφ (a := t) (t := a)]

namespace HasNoNegativeCycle

variable (h : HasNoNegativeCycle w)
include h

/-- The negative of the path potential back to the anchor satisfies the constraint of an arrow
`e : s ⟶ t` when some path leads from the anchor to `s` and some path returns from `t` to the
anchor. -/
theorem neg_pathPotential_sub_le {a s t : V} [Nonempty (Path t a)] (q : Path a s) (e : s ⟶ t) :
    -pathPotential w t a - -pathPotential w s a ≤ w e := by
  have : pathPotential w s a - w e ≤ pathPotential w t a := le_ciInf fun p ↦ by
    have := h.pathPotential_le q (e.toPath.comp p)
    simp only [Path.addWeight_comp, Hom.toPath, Path.addWeight_cons, Path.addWeight_nil,
      zero_add] at this
    linarith
  linarith

/-- On a strongly connected quiver without negative cycles, some potential vanishes at `a` and
takes the value `c` at `t` exactly when `c` lies between the negative of the path potential from
`t` to `a` and the path potential from `a` to `t`. -/
theorem exists_potential_eq_iff (hV : IsStronglyConnected V) (a t : V) (c : ℝ) :
    (∃ φ : V → ℝ, (∀ {x y : V} (e : x ⟶ y), φ y - φ x ≤ w e) ∧ φ a = 0 ∧ φ t = c) ↔
      c ∈ Set.Icc (-pathPotential w t a) (pathPotential w a t) := by
  have := hV a
  have := fun x ↦ hV x a
  constructor
  · rintro ⟨φ, hφ, ha, rfl⟩
    have hl := neg_pathPotential_le hφ (a := a) (t := t)
    have hu := le_pathPotential hφ (a := a) (t := t)
    rw [ha, sub_zero] at hl hu
    exact ⟨hl, hu⟩
  · intro hc
    rw [← segment_eq_Icc (hc.1.trans hc.2)] at hc
    obtain ⟨α, β, hα, hβ, hαβ, hc⟩ := hc
    refine ⟨fun x ↦ α * -pathPotential w x a + β * pathPotential w a x, fun {x y} e ↦ ?_, ?_, hc⟩
    · have hl := mul_le_mul_of_nonneg_left (h.neg_pathPotential_sub_le (hV a x).some e) hα
      have hu := mul_le_mul_of_nonneg_left (h.pathPotential_sub_le (hV y a).some e) hβ
      have hw : α * w e + β * w e = w e := by rw [← add_mul, hαβ, one_mul]
      linarith
    · simp [h.pathPotential_self a]

/-- On a strongly connected quiver without negative cycles, potentials are unique up to an
additive constant exactly when the path potentials from `a` to `t` and back sum to zero for
every `t`. -/
theorem forall_potential_eq_add_const_iff (hV : IsStronglyConnected V) (a : V) :
    (∀ φ ψ : V → ℝ, (∀ {x y : V} (e : x ⟶ y), φ y - φ x ≤ w e) →
        (∀ {x y : V} (e : x ⟶ y), ψ y - ψ x ≤ w e) → ∃ c, ∀ t, φ t = ψ t + c) ↔
      ∀ t, pathPotential w a t + pathPotential w t a = 0 := by
  have := hV a
  have := fun x ↦ hV x a
  constructor
  · intro H t
    obtain ⟨c, hc⟩ := H (pathPotential w a) (fun x ↦ -pathPotential w x a)
      (fun {x y} e ↦ h.pathPotential_sub_le (hV y a).some e)
      (fun {x y} e ↦ h.neg_pathPotential_sub_le (hV a x).some e)
    have ha := hc a
    have ht := hc t
    simp only [h.pathPotential_self a] at ha
    linarith
  · intro H φ ψ hφ hψ
    refine ⟨φ a - ψ a, fun t ↦ ?_⟩
    linarith [H t, neg_pathPotential_le hφ (a := a) (t := t), le_pathPotential hφ (a := a) (t := t),
      neg_pathPotential_le hψ (a := a) (t := t), le_pathPotential hψ (a := a) (t := t)]

/-- On a strongly connected quiver without negative cycles, exactly one potential vanishes at `a`
if and only if the path potentials from `a` to `t` and back sum to zero for every `t`. -/
theorem existsUnique_potential_iff (hV : IsStronglyConnected V) (a : V) :
    (∃! φ : V → ℝ, (∀ {x y : V} (e : x ⟶ y), φ y - φ x ≤ w e) ∧ φ a = 0) ↔
      ∀ t, pathPotential w a t + pathPotential w t a = 0 := by
  have := hV a
  have := fun x ↦ hV x a
  have hu : ∀ {x y : V} (e : x ⟶ y), pathPotential w a y - pathPotential w a x ≤ w e :=
    fun {x y} e ↦ h.pathPotential_sub_le (hV y a).some e
  constructor
  · intro H t
    have := congrFun (H.unique ⟨hu, h.pathPotential_self a⟩
      (y₂ := fun x ↦ -pathPotential w x a)
      ⟨fun {x y} e ↦ h.neg_pathPotential_sub_le (hV a x).some e,
        by simp [h.pathPotential_self a]⟩) t
    linarith
  · intro H
    refine ⟨pathPotential w a, ⟨hu, h.pathPotential_self a⟩, fun φ ⟨hφ, ha⟩ ↦ funext fun t ↦ ?_⟩
    linarith [H t, neg_pathPotential_le hφ (a := a) (t := t), le_pathPotential hφ (a := a) (t := t)]

end HasNoNegativeCycle

end Quiver

end
