/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Potentials from walks without negative cycles

A weight `w : α → α → ℝ` on the complete directed graph on `α` admits a potential
`φ : α → ℝ` with `φ t - φ s ≤ w s t` for every edge exactly when every closed walk has
nonnegative total weight. The potential can be taken to be the infimum of walk weights from a
fixed anchor. No finiteness or countability of `α` is assumed: walks are finite lists, and the
return edge to the anchor bounds every walk weight from below.

## Main definitions

* `walkEnd a l`: the vertex reached after starting at `a` and visiting `l` in order.
* `walkWeight w a l`: the total weight of that walk, counting the edge out of `a`.
* `HasNoNegativeCycle w`: every closed walk has nonnegative weight.
* `walkPotential w a`: the infimum of walk weights from `a`.

## Main statements

* `HasNoNegativeCycle.walkPotential_sub_le`: the walk potential satisfies every edge
  constraint.
* `HasNoNegativeCycle.neg_le_walkPotential`, `HasNoNegativeCycle.walkPotential_le`: the
  return-edge and direct-edge bounds.
* `le_walkPotential`: every potential normalized at the anchor lies below the walk potential.
* `hasNoNegativeCycle_iff_exists_potential`: potentials exist exactly when no closed walk has
  negative weight.

## Implementation notes

The material is ported from the standalone Rochet formalization at
https://github.com/Arthur742Ramos/rochet-cyclic-monotonicity-lean (commit `88171ba`).

## Tags

shortest path, potential, negative cycle, difference constraints
-/

@[expose] public section

variable {α : Type*}

/-- The vertex reached after starting at `a` and then visiting the vertices of `l` in order. -/
def walkEnd : α → List α → α
  | a, [] => a
  | _, t :: l => walkEnd t l

/-- The total weight of the walk that starts at `a` and then visits the vertices of `l` in order,
including the edge out of `a`. -/
def walkWeight (w : α → α → ℝ) : α → List α → ℝ
  | _, [] => 0
  | a, t :: l => w a t + walkWeight w t l

/-- Every finite closed walk in the complete directed graph on `α`, with repeated vertices
allowed, has nonnegative total weight under `w`. -/
def HasNoNegativeCycle (w : α → α → ℝ) : Prop :=
  ∀ a l, walkEnd a l = a → 0 ≤ walkWeight w a l

/-- The infimum of the weights of finite walks from `a` to `t`. Under `HasNoNegativeCycle w` this
set is nonempty and bounded below by `-w t a`, so the infimum is a genuine greatest lower bound. -/
noncomputable def walkPotential (w : α → α → ℝ) (a t : α) : ℝ :=
  sInf {x | ∃ l, walkEnd a l = t ∧ walkWeight w a l = x}

variable {w : α → α → ℝ}

@[simp] theorem walkEnd_nil (a : α) : walkEnd a [] = a := rfl

@[simp] theorem walkEnd_cons (a t : α) (l : List α) : walkEnd a (t :: l) = walkEnd t l := rfl

@[simp] theorem walkWeight_nil (w : α → α → ℝ) (a : α) : walkWeight w a [] = 0 := rfl

@[simp] theorem walkWeight_cons (w : α → α → ℝ) (a t : α) (l : List α) :
    walkWeight w a (t :: l) = w a t + walkWeight w t l := rfl

theorem walkEnd_append (a : α) (l l' : List α) :
    walkEnd a (l ++ l') = walkEnd (walkEnd a l) l' := by
  induction l generalizing a with
  | nil => rfl
  | cons t l ih => exact ih t

theorem walkWeight_append (w : α → α → ℝ) (a : α) (l l' : List α) :
    walkWeight w a (l ++ l') = walkWeight w a l + walkWeight w (walkEnd a l) l' := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => simp [ih, add_assoc]

/-- A potential bounds the weight of every walk below by its change along the walk. -/
theorem sub_le_walkWeight {φ : α → ℝ} (hφ : ∀ s t, φ t - φ s ≤ w s t) (a : α) (l : List α) :
    φ (walkEnd a l) - φ a ≤ walkWeight w a l := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih =>
    have h₁ := hφ a t
    have h₂ := ih t
    simp only [walkEnd_cons, walkWeight_cons]
    linarith

/-- A function with `φ t - φ s ≤ w s t` on every edge rules out negative closed walks. -/
theorem hasNoNegativeCycle_of_potential {φ : α → ℝ} (hφ : ∀ s t, φ t - φ s ≤ w s t) :
    HasNoNegativeCycle w := by
  intro a l hl
  simpa [hl] using sub_le_walkWeight hφ a l

private theorem walkWeights_nonempty (w : α → α → ℝ) (a t : α) :
    {x | ∃ l, walkEnd a l = t ∧ walkWeight w a l = x}.Nonempty :=
  ⟨w a t, [t], rfl, by simp⟩

namespace HasNoNegativeCycle

variable (h : HasNoNegativeCycle w)
include h

private theorem neg_le_of_mem (a t : α) :
    ∀ x ∈ {x | ∃ l, walkEnd a l = t ∧ walkWeight w a l = x}, -w t a ≤ x := by
  rintro x ⟨l, hl, rfl⟩
  have hc := h a (l ++ [a]) (by simp [walkEnd_append])
  rw [walkWeight_append, hl] at hc
  simp only [walkWeight_cons, walkWeight_nil, add_zero] at hc
  linarith

private theorem walkWeights_bddBelow (a t : α) :
    BddBelow {x | ∃ l, walkEnd a l = t ∧ walkWeight w a l = x} :=
  ⟨-w t a, h.neg_le_of_mem a t⟩

/-- The walk potential vanishes at its anchor. -/
theorem walkPotential_self (a : α) : walkPotential w a a = 0 :=
  le_antisymm (csInf_le (h.walkWeights_bddBelow a a) ⟨[], rfl, rfl⟩)
    (le_csInf (walkWeights_nonempty w a a) fun _ ⟨l, hl, hx⟩ ↦ hx ▸ h a l hl)

/-- The walk potential satisfies the constraint of every edge. -/
theorem walkPotential_sub_le (a s t : α) :
    walkPotential w a t - walkPotential w a s ≤ w s t := by
  have : walkPotential w a t - w s t ≤ walkPotential w a s := by
    refine le_csInf (walkWeights_nonempty w a s) ?_
    rintro x ⟨l, hl, rfl⟩
    have hle : walkPotential w a t ≤ walkWeight w a l + w s t :=
      csInf_le (h.walkWeights_bddBelow a t)
        ⟨l ++ [t], by simp [walkEnd_append], by simp [walkWeight_append, hl]⟩
    linarith
  linarith

/-- The return edge to the anchor bounds the walk potential below. -/
theorem neg_le_walkPotential (a t : α) : -w t a ≤ walkPotential w a t :=
  le_csInf (walkWeights_nonempty w a t) (h.neg_le_of_mem a t)

/-- The direct edge from the anchor bounds the walk potential above. -/
theorem walkPotential_le (a t : α) : walkPotential w a t ≤ w a t :=
  csInf_le (h.walkWeights_bddBelow a t) ⟨[t], rfl, by simp⟩

end HasNoNegativeCycle

/-- Every potential, normalized at the anchor, lies below the walk potential. -/
theorem le_walkPotential {φ : α → ℝ} (hφ : ∀ s t, φ t - φ s ≤ w s t) (a t : α) :
    φ t - φ a ≤ walkPotential w a t :=
  le_csInf (walkWeights_nonempty w a t) fun _ ⟨l, hl, hx⟩ ↦
    hx ▸ hl ▸ sub_le_walkWeight hφ a l

/-- A weight admits a potential exactly when no closed walk has negative weight. -/
theorem hasNoNegativeCycle_iff_exists_potential :
    HasNoNegativeCycle w ↔ ∃ φ : α → ℝ, ∀ s t, φ t - φ s ≤ w s t := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hφ⟩ ↦ hasNoNegativeCycle_of_potential hφ⟩
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim⟩
  · exact ⟨walkPotential w a, h.walkPotential_sub_le a⟩

end
