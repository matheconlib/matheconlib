/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib

/-!
# Conditional expectations through the public import

Compile-time pins for the three conditional-expectation lemmas of
`MathEconLib.Probability.FinDist.ConditionalExpect`, reached only through the public root
`MathEconLib`. Each pin states its lemma for an arbitrary real module `V`, so narrowing a
module-valued signature, or dropping a lemma from the public export, fails the build. The uniform
event-mass lemma is pinned too. The final examples instantiate `V` at a coordinate space and
compose the lemmas with the inherited linearity of `FinDist.expect`.
-/

open MathEconLib.Probability

variable {α : Type*} [Fintype α] {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-! ### Pins with module-valued signatures -/

example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    (f : α → V) :
    (d.conditionalOn e hpos).expect f =
      (d.probEvent e)⁻¹ • ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ e), d x • f x :=
  FinDist.expect_conditionalOn d e hpos f

example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    {f : α → V} {c : V} (hf : ∀ x ∈ e, f x = c) :
    (d.conditionalOn e hpos).expect f = c :=
  FinDist.expect_conditionalOn_of_forall_mem d e hpos hf

example [Nonempty α] (e : Set α) [DecidablePred (· ∈ e)]
    (hpos : 0 < (FinDist.uniform : FinDist α).probEvent e) (f : α → V) :
    ((FinDist.uniform : FinDist α).conditionalOn e hpos).expect f =
      ((Finset.univ.filter (fun x : α ↦ x ∈ e)).card : ℝ)⁻¹ •
        ∑ x ∈ Finset.univ.filter (fun x : α ↦ x ∈ e), f x :=
  FinDist.expect_conditionalOn_uniform e hpos f

example [Nonempty α] (e : Set α) [DecidablePred (· ∈ e)] :
    (FinDist.uniform : FinDist α).probEvent e =
      ((Finset.univ.filter (fun x : α ↦ x ∈ e)).card : ℝ) / Fintype.card α :=
  FinDist.probEvent_uniform e

open MathEconLib.Auction.Affiliation in
example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (he : 0 < d.probEvent e)
    (g : α → ℝ) :
    (d.conditionalOn e he).expect g = condExpOn (⇑d) g (Finset.univ.filter (· ∈ e)) :=
  expect_conditionalOn_eq_condExpOn d e he g

/-! ### Client uses -/

open MathEconLib.Auction.Affiliation in
/-- A positive coordinate marginal gives a posterior with the coordinate conditional masses
and the weighted conditional payoff on that fiber. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (d : FinDist (∀ i, β i)) (i : ι) (b : β i) (hb : 0 < d.marginalD i b)
    (g : (∀ i, β i) → ℝ) :
    let E : Set (∀ j, β j) := {y | y i = b}
    let hE : 0 < d.probEvent E := by simpa only [E, FinDist.probEvent_coordFiber] using hb
    let p := d.conditionalOn E hE
    (∀ x, p x = d.condProbD i b x) ∧
      p.expect g = condExpOn (⇑d) g (Finset.univ.filter (· ∈ E)) := by
  dsimp only
  exact ⟨fun x ↦ d.conditionalOn_apply _ _ x, expect_conditionalOn_eq_condExpOn d _ _ g⟩

/-- The module instances resolve at a vector-valued outcome through the public import. -/
example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    (f : α → Fin 2 → ℝ) (c : Fin 2 → ℝ) (hf : ∀ x ∈ e, f x = c) :
    (d.conditionalOn e hpos).expect f = c :=
  FinDist.expect_conditionalOn_of_forall_mem d e hpos hf

/-- Adding a term that is constant on the event shifts the conditional expectation by that
constant, combining the constant-on-event lemma with `FinDist.expect_add`. -/
example (d : FinDist α) (e : Set α) [DecidablePred (· ∈ e)] (hpos : 0 < d.probEvent e)
    (f g : α → V) (c : V) (hg : ∀ x ∈ e, g x = c) :
    (d.conditionalOn e hpos).expect (fun x ↦ f x + g x) =
      (d.conditionalOn e hpos).expect f + c := by
  change (d.conditionalOn e hpos).expect (f + g) = _
  rw [FinDist.expect_add, FinDist.expect_conditionalOn_of_forall_mem d e hpos hg]
