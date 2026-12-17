/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
public import MathEconLib.GameTheory.Strategic.Potential
import Mathlib.Tactic.Linarith

/-!
# Exact potentials as potentials of the deviation quiver

The deviation quiver of a strategic game has the action profiles as vertices and one arrow for
each unilateral deviation. Weight each arrow by the deviator's payoff change. A function `φ` on
profiles is an exact potential for the game exactly when it is a potential for these weights in
the sense of `Quiver.hasNoNegativeCycle_iff_exists_potential`, that is, when `φ t - φ s` is at most
the weight of every arrow `s ⟶ t`. One inequality per arrow suffices because every deviation can
be undone by a deviation of the same player whose weight is the opposite.

With finitely many players, a deviation path leads from any profile to any other, so the deviation
quiver is strongly connected. The game then has an exact potential exactly when no closed path of
the deviation quiver has negative weight. Rochet's cyclic monotonicity theorem
(`MathEconLib.Mechanism.CyclicMonotonicity`) is the same theorem on the complete quiver of an
agent's types, so the two characterizations are cases of one statement about weighted paths.

## Main definitions

* `StrategicGame.DeviationQuiver A`: the quiver on the action profiles of `A` whose arrows are
  unilateral deviations.
* `StrategicGame.DeviationQuiver.weight G`: the deviator's payoff change in `G` along an arrow.
* `StrategicGame.DeviationPath.toPath a γ`: the path of the deviation quiver that follows the
  deviation path `γ` from `a`.

## Main statements

* `StrategicGame.DeviationQuiver.addWeight_toPath`: the weight of `DeviationPath.toPath a γ` is
  `G.pathGain a γ`.
* `StrategicGame.DeviationQuiver.isStronglyConnected`: with finitely many players, the deviation
  quiver is strongly connected.
* `StrategicGame.DeviationQuiver.pathGain_nonneg`: without negative cycles, every closed deviation
  path has nonnegative gain.
* `StrategicGame.isExactPotential_iff_sub_le_weight`: exact potentials are the potentials of the
  deviation quiver.
* `StrategicGame.exists_isExactPotential_iff_hasNoNegativeCycle`: with finitely many players, a
  game has an exact potential exactly when its deviation quiver has no closed path of negative
  weight.

## Implementation notes

As for `DeviationPath`, an arrow may keep the deviator's action. Such an arrow is a loop of weight
zero, so it does not affect either side of the characterization. The vertices wrap the profiles,
as `Quiver.Complete` wraps its type, so that no quiver structure is put on the function type.

## References

Dov Monderer and Lloyd S. Shapley (1996), *Potential Games*, *Games and Economic Behavior*
**14**(1), 124–143, Theorem 2.8.
[DOI: 10.1006/game.1996.0044](https://doi.org/10.1006/game.1996.0044).

Jean-Charles Rochet (1987), *A necessary and sufficient condition for rationalizability in a
quasi-linear context*, *Journal of Mathematical Economics* **16**(2), 191–200.
[DOI: 10.1016/0304-4068(87)90007-3](https://doi.org/10.1016/0304-4068(87)90007-3).

## Tags

potential games, exact potential, deviation paths, negative cycle, cyclic monotonicity
-/

@[expose] public section

namespace MathEconLib.GameTheory.StrategicGame

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

/-- The deviation quiver on the action profiles of `A`. Its vertices wrap the profiles, and its
arrows are unilateral deviations. -/
structure DeviationQuiver (A : ι → Type*) where
  /-- The action profile at a vertex of the deviation quiver. -/
  profile : ∀ i, A i

namespace DeviationQuiver

/-- A unilateral deviation from the profile at `a` that leads to the profile at `b`. -/
structure Deviation (a b : DeviationQuiver A) where
  /-- The deviating player. -/
  player : ι
  /-- The deviator's new action. -/
  action : A player
  /-- The deviation leads from `a` to `b`. -/
  update_eq : Function.update a.profile player action = b.profile

instance : Quiver (DeviationQuiver A) := ⟨Deviation⟩

/-- Player `i` deviates from `a` to `s`. -/
def move (a : ∀ i, A i) (i : ι) (s : A i) :
    (mk a : DeviationQuiver A) ⟶ mk (Function.update a i s) :=
  ⟨i, s, rfl⟩

/-- The deviating player returns to their action at the source. -/
def reverse {a b : DeviationQuiver A} (e : a ⟶ b) : b ⟶ a :=
  ⟨Deviation.player e, a.profile (Deviation.player e), by
    rw [← Deviation.update_eq e, Function.update_idem, Function.update_eq_self]⟩

/-- The deviator's payoff change in `G` along an arrow. -/
def weight (G : StrategicGame ι A ℝ) {a b : DeviationQuiver A} (e : a ⟶ b) : ℝ :=
  G.payoff (Deviation.player e) b.profile - G.payoff (Deviation.player e) a.profile

@[simp] theorem weight_move (G : StrategicGame ι A ℝ) (a : ∀ i, A i) (i : ι) (s : A i) :
    weight G (move a i s) = G.payoff i (Function.update a i s) - G.payoff i a := rfl

@[simp] theorem weight_reverse (G : StrategicGame ι A ℝ) {a b : DeviationQuiver A} (e : a ⟶ b) :
    weight G (reverse e) = -weight G e := by
  simp only [weight, reverse]
  ring

end DeviationQuiver

open DeviationQuiver

/-- The path of the deviation quiver that follows the deviation path `γ` from `a`. -/
def DeviationPath.toPath :
    (a : ∀ i, A i) → (γ : DeviationPath A) →
      Quiver.Path (DeviationQuiver.mk a) (DeviationQuiver.mk (γ.endpoint a))
  | _, [] => .nil
  | a, m :: γ => (move a m.1 m.2).toPath.comp (toPath (Function.update a m.1 m.2) γ)

namespace DeviationQuiver

/-- The weight of the path that follows `γ` is the gain of `γ`. -/
@[simp] theorem addWeight_toPath (G : StrategicGame ι A ℝ) (a : ∀ i, A i) (γ : DeviationPath A) :
    (DeviationPath.toPath a γ).addWeight (weight G) = G.pathGain a γ := by
  induction γ generalizing a with
  | nil =>
    change (Quiver.Path.nil : Quiver.Path (DeviationQuiver.mk a) _).addWeight (weight G) = 0
    exact Quiver.Path.addWeight_nil _ _
  | cons m γ ih =>
    change ((move a m.1 m.2).toPath.comp
      (DeviationPath.toPath (Function.update a m.1 m.2) γ)).addWeight (weight G) = _
    rw [Quiver.Path.addWeight_comp, ih]
    simp [Quiver.Hom.toPath, pathGain]

/-- With finitely many players, the deviation quiver is strongly connected. -/
theorem isStronglyConnected [Finite ι] : Quiver.IsStronglyConnected (DeviationQuiver A) := by
  rintro ⟨a⟩ ⟨b⟩
  obtain ⟨γ, rfl⟩ := DeviationPath.exists_endpoint_eq a b
  exact ⟨DeviationPath.toPath a γ⟩

/-- Without negative cycles, every closed deviation path has nonnegative gain. -/
theorem pathGain_nonneg {G : StrategicGame ι A ℝ}
    (h : Quiver.HasNoNegativeCycle (V := DeviationQuiver A) (weight G)) {a : ∀ i, A i}
    {γ : DeviationPath A} (hγ : DeviationPath.endpoint a γ = a) : 0 ≤ G.pathGain a γ := by
  have key : ∀ b (p : Quiver.Path (mk a) (mk b)), b = a → 0 ≤ p.addWeight (weight G) := by
    rintro b p rfl
    exact h p
  simpa using key _ (DeviationPath.toPath a γ) hγ

end DeviationQuiver

/-- Exact potentials are the potentials of the deviation quiver: `φ` is an exact potential for `G`
exactly when, along every arrow, the change in `φ` is at most the deviator's payoff change. -/
theorem isExactPotential_iff_sub_le_weight {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ} :
    G.IsExactPotential φ ↔
      ∀ {a b : DeviationQuiver A} (e : a ⟶ b), φ b.profile - φ a.profile ≤ weight G e := by
  refine ⟨fun hφ ↦ ?_, fun h a i s ↦ ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ ⟨i, s, h⟩
    dsimp only at h
    subst h
    exact (hφ a i s).symm.le
  · have h₁ := h (move a i s)
    have h₂ := h (reverse (move a i s))
    rw [weight_reverse, weight_move] at h₂
    rw [weight_move] at h₁
    dsimp only at h₁ h₂
    linarith

/-- With finitely many players, a game has an exact potential exactly when no closed path of its
deviation quiver has negative weight, when each arrow is weighted by the deviator's payoff
change. -/
theorem exists_isExactPotential_iff_hasNoNegativeCycle [Finite ι] (G : StrategicGame ι A ℝ) :
    (∃ φ, G.IsExactPotential φ) ↔
      Quiver.HasNoNegativeCycle (V := DeviationQuiver A) (weight G) := by
  rw [Quiver.hasNoNegativeCycle_iff_exists_potential isStronglyConnected]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨fun a ↦ φ a.profile, isExactPotential_iff_sub_le_weight.1 hφ⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨fun a ↦ ψ (DeviationQuiver.mk a), isExactPotential_iff_sub_le_weight.2 fun e ↦ hψ e⟩

end MathEconLib.GameTheory.StrategicGame
