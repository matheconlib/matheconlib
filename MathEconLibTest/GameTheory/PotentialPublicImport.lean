/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

import MathEconLib

/-!
# Exact potential games: public API pins

These checks import only the `MathEconLib` umbrella, so they fail if the umbrella stops exporting
the potential-game layer. Each pin restates a public declaration with its full type and proves it
by the declaration itself. The definitions are also pinned by their unfoldings and defining
equations.
-/

set_option linter.privateModule false

open MathEconLib.GameTheory MathEconLib.GameTheory.StrategicGame

universe u v w


example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι],
    StrategicGame ι A ℝ → ((∀ i, A i) → ℝ) → Prop :=
  @IsExactPotential

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (φ : (∀ i, A i) → ℝ) :
    G.IsExactPotential φ ↔ ∀ (a : ∀ i, A i) (i : ι) (s : A i),
      G.payoff i (Function.update a i s) - G.payoff i a = φ (Function.update a i s) - φ a :=
  Iff.rfl

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {φ : (∀ i, A i) → ℝ}, G.IsExactPotential φ → ∀ {a : ∀ i, A i},
      G.IsNash a ↔ ∀ i s, φ (Function.update a i s) ≤ φ a :=
  @IsExactPotential.isNash_iff

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {φ : (∀ i, A i) → ℝ}, G.IsExactPotential φ → ∀ {a : ∀ i, A i},
      IsMaxOn φ Set.univ a → G.IsNash a :=
  @IsExactPotential.isNash_of_isMaxOn

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {φ : (∀ i, A i) → ℝ}, G.IsExactPotential φ → ∀ {B : ι → Type w} (κ : ∀ i, B i → A i),
      (G.comapActions κ).IsExactPotential fun b ↦ φ fun i ↦ κ i (b i) :=
  @IsExactPotential.comapActions

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {φ : (∀ i, A i) → ℝ} [Finite ι], G.IsExactPotential φ → ∀ {ψ : (∀ i, A i) → ℝ},
      G.IsExactPotential ψ → ∃ c : ℝ, ∀ a, φ a = ψ a + c :=
  @IsExactPotential.exists_const_eq

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] [Finite ι] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ},
      G.IsExactPotential φ → ∃ a, G.IsNash a :=
  @exists_isNash_of_isExactPotential

example {ι : Type u} (A : ι → Type v) : DeviationPath A = List (Σ i, A i) := rfl

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι],
    (∀ i, A i) → DeviationPath A → ∀ i, A i :=
  @DeviationPath.endpoint

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (a : ∀ i, A i) (m : Σ i, A i)
    (γ : DeviationPath A) :
    DeviationPath.endpoint a [] = a ∧
      DeviationPath.endpoint a (m :: γ) = DeviationPath.endpoint (Function.update a m.1 m.2) γ :=
  ⟨rfl, rfl⟩

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι],
    (∀ i, A i) → DeviationPath A → List (∀ i, A i) :=
  @DeviationPath.vertices

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (a : ∀ i, A i) (m : Σ i, A i)
    (γ : DeviationPath A) :
    DeviationPath.vertices a [] = [a] ∧
      DeviationPath.vertices a (m :: γ) =
        a :: DeviationPath.vertices (Function.update a m.1 m.2) γ :=
  ⟨rfl, rfl⟩

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] [Finite ι] (a b : ∀ i, A i),
    ∃ γ : DeviationPath A, γ.endpoint a = b :=
  @DeviationPath.exists_endpoint_eq

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι],
    StrategicGame ι A ℝ → (∀ i, A i) → DeviationPath A → ℝ :=
  @pathGain

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (G : StrategicGame ι A ℝ) (a : ∀ i, A i)
    (m : Σ i, A i) (γ : DeviationPath A) :
    G.pathGain a [] = 0 ∧
      G.pathGain a (m :: γ) = G.payoff m.1 (Function.update a m.1 m.2) - G.payoff m.1 a +
        G.pathGain (Function.update a m.1 m.2) γ :=
  ⟨rfl, rfl⟩

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {φ : (∀ i, A i) → ℝ}, G.IsExactPotential φ → ∀ (a : ∀ i, A i) (γ : DeviationPath A),
      G.pathGain a γ = φ (γ.endpoint a) - φ a :=
  @IsExactPotential.pathGain_eq

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι], StrategicGame ι A ℝ → Prop :=
  @RectangleCondition

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (G : StrategicGame ι A ℝ) :
    G.RectangleCondition ↔ ∀ (a : ∀ i, A i) (i j : ι), i ≠ j → ∀ (s : A i) (t : A j),
      G.payoff i (Function.update a i s) - G.payoff i a +
        (G.payoff j (Function.update (Function.update a i s) j t) -
          G.payoff j (Function.update a i s)) +
        (G.payoff i (Function.update a j t) -
          G.payoff i (Function.update (Function.update a i s) j t)) +
        (G.payoff j a - G.payoff j (Function.update a j t)) = 0 :=
  Iff.rfl

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] [Finite ι] {G : StrategicGame ι A ℝ},
    G.RectangleCondition → ∃ φ, G.IsExactPotential φ :=
  @RectangleCondition.exists_isExactPotential

/-- Monderer and Shapley (1996), Theorem 2.8 and Corollary 2.9. -/
example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] [Finite ι] (G : StrategicGame ι A ℝ),
    List.TFAE [∃ φ, G.IsExactPotential φ,
      ∀ a (γ : DeviationPath A), γ.endpoint a = a → G.pathGain a γ = 0,
      ∀ a (γ : DeviationPath A), γ.endpoint a = a → (γ.vertices a).dropLast.Nodup →
        G.pathGain a γ = 0,
      ∀ a (γ : DeviationPath A), γ.endpoint a = a → (γ.vertices a).dropLast.Nodup →
        γ.length = 4 → G.pathGain a γ = 0,
      G.RectangleCondition] :=
  @exists_isExactPotential_tfae

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] [Finite ι] (G : StrategicGame ι A ℝ),
    (∃ φ, G.IsExactPotential φ) ↔ G.RectangleCondition :=
  @exists_isExactPotential_iff_rectangleCondition

/-! ### The deviation quiver -/

example {ι : Type u} (A : ι → Type v) (a : DeviationQuiver A) : a = ⟨a.profile⟩ := rfl

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (a b : DeviationQuiver A) :
    (a ⟶ b) = DeviationQuiver.Deviation a b :=
  rfl

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] {a b : DeviationQuiver A}
    (e : DeviationQuiver.Deviation a b) :
    Function.update a.profile e.player e.action = b.profile :=
  e.update_eq

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (a : ∀ i, A i) (i : ι) (s : A i) :
    DeviationQuiver.move a i s = ⟨i, s, rfl⟩ :=
  rfl

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (G : StrategicGame ι A ℝ)
    {a b : DeviationQuiver A} (e : a ⟶ b) :
    DeviationQuiver.weight G e =
      G.payoff (DeviationQuiver.Deviation.player e) b.profile -
        G.payoff (DeviationQuiver.Deviation.player e) a.profile :=
  rfl

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] (G : StrategicGame ι A ℝ)
    {a b : DeviationQuiver A} (e : a ⟶ b),
      DeviationQuiver.weight G (DeviationQuiver.reverse e) = -DeviationQuiver.weight G e :=
  @DeviationQuiver.weight_reverse

example {ι : Type u} {A : ι → Type v} [DecidableEq ι] (a : ∀ i, A i) (m : Σ i, A i)
    (γ : DeviationPath A) :
    DeviationPath.toPath a [] = .nil ∧
      DeviationPath.toPath a (m :: γ) =
        (DeviationQuiver.move a m.1 m.2).toPath.comp
          (DeviationPath.toPath (Function.update a m.1 m.2) γ) :=
  ⟨rfl, rfl⟩

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] (G : StrategicGame ι A ℝ)
    (a : ∀ i, A i) (γ : DeviationPath A),
      (DeviationPath.toPath a γ).addWeight (DeviationQuiver.weight G) = G.pathGain a γ :=
  @DeviationQuiver.addWeight_toPath

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] [Finite ι],
    Quiver.IsStronglyConnected (DeviationQuiver A) :=
  @DeviationQuiver.isStronglyConnected

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ},
    Quiver.HasNoNegativeCycle (V := DeviationQuiver A) (DeviationQuiver.weight G) →
      ∀ {a : ∀ i, A i} {γ : DeviationPath A}, DeviationPath.endpoint a γ = a →
        0 ≤ G.pathGain a γ :=
  @DeviationQuiver.pathGain_nonneg

example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {φ : (∀ i, A i) → ℝ}, G.IsExactPotential φ ↔
      ∀ {a b : DeviationQuiver A} (e : a ⟶ b),
        φ b.profile - φ a.profile ≤ DeviationQuiver.weight G e :=
  @isExactPotential_iff_sub_le_weight

/-- The bridge to the path potentials of `Quiver.hasNoNegativeCycle_iff_exists_potential`. -/
example : ∀ {ι : Type u} {A : ι → Type v} [DecidableEq ι] [Finite ι] (G : StrategicGame ι A ℝ),
    (∃ φ, G.IsExactPotential φ) ↔
      Quiver.HasNoNegativeCycle (V := DeviationQuiver A) (DeviationQuiver.weight G) :=
  @exists_isExactPotential_iff_hasNoNegativeCycle
