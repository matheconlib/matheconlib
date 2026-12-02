/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Potential
public import MathEconLibExamples.GameTheory.MatchingPennies
import MathEconLib.Choice.Maximizers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact potential games: API pins and boundary examples

The potential-game layer is young, so its public API is pinned here rather than in
`ApiStability.lean`. Each pin restates a public declaration with its full type and proves it by the
declaration itself. The definitions are also pinned by their unfoldings and defining equations.

The boundary examples check where the hypotheses of the existence theorem and the characterization
matter:

* The library's matching pennies fails the rectangle condition at `(heads, heads)`, where the four
  payoff changes sum to `-8`, so it has no exact potential. The existence theorem reaches the same
  conclusion from `matchingPennies_no_pure_nash`.
* A two-player game on real numbers has an exact potential, so the characterization applies with
  infinite action sets.
* A single player who chooses a real number and is paid that number has an exact potential and no
  pure Nash equilibrium, so the existence theorem needs finite action sets. By Lemma 2.7, every
  exact potential of this game is the payment plus a constant.
* A coordination game in which the players have two and three actions has a pure Nash equilibrium
  by the existence theorem, so the action types may differ.
* If a player has no actions, there are no profiles. The characterization and uniqueness then hold
  vacuously and existence fails, which is why only existence assumes nonempty action sets.
* With no players, the existence theorem gives the empty profile as a Nash equilibrium.

The game on real numbers, the single-player game, the game with action sets of different sizes and
the game with no players are adapted from the standalone repository's `Examples.lean`. The
matching pennies checks use the library's game in place of the standalone's.
-/

open MathEconLib.GameTheory MathEconLib.GameTheory.StrategicGame

universe u v w

@[expose] public noncomputable section

namespace MathEconLibTest.GameTheory.Potential

/-! ## API pins -/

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

/-- The maximizers form of `isNash_of_isMaxOn` takes one line. -/
example {ι : Type u} {A : ι → Type v} [DecidableEq ι] {G : StrategicGame ι A ℝ}
    {φ : (∀ i, A i) → ℝ} (hφ : G.IsExactPotential φ) {a : ∀ i, A i}
    (ha : a ∈ MathEconLib.Choice.maximizers (MathEconLib.Preferences.Preference.ofUtility φ)
      Set.univ) : G.IsNash a :=
  hφ.isNash_of_isMaxOn ((MathEconLib.Choice.mem_maximizers_ofUtility φ).1 ha).2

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

/-! ## Matching pennies has no exact potential -/

section MatchingPennies

open MathEconLibExamples.GameTheory.MatchingPennies

/-- From `(heads, heads)`, player `0` switches to tails, then player `1`, and then each switches
back. Every switch loses `2`, so this closed path has gain `-8`. -/
example : matchingPennies.pathGain (fun _ ↦ heads)
    [⟨p0, tails⟩, ⟨p1, tails⟩, ⟨p0, heads⟩, ⟨p1, heads⟩] = -8 := by
  norm_num [pathGain, Function.update]

example : DeviationPath.endpoint (fun _ ↦ heads)
    [⟨p0, tails⟩, ⟨p1, tails⟩, ⟨p0, heads⟩, ⟨p1, heads⟩] = fun _ ↦ heads := by
  decide

/-- So matching pennies fails the rectangle condition at `(heads, heads)`. -/
theorem matchingPennies_not_rectangleCondition : ¬ matchingPennies.RectangleCondition := by
  intro h
  have hc := h (fun _ ↦ heads) p0 p1 (by decide) tails tails
  norm_num [Function.update] at hc

/-- By the characterization, matching pennies has no exact potential. -/
example : ¬ ∃ φ, matchingPennies.IsExactPotential φ :=
  fun h ↦ matchingPennies_not_rectangleCondition
    (((exists_isExactPotential_tfae matchingPennies).out 1 5).1 h)

/-- The existence theorem reaches the same conclusion, since matching pennies has no pure Nash
equilibrium. -/
example : ¬ ∃ φ, matchingPennies.IsExactPotential φ :=
  fun ⟨_, hφ⟩ ↦ matchingPennies_no_pure_nash (exists_isNash_of_isExactPotential hφ)

end MatchingPennies

/-! ## Infinite action sets -/

/-- Two players choose real numbers `x` and `y`. Player `0` is paid `x * y + x ^ 2` and player `1`
is paid `x * y + y ^ 2`. -/
def polynomialGame : StrategicGame (Fin 2) (fun _ ↦ ℝ) ℝ where
  payoff i a := a 0 * a 1 + a i ^ 2

theorem polynomialGame_isExactPotential :
    polynomialGame.IsExactPotential fun a ↦ a 0 * a 1 + a 0 ^ 2 + a 1 ^ 2 := by
  intro a i s
  fin_cases i
  · simp [polynomialGame]
  · simp [polynomialGame]
    ring

/-- The characterization applies with infinite action sets: every simple closed path of length four
has gain zero. -/
example : ∀ a (γ : DeviationPath fun _ : Fin 2 ↦ ℝ), γ.endpoint a = a →
    (γ.vertices a).dropLast.Nodup → γ.length = 4 → polynomialGame.pathGain a γ = 0 :=
  ((exists_isExactPotential_tfae polynomialGame).out 1 4).1
    (⟨_, polynomialGame_isExactPotential⟩ : ∃ φ, polynomialGame.IsExactPotential φ)

/-- A single player chooses a real number and is paid that number. -/
def unbounded : StrategicGame Unit (fun _ ↦ ℝ) ℝ where
  payoff _ a := a ()

theorem unbounded_isExactPotential : unbounded.IsExactPotential fun a ↦ a () :=
  fun _ _ _ ↦ rfl

/-- The game has no pure Nash equilibrium, so the existence theorem needs finite action sets. -/
example : ¬ ∃ a, unbounded.IsNash a := by
  rintro ⟨a, ha⟩
  have h := (StrategicGame.isNash_iff _ _).1 ha () (a () + 1)
  simp only [unbounded, Function.update_self] at h
  linarith

/-- By Lemma 2.7, every exact potential of the game is the payment plus a constant. -/
example {φ : (Unit → ℝ) → ℝ} (hφ : unbounded.IsExactPotential φ) :
    ∃ c : ℝ, ∀ a, φ a = a () + c :=
  hφ.exists_const_eq unbounded_isExactPotential

/-! ## Action sets of different sizes -/

/-- Player `0` has two actions and player `1` has three. -/
abbrev UnequalActions (i : Fin 2) : Type := Fin ((i : ℕ) + 2)

/-- Both players are paid `1` when they choose the same number and `0` otherwise. -/
def coordination : StrategicGame (Fin 2) UnequalActions ℝ where
  payoff _ a := if (a 0 : ℕ) = a 1 then 1 else 0

/-- The common payoff is an exact potential, so the game has a pure Nash equilibrium. -/
example : ∃ a, coordination.IsNash a :=
  exists_isNash_of_isExactPotential (φ := fun a ↦ if (a 0 : ℕ) = a 1 then 1 else 0)
    fun _ _ _ ↦ rfl

/-! ## Empty action sets and no players -/

section NoActions

variable (G : StrategicGame (Fin 2) (fun _ ↦ Empty) ℝ)

/-- With an empty action set there are no profiles, so the rectangle condition holds, every
function is an exact potential, and any two of them differ by a constant. -/
example (φ ψ : (Fin 2 → Empty) → ℝ) :
    G.RectangleCondition ∧ G.IsExactPotential φ ∧ ∃ c : ℝ, ∀ a, φ a = ψ a + c :=
  ⟨fun a ↦ (a 0).elim, fun a ↦ (a 0).elim, 0, fun a ↦ (a 0).elim⟩

/-- But there is no Nash equilibrium, so the existence theorem needs nonempty action sets. -/
example : ¬ ∃ a, G.IsNash a := fun ⟨a, _⟩ ↦ (a 0).elim

end NoActions

/-- With no players, the existence theorem gives the empty profile as a Nash equilibrium. -/
example (G : StrategicGame Empty (fun _ ↦ Bool) ℝ) : ∃ a, G.IsNash a :=
  exists_isNash_of_isExactPotential (φ := fun _ ↦ 0) fun _ i ↦ i.elim

end MathEconLibTest.GameTheory.Potential

end
