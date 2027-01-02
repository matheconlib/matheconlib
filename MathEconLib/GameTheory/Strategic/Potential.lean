/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Filter.Extr
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Exact potential games

A function `φ` on action profiles is an exact potential for a strategic game with real payoffs
when every unilateral deviation changes the deviator's payoff by exactly the change in `φ`. The
Nash equilibria are then the profiles at which no unilateral change raises `φ`, so every maximizer
of `φ` is a Nash equilibrium (Monderer and Shapley, 1996, Lemma 2.1). With finitely many players
and finite nonempty action sets, `φ` has a maximizer, so the game has a pure Nash equilibrium (the
exact case of their Corollary 2.2).

Monderer and Shapley (1996) characterize the games that have an exact potential. With finitely many
players, their Theorem 2.8 and Corollary 2.9 show that the following are equivalent:

1. the game has an exact potential;
2. along every finite closed path of unilateral deviations, the deviators' payoff changes sum to
   zero;
3. the same holds along every simple closed path;
4. the same holds along every simple closed path of length four;
5. the rectangle condition: when a player `i` changes their action, then a second player `j`
   changes theirs, and then `i` and `j` change back in turn, the four payoff changes sum to zero.

By their Lemma 2.7, with finitely many players, exact potentials are unique up to an additive
constant.

## Main definitions

* `StrategicGame.IsExactPotential G φ`: every unilateral deviation changes the deviator's payoff
  by the change in `φ`.
* `StrategicGame.DeviationPath A`: finite sequences of unilateral deviations, with the profile
  `DeviationPath.endpoint` that a path reaches and the profiles `DeviationPath.vertices` that it
  visits.
* `StrategicGame.pathGain G a γ`: the deviators' payoff changes summed along `γ`, starting at `a`.
* `StrategicGame.RectangleCondition G`: around every two-player rectangle, the four payoff changes
  sum to zero.

## Main statements

* `StrategicGame.IsExactPotential.isNash_iff`: Monderer and Shapley (1996), Lemma 2.1 for exact
  potentials. Nash equilibria are the profiles at which no unilateral change raises the potential.
* `StrategicGame.IsExactPotential.isNash_of_isMaxOn`: a maximizer of an exact potential is a Nash
  equilibrium.
* `StrategicGame.IsExactPotential.comapActions`: exact potentials pull back along action
  translations.
* `StrategicGame.IsExactPotential.pathGain_eq`: along every path, the gain is the change in the
  potential.
* `StrategicGame.IsExactPotential.exists_const_eq`: Monderer and Shapley (1996), Lemma 2.7. With
  finitely many players, exact potentials are unique up to an additive constant.
* `StrategicGame.exists_isNash_of_isExactPotential`: Corollary 2.2 for exact potentials. With
  finitely many players and finite nonempty action sets, a game with an exact potential has a pure
  Nash equilibrium.
* `StrategicGame.RectangleCondition.exists_isExactPotential`: the rectangle condition gives an
  exact potential.
* `StrategicGame.exists_isExactPotential_tfae`: Monderer and Shapley (1996), Theorem 2.8 and
  Corollary 2.9.
* `StrategicGame.exists_isExactPotential_iff_rectangleCondition`: with finitely many players, a game
  has an exact potential if and only if it satisfies the rectangle condition.

## Implementation notes

Payoffs are real, as in the paper. Action sets may be infinite and may differ across players. Only
the existence theorem assumes that they are finite and nonempty. If some action set is empty, there
are no profiles, so the characterization and uniqueness hold vacuously, while existence fails.

A deviation path is a list of moves, each naming the deviating player and their new action, and
players may move more than once. The paper requires every step to change the deviator's action;
here a step may keep it. Removing such a step changes neither the endpoint nor the gain, so
condition (2) is equivalent to the paper's. A path is closed when it returns to its starting
profile, and a closed path is simple when the profiles it visits before returning are distinct, as
in the paper. The only simple closed paths that the paper does not have are single steps that keep
the current action. Their gain is zero, so conditions (3) and (4) are the paper's as well.

The rectangle condition gives the potential by induction on finite sets of players. Fix a profile
`base`. Adding a player `i` to a set `S` adds the change in `i`'s payoff when `i` switches from
`base i` to `a i` at the profile that agrees with `a` on `S` and with `base` elsewhere. The
induction assumes nothing about the action sets. Monderer and Shapley (1996, Appendix A) instead
define the potential through paths from a fixed profile, and reduce closed paths to closed paths of
length four by commuting the moves of different players. Their proof of Lemma 2.7 moves the
players one at a time to a fixed profile, as `IsExactPotential.exists_const_eq` does here.

## References

Dov Monderer and Lloyd S. Shapley (1996), *Potential Games*, *Games and Economic Behavior*
**14**(1), 124–143, Lemmas 2.1 and 2.7, Corollaries 2.2 and 2.9, Theorem 2.8 and Appendix A.
[DOI: 10.1006/game.1996.0044](https://doi.org/10.1006/game.1996.0044).

The definitions and proofs are ported from
[monderer-shapley-potential-lean](https://github.com/Arthur742Ramos/monderer-shapley-potential-lean/tree/bce2e989bc8243f938a34ac0f027b57063c71380)
by the same authors.

## Tags

potential games, exact potential, Nash equilibrium, pure Nash equilibrium, deviation paths
-/

@[expose] public section

namespace MathEconLib.GameTheory.StrategicGame

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

/-! ### Exact potentials -/

/-- `φ` is an exact potential for `G`: every unilateral deviation changes the deviator's payoff by
exactly the change in `φ`. -/
def IsExactPotential (G : StrategicGame ι A ℝ) (φ : (∀ i, A i) → ℝ) : Prop :=
  ∀ (a : ∀ i, A i) (i : ι) (s : A i),
    G.payoff i (Function.update a i s) - G.payoff i a = φ (Function.update a i s) - φ a

namespace IsExactPotential

variable {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ}

/-- Monderer and Shapley (1996), Lemma 2.1, for exact potentials: Nash equilibria are the profiles
at which no unilateral change raises `φ`. -/
theorem isNash_iff (hφ : G.IsExactPotential φ) {a : ∀ i, A i} :
    G.IsNash a ↔ ∀ i s, φ (Function.update a i s) ≤ φ a := by
  rw [StrategicGame.isNash_iff]
  refine forall_congr' fun i ↦ forall_congr' fun s ↦ ?_
  rw [← sub_nonpos, hφ a i s, sub_nonpos]

/-- A maximizer of an exact potential is a Nash equilibrium. -/
theorem isNash_of_isMaxOn (hφ : G.IsExactPotential φ) {a : ∀ i, A i}
    (ha : IsMaxOn φ Set.univ a) : G.IsNash a :=
  hφ.isNash_iff.2 fun _ _ ↦ isMaxOn_univ_iff.1 ha _

/-- Exact potentials pull back along action translations, like `IsNash.comapActions`. -/
theorem comapActions (hφ : G.IsExactPotential φ) {B : ι → Type*} (κ : ∀ i, B i → A i) :
    (G.comapActions κ).IsExactPotential (fun b ↦ φ fun i ↦ κ i (b i)) := by
  intro b i s
  have hu : (fun j ↦ κ j (Function.update b i s j)) =
      Function.update (fun j ↦ κ j (b j)) i (κ i s) :=
    funext (Function.apply_update κ b i s)
  simp only [comapActions_payoff, hu]
  exact hφ _ i _

end IsExactPotential

/-! ### Deviation paths -/

/-- Finite sequences of unilateral deviations. Each step names the deviator and their new action;
players may repeat, and a step may keep the current action. -/
abbrev DeviationPath (A : ι → Type*) := List (Σ i, A i)

namespace DeviationPath

/-- The profile reached from `a` along `γ`. -/
def endpoint : (∀ i, A i) → DeviationPath A → ∀ i, A i
  | a, [] => a
  | a, m :: γ => endpoint (Function.update a m.1 m.2) γ

/-- The profiles visited along `γ`, starting with `a` and ending with `γ.endpoint a`. -/
def vertices : (∀ i, A i) → DeviationPath A → List (∀ i, A i)
  | a, [] => [a]
  | a, m :: γ => a :: vertices (Function.update a m.1 m.2) γ

/-- Moving each listed player to their action in `b`, in turn, gives those players their actions
in `b` and leaves the others at their actions in `a`. -/
private theorem endpoint_map (a b : ∀ i, A i) (l : List ι) :
    endpoint a (l.map fun i ↦ (⟨i, b i⟩ : Σ i, A i)) = fun j ↦ if j ∈ l then b j else a j := by
  induction l generalizing a with
  | nil => funext j; simp [endpoint]
  | cons i l ih =>
    funext j
    rw [List.map_cons, endpoint, ih]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- With finitely many players, a deviation path leads from any profile to any other. -/
theorem exists_endpoint_eq [Finite ι] (a b : ∀ i, A i) :
    ∃ γ : DeviationPath A, γ.endpoint a = b := by
  obtain ⟨l, -, hl⟩ := Finite.exists_univ_list ι
  exact ⟨l.map fun i ↦ ⟨i, b i⟩, by rw [endpoint_map]; funext j; simp [hl]⟩

end DeviationPath

/-- The deviators' payoff changes summed along `γ`, starting at `a`. Monderer and Shapley (1996)
write it `I(γ, u)`. -/
def pathGain (G : StrategicGame ι A ℝ) : (∀ i, A i) → DeviationPath A → ℝ
  | _, [] => 0
  | a, m :: γ => G.payoff m.1 (Function.update a m.1 m.2) - G.payoff m.1 a +
      G.pathGain (Function.update a m.1 m.2) γ

namespace IsExactPotential

variable {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ}

/-- Along any deviation path, the deviators' payoff changes sum to the change in an exact
potential. -/
theorem pathGain_eq (hφ : G.IsExactPotential φ) (a : ∀ i, A i) (γ : DeviationPath A) :
    G.pathGain a γ = φ (γ.endpoint a) - φ a := by
  induction γ generalizing a with
  | nil => simp [pathGain, DeviationPath.endpoint]
  | cons m γ ih =>
    simp only [pathGain, DeviationPath.endpoint, ih]
    have := hφ a m.1 m.2
    linarith

/-- Monderer and Shapley (1996), Lemma 2.7: with finitely many players, exact potentials are
unique up to an additive constant. -/
theorem exists_const_eq [Finite ι] (hφ : G.IsExactPotential φ) {ψ : (∀ i, A i) → ℝ}
    (hψ : G.IsExactPotential ψ) : ∃ c : ℝ, ∀ a, φ a = ψ a + c := by
  rcases isEmpty_or_nonempty (∀ i, A i) with h | ⟨⟨base⟩⟩
  · exact ⟨0, fun a ↦ (IsEmpty.false a).elim⟩
  refine ⟨φ base - ψ base, fun a ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := DeviationPath.exists_endpoint_eq base a
  have hφγ := hφ.pathGain_eq base γ
  have hψγ := hψ.pathGain_eq base γ
  rw [hγ] at hφγ hψγ
  linarith

end IsExactPotential

/-- Monderer and Shapley (1996), Corollary 2.2, for exact potentials: with finitely many players and
finite nonempty action sets, a game with an exact potential has a pure Nash equilibrium, namely a
maximizer of the potential. -/
theorem exists_isNash_of_isExactPotential [Finite ι] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {G : StrategicGame ι A ℝ} {φ : (∀ i, A i) → ℝ} (hφ : G.IsExactPotential φ) :
    ∃ a, G.IsNash a := by
  obtain ⟨a, ha⟩ := Finite.exists_max φ
  exact ⟨a, hφ.isNash_of_isMaxOn (isMaxOn_univ_iff.2 ha)⟩

/-! ### The Monderer–Shapley characterization -/

/-- Monderer and Shapley (1996), Corollary 2.9: around every two-player rectangle, the four payoff
changes sum to zero. Starting at `a`, player `i` moves to `s`, player `j` moves to `t`, and then
`i` and `j` move back to `a i` and `a j`. -/
def RectangleCondition (G : StrategicGame ι A ℝ) : Prop :=
  ∀ (a : ∀ i, A i) (i j : ι), i ≠ j → ∀ (s : A i) (t : A j),
    G.payoff i (Function.update a i s) - G.payoff i a +
      (G.payoff j (Function.update (Function.update a i s) j t) -
        G.payoff j (Function.update a i s)) +
      (G.payoff i (Function.update a j t) -
        G.payoff i (Function.update (Function.update a i s) j t)) +
      (G.payoff j a - G.payoff j (Function.update a j t)) = 0

/-- The third move of a rectangle returns player `i` to their starting action. -/
private theorem rectangle_return (a : ∀ i, A i) {i j : ι} (hij : i ≠ j) (s : A i) (t : A j) :
    Function.update (Function.update (Function.update a i s) j t) i (a i) =
      Function.update a j t := by
  rw [Function.update_comm (Ne.symm hij), Function.update_idem, Function.update_eq_self]

/-- A rectangle in which both players change their actions is a simple closed path. -/
private theorem rectangle_vertices_nodup (a : ∀ i, A i) {i j : ι} (hij : i ≠ j)
    (s : A i) (t : A j) (hs : s ≠ a i) (ht : t ≠ a j) :
    (DeviationPath.vertices a [⟨i, s⟩, ⟨j, t⟩, ⟨i, a i⟩, ⟨j, a j⟩]).dropLast.Nodup := by
  have hab : a ≠ Function.update a i s := fun he ↦ hs (by simpa using (congrFun he i).symm)
  have hac : a ≠ Function.update (Function.update a i s) j t :=
    fun he ↦ hs (by simpa [hij] using (congrFun he i).symm)
  have had : a ≠ Function.update a j t := fun he ↦ ht (by simpa using (congrFun he j).symm)
  have hbc : Function.update a i s ≠ Function.update (Function.update a i s) j t :=
    fun he ↦ ht (by simpa [Ne.symm hij] using (congrFun he j).symm)
  have hbd : Function.update a i s ≠ Function.update a j t :=
    fun he ↦ hs (by simpa [hij] using congrFun he i)
  have hcd : Function.update (Function.update a i s) j t ≠ Function.update a j t :=
    fun he ↦ hs (by simpa [hij] using congrFun he i)
  simp only [DeviationPath.vertices, List.dropLast_cons_cons, List.dropLast_singleton]
  rw [rectangle_return a hij s t]
  simp [hab, hac, had, hbc, hbd, hcd]

/-- The rectangle condition gives an exact potential, by induction on finite sets of players. No
assumption is made on the action sets. -/
theorem RectangleCondition.exists_isExactPotential [Finite ι] {G : StrategicGame ι A ℝ}
    (h : G.RectangleCondition) : ∃ φ, G.IsExactPotential φ := by
  classical
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty (∀ i, A i) with hE | ⟨⟨base⟩⟩
  · exact ⟨fun _ ↦ 0, fun a ↦ (IsEmpty.false a).elim⟩
  -- `mask S a` agrees with `a` on `S` and with `base` elsewhere.
  let mask : Finset ι → (∀ i, A i) → ∀ i, A i := fun S a ↦ S.piecewise a base
  have mask_update_of_mem : ∀ S a j (s : A j), j ∈ S →
      mask S (Function.update a j s) = Function.update (mask S a) j s :=
    fun S a j s hj ↦ (S.update_piecewise_of_mem a base hj s).symm
  have mask_update_of_notMem : ∀ S a j (s : A j), j ∉ S →
      mask S (Function.update a j s) = mask S a :=
    fun S a j s hj ↦ S.piecewise_congr
      (fun k hk ↦ Function.update_of_ne (fun h : k = j ↦ hj (h ▸ hk)) s a) fun _ _ ↦ rfl
  have mask_insert : ∀ S a i, mask (insert i S) a = Function.update (mask S a) i (a i) :=
    fun S a i ↦ S.piecewise_insert a base i
  -- For each finite set `S` of players, a function whose changes under the moves of players in
  -- `S` are their payoff changes at the masked profiles, and which ignores other players' moves.
  have aux : ∀ S : Finset ι, ∃ P : (∀ i, A i) → ℝ,
      (∀ a j, j ∈ S → ∀ s : A j, P (Function.update a j s) - P a =
        G.payoff j (mask S (Function.update a j s)) - G.payoff j (mask S a)) ∧
      (∀ a j, j ∉ S → ∀ s : A j, P (Function.update a j s) = P a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, fun _ _ hj ↦ by simp at hj, fun _ _ _ _ ↦ rfl⟩
    | @insert i S hi ih =>
      obtain ⟨P, hP, hout⟩ := ih
      refine ⟨fun a ↦ P a + G.payoff i (mask (insert i S) a) - G.payoff i (mask S a), ?_, ?_⟩
      · intro a j hj s
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          dsimp only
          rw [hout a i hi s, mask_update_of_notMem S a i s hi]
          ring
        · have hij : i ≠ j := fun he ↦ hi (he ▸ hj)
          have hcycle := h (mask S a) i j hij (a i) s
          rw [← mask_insert S a i, ← mask_update_of_mem S a j s hj,
            ← mask_update_of_mem (insert i S) a j s (Finset.mem_insert_of_mem hj)] at hcycle
          have hdiff := hP a j hj s
          dsimp only
          linarith
      · intro a j hj s
        have hjS : j ∉ S := fun hm ↦ hj (Finset.mem_insert_of_mem hm)
        dsimp only
        rw [hout a j hjS s, mask_update_of_notMem (insert i S) a j s hj,
          mask_update_of_notMem S a j s hjS]
  obtain ⟨P, hP, -⟩ := aux Finset.univ
  have mask_univ : ∀ a, mask Finset.univ a = a := fun a ↦ Finset.piecewise_univ a base
  exact ⟨P, fun a i s ↦ by simpa only [mask_univ] using (hP a i (Finset.mem_univ i) s).symm⟩

/-- Monderer and Shapley (1996), Theorem 2.8 and Corollary 2.9: with finitely many players, a game
has an exact potential if and only if the deviators' payoff changes sum to zero along every closed
deviation path, along every simple closed path, along every simple closed path of length four, or
around every two-player rectangle. -/
theorem exists_isExactPotential_tfae [Finite ι] (G : StrategicGame ι A ℝ) :
    List.TFAE [∃ φ, G.IsExactPotential φ,
      ∀ a (γ : DeviationPath A), γ.endpoint a = a → G.pathGain a γ = 0,
      ∀ a (γ : DeviationPath A), γ.endpoint a = a → (γ.vertices a).dropLast.Nodup →
        G.pathGain a γ = 0,
      ∀ a (γ : DeviationPath A), γ.endpoint a = a → (γ.vertices a).dropLast.Nodup →
        γ.length = 4 → G.pathGain a γ = 0,
      G.RectangleCondition] := by
  tfae_have 1 → 2 := by
    rintro ⟨φ, hφ⟩ a γ he
    rw [hφ.pathGain_eq, he, sub_self]
  tfae_have 2 → 3 := fun h a γ he _ ↦ h a γ he
  tfae_have 3 → 4 := fun h a γ he hn _ ↦ h a γ he hn
  tfae_have 4 → 5 := by
    intro h a i j hij s t
    -- A rectangle in which one player keeps their action has gain zero.
    by_cases hs : s = a i
    · subst hs
      simp only [Function.update_eq_self]
      ring
    by_cases ht : t = a j
    · subst ht
      have hu : Function.update (Function.update a i s) j (a j) = Function.update a i s := by
        have : (Function.update a i s) j = a j := by simp [Ne.symm hij]
        rw [← this, Function.update_eq_self]
      simp only [hu, Function.update_eq_self]
      ring
    -- Otherwise the rectangle is a simple closed path of length four.
    have he : DeviationPath.endpoint a [⟨i, s⟩, ⟨j, t⟩, ⟨i, a i⟩, ⟨j, a j⟩] = a := by
      simp only [DeviationPath.endpoint]
      rw [rectangle_return a hij s t, Function.update_idem, Function.update_eq_self]
    have hz := h a _ he (rectangle_vertices_nodup a hij s t hs ht) rfl
    simp only [pathGain] at hz
    rw [rectangle_return a hij s t, Function.update_idem, Function.update_eq_self] at hz
    linarith
  tfae_have 5 → 1 := RectangleCondition.exists_isExactPotential
  tfae_finish

/-- With finitely many players, a game has an exact potential if and only if it satisfies the
rectangle condition. -/
theorem exists_isExactPotential_iff_rectangleCondition [Finite ι] (G : StrategicGame ι A ℝ) :
    (∃ φ, G.IsExactPotential φ) ↔ G.RectangleCondition :=
  (exists_isExactPotential_tfae G).out 1 5

end MathEconLib.GameTheory.StrategicGame
