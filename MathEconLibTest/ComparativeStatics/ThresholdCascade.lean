/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics

/-!
# Directed adoption and boundary tests

Each merchant after the first breaks even exactly when its predecessor joins.
Reversing the seed changes coverage. The forward rollout needs both available rounds.
-/

set_option linter.privateModule false

@[expose] public section

open Finset MathEconLib.ComparativeStatics.ThresholdCascade

namespace MathEconLibTest.ComparativeStatics.ThresholdCascade

/-! ## API pins -/

universe u v

example : ∀ {ι : Type u} [DecidableEq ι], (Finset ι → Finset ι) →
    Finset ι → ℕ → Finset ι :=
  @users

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι)
    (seed : Finset ι) (n : ℕ), seed ⊆ users willing seed n :=
  @seed_subset_users

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι),
    Monotone willing → ∀ {seed t : Finset ι}, seed ⊆ t → willing t ⊆ t →
      ∀ n : ℕ, users willing seed n ⊆ t :=
  @users_subset

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι) [Fintype ι]
    (seed : Finset ι) (n : ℕ), Fintype.card ι ≤ seed.card + n →
      willing (users willing seed n) ⊆ users willing seed n :=
  @stable

example : ∀ {ι : Type u} [DecidableEq ι] (_willing : Finset ι → Finset ι) [Fintype ι],
    Finset ι → Finset ι :=
  @outcome

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι) [Fintype ι],
    Monotone willing → ∀ seed : Finset ι,
      IsLeast {t : Finset ι | seed ⊆ t ∧ willing t ⊆ t} (outcome willing seed) :=
  @outcome_least

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι) [Fintype ι],
    Monotone willing → Monotone (outcome willing) :=
  @outcome_mono

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι) [Fintype ι],
    Monotone willing → ∀ (path : ℕ → Finset ι) (n : ℕ),
      (∀ k < n, path k ⊆ path (k + 1) ∧ path (k + 1) ⊆ path k ∪ willing (path k)) →
      willing (path n) ⊆ path n → path n = outcome willing (path 0) :=
  @terminal_eq_outcome

example : ∀ {ι : Type u} [DecidableEq ι] (_willing : Finset ι → Finset ι) [Fintype ι],
    Finset ι → Prop :=
  @Resistant

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι) [Fintype ι],
    Monotone willing → ∀ seed : Finset ι,
      IsGreatest {g : Finset ι | Disjoint seed g ∧ Resistant willing g}
        (outcome willing seed)ᶜ :=
  @greatest_holdouts

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι) [Fintype ι],
    Monotone willing → ∀ (seed : Finset ι) (i : ι),
      i ∉ outcome willing seed ↔ ∃ g, i ∈ g ∧ Disjoint seed g ∧ Resistant willing g :=
  @notMem_outcome_iff

example : ∀ {ι : Type u} [DecidableEq ι] (willing : Finset ι → Finset ι) [Fintype ι],
    Monotone willing → ∀ seed : Finset ι,
      outcome willing seed = univ ↔
        ∀ g : Finset ι, g.Nonempty → Resistant willing g → ¬ Disjoint seed g :=
  @outcome_eq_univ_iff

example : ∀ {ι : Type u} [Fintype ι] {R : Type v} [AddCommMonoid R] [LinearOrder R],
    (ι → ι → R) → (ι → R) → Finset ι → Finset ι :=
  @threshold

example : ∀ {ι : Type u} [Fintype ι] {R : Type v} [AddCommMonoid R] [LinearOrder R]
    [AddLeftMono R] (benefit : ι → ι → R) (cost : ι → R),
      (∀ i j, 0 ≤ benefit i j) → Monotone (threshold benefit cost) :=
  @threshold_mono

example : ∀ {ι : Type u} [DecidableEq ι] [Fintype ι] {R : Type v} [AddCommMonoid R]
    [LinearOrder R] (benefit : ι → ι → R) (cost : ι → R) (g : Finset ι),
      Resistant (threshold benefit cost) g ↔
        ∀ i ∈ g, (∑ j ∈ gᶜ, benefit i j) < cost i :=
  @resistant_threshold_iff

example : ∀ {ι : Type u} [DecidableEq ι] [Fintype ι] {R : Type v} [AddCommMonoid R]
    [LinearOrder R] [AddLeftMono R] (benefit : ι → ι → R) (cost : ι → R),
      (∀ i j, 0 ≤ benefit i j) → ∀ seed : Finset ι,
        outcome (threshold benefit cost) seed = univ ↔
          ∀ g : Finset ι, g.Nonempty → Disjoint seed g →
            ∃ i ∈ g, cost i ≤ ∑ j ∈ gᶜ, benefit i j :=
  @full_adoption_iff

/-! ## Directed adoption regression tests -/

private def chain (i j : Fin 3) : ℕ := if i.val = j.val + 1 then 1 else 0

example : outcome (threshold chain (fun _ => 1)) {0} = Finset.univ := by decide

example : outcome (threshold chain (fun _ => 1)) {2} = {2} := by decide

example : users (threshold chain (fun _ => 1)) {0} 1 = {0, 1} := by decide

example : outcome (threshold chain (fun _ => 0)) ∅ = Finset.univ := by decide

example : Resistant (threshold chain (fun _ => 1)) {0, 1} := by
  rw [resistant_threshold_iff]
  decide

example (seed : Finset (Fin 3)) :
    outcome (threshold chain (fun _ => 1)) seed = Finset.univ ↔
      ∀ g : Finset (Fin 3), g.Nonempty → Disjoint seed g →
        ∃ i ∈ g, 1 ≤ ∑ j ∈ gᶜ, chain i j :=
  full_adoption_iff chain _ (fun _ _ => Nat.zero_le _) seed

end MathEconLibTest.ComparativeStatics.ThresholdCascade
