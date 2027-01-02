/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic

/-! Test real action permutations/transport, no invariant deterministic
selector at a symmetric state, and the necessity of matching menus. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming.StochasticBellman MathEconLib.Probability NNReal

namespace MathEconLibTest.ActionFiberTransport

noncomputable section

private def flipState : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

private def flipAction : ↥(Finset.univ : Finset Bool) ≃ ↥(Finset.univ : Finset Bool) where
  toFun a := ⟨!a.val, by simp⟩
  invFun a := ⟨!a.val, by simp⟩
  left_inv a := by
    apply Subtype.ext
    rcases a with ⟨a, ha⟩
    cases a <;> rfl
  right_inv a := by
    apply Subtype.ext
    rcases a with ⟨a, ha⟩
    cases a <;> rfl

private theorem map_pure_flip (a : Bool) :
    (FinDist.pure a).map flipState = FinDist.pure (!a) := by
  apply FinDist.ext
  intro b
  rw [FinDist.pmf_eq_coe, FinDist.map_apply]
  cases a <;> cases b <;>
    norm_num [Finset.sum_filter, Fintype.sum_bool, ← FinDist.pmf_eq_coe,
      FinDist.pure_pmf, flipState]

private def matchModel : Model Bool Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward s a := if s = a then 2 else 0
  row _ a := FinDist.pure a

/-- This symmetry needs both the state permutation and the action permutation;
keeping the same action would not preserve matching rewards. -/
private def matchSymmetry : ActionFiberTransport matchModel matchModel flipState where
  action _ := flipAction
  reward_eq s a := by
    rcases a with ⟨a, ha⟩
    cases s <;> cases a <;> rfl
  row_eq _ a := map_pure_flip a.val

example (β : ℝ≥0) (n : ℕ) :
    (bellman matchModel β)^[n] 0 true = (bellman matchModel β)^[n] 0 false := by
  have he := matchSymmetry.horizon_invariant β 0 rfl n
  exact congrFun he false

example (β : ℝ≥0) (hβ : β < 1) :
    valueFunction matchModel β hβ true = valueFunction matchModel β hβ false :=
  congrFun (matchSymmetry.value_invariant β hβ) false

private def tieModel : Model Unit Bool where
  menu _ := Finset.univ
  available _ := Finset.univ_nonempty
  reward _ _ := 0
  row _ _ := FinDist.pure ()

/-- At a fixed state the symmetry swaps the two optimal action labels. -/
private def tieSymmetry : ActionFiberTransport tieModel tieModel id where
  action _ := flipAction
  reward_eq _ _ := rfl
  row_eq _ _ := by
    apply FinDist.ext
    intro u
    cases u
    rw [FinDist.pmf_eq_coe, FinDist.map_apply]
    simp [tieModel]

/-- Every deterministic stationary selector violates the action symmetry, even
though the exact native model and the value are invariant. -/
example : ¬ ∃ π : ∀ s, ↥(tieModel.menu s),
    ∀ s, tieSymmetry.action s (π s) = π s := by
  rintro ⟨π, h⟩
  have he := congrArg Subtype.val (h ())
  change Bool.not (π ()).val = (π ()).val at he
  cases (π ()).val <;> simp at he

/-- Both optimal tied actions have an invariant uniform randomized law. -/
example : (FinDist.uniform : FinDist Bool).map flipState = FinDist.uniform := by
  apply FinDist.ext
  intro b
  rw [FinDist.pmf_eq_coe, FinDist.map_apply]
  cases b <;> norm_num [Finset.sum_filter, Fintype.sum_bool, ← FinDist.pmf_eq_coe,
    FinDist.uniform_pmf, flipState, Finset.filter_insert]
  decide

private def missingLiftModel : Model Bool Bool where
  menu s := if s then Finset.univ else {false}
  available s := by cases s <;> simp
  reward _ a := if a then 1 else 0
  row s _ := FinDist.pure s

/-- The state flip preserves rewards and pushes rows correctly for the same
action label, but does not lift the feasible action fibers. The Bellman
operator already fails to be invariant at horizon one. -/
example :
    (∀ s a, missingLiftModel.reward s a = missingLiftModel.reward (flipState s) a) ∧
    (∀ s a, (missingLiftModel.row s a).map flipState =
      missingLiftModel.row (flipState s) a) ∧
    bellman missingLiftModel 0 0 true = 1 ∧
    bellman missingLiftModel 0 0 false = 0 := by
  refine ⟨fun _ _ => rfl, fun s _ => map_pure_flip s, ?_, ?_⟩
  · apply le_antisymm
    · obtain ⟨a, _, he⟩ := attained missingLiftModel 0 0 true
      rw [he]
      cases a <;> norm_num [score, missingLiftModel]
    · simpa [score, missingLiftModel] using
        score_le_bellman missingLiftModel 0 0 true (a := true) (by simp [missingLiftModel])
  · obtain ⟨a, ha, he⟩ := attained missingLiftModel 0 0 false
    have ha' : a = false := by simpa [missingLiftModel] using ha
    subst a
    simpa [score, missingLiftModel] using he

end

end MathEconLibTest.ActionFiberTransport
