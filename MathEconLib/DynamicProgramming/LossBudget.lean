/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statewise budgets for discounted losses

At a reference value w, pay each action its one-step advantage relative to w.
The resulting model has value exactly V − w. Replacing the action advantages
by a common statewise upper bound gives a conservative model. Its value is
the least budget satisfying all one-step inequalities. This keeps track of
which states can recur and which can be visited only once.

See Puterman (1994), *Markov Decision Processes*, Chapter 6, for the discounted
Bellman framework used in StochasticBellman.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0)

/-- Discounted comparison of a lower and an upper Bellman solution.
No sign assumption on the tables or rewards is needed. -/
theorem le_of_bellman_bounds (hβ : β < 1) {v w : S → ℝ}
    (hv : v ≤ bellman M β v) (hw : bellman M β w ≤ w) : v ≤ w := by
  intro s
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v j - w j)
    ⟨s, Finset.mem_univ s⟩
  obtain ⟨a, ha, he⟩ := attained M β v i
  have hu := (hv i).trans_eq he
  have hl := (score_le_bellman M β w i ha).trans (hw i)
  have h := (M.row i a).expect_mono (fun j ↦ v j - w j) (fun _ ↦ v i - w i)
    (fun j ↦ hi j (Finset.mem_univ j))
  rw [FinDist.expect_sub, FinDist.expect_const] at h
  unfold score at hu hl
  have hb : (β : ℝ) < 1 := hβ
  have hm : v i - w i ≤ 0 := by
    by_contra! hpos
    linarith only [hu, hl, mul_le_mul_of_nonneg_left h β.coe_nonneg,
      mul_lt_mul_of_pos_right hb hpos]
  exact sub_nonpos.mp ((hi s (Finset.mem_univ s)).trans hm)

/-- Preserve feasible actions and transitions, but pay one-step advantages
against the supplied reference table. -/
def residualModel (w : S → ℝ) : Model S A :=
  { M with reward := fun s a ↦ score M β w s a - w s }

/-- Exact recentering of the optimal value, even for a signed reference. -/
theorem valueFunction_residualModel (hβ : β < 1) (w : S → ℝ) :
    valueFunction (residualModel M β w) β hβ = valueFunction M β hβ - w := by
  let v := valueFunction M β hβ
  have he (s : S) (a : A) :
      score (residualModel M β w) β (v - w) s a = score M β v s a - w s := by
    change score M β w s a - w s + (β : ℝ) * (M.row s a).expect (fun t ↦ v t - w t) = _
    rw [FinDist.expect_sub]
    unfold score
    ring
  have hf : bellman M β v = v := fixed M β hβ
  have hfix : bellman (residualModel M β w) β (v - w) = v - w := by
    funext s
    apply le_antisymm
    · apply Finset.sup'_le
      intro a ha
      rw [he, Pi.sub_apply]
      exact sub_le_sub ((score_le_bellman M β v s ha).trans_eq (congrFun hf s)) le_rfl
    · obtain ⟨a, ha, ha'⟩ := attained M β v s
      refine le_trans ?_ (score_le_bellman (residualModel M β w) β (v - w) s ha)
      rw [he, ← ha', hf, Pi.sub_apply]
  exact le_antisymm (le_of_bellman_bounds _ _ hβ (fixed _ _ hβ).ge hfix.le)
    (le_of_bellman_bounds _ _ hβ hfix.ge (fixed _ _ hβ).le)

/-- The auxiliary model pays the per-visit budget at each visited state. -/
def budgetModel (c : S → ℝ) : Model S A := { M with reward := fun s _ ↦ c s }

/-- The least statewise budget that covers each visit and discounted future
visits under every feasible action. The per-visit amounts may be signed. -/
theorem isLeast_lossBudget (hβ : β < 1) (c : S → ℝ) :
    IsLeast {b : S → ℝ | ∀ s, ∀ a ∈ M.menu s,
      c s + (β : ℝ) * (M.row s a).expect b ≤ b s}
      (valueFunction (budgetModel M c) β hβ) := by
  let N := budgetModel M c
  have hf := fixed N β hβ
  constructor
  · exact fun s a ha ↦ (score_le_bellman N β _ s ha).trans_eq (congrFun hf s)
  · intro b hb
    apply le_of_bellman_bounds N β hβ hf.ge
    intro s
    exact Finset.sup'_le _ _ (hb s)

/-- A local upper bound on the signed Bellman residual and a feasible budget
certify the lifetime loss without solving either auxiliary model. -/
theorem valueFunction_sub_le_of_budget (hβ : β < 1) (w c b : S → ℝ)
    (hc : ∀ s, bellman M β w s - w s ≤ c s)
    (hb : ∀ s, ∀ a ∈ M.menu s, c s + (β : ℝ) * (M.row s a).expect b ≤ b s) :
    valueFunction M β hβ - w ≤ b := by
  rw [← valueFunction_residualModel]
  apply le_of_bellman_bounds _ _ hβ (fixed _ _ hβ).ge
  intro s
  apply Finset.sup'_le
  intro a ha
  have h := (sub_le_sub (score_le_bellman M β w s ha) le_rfl).trans (hc s)
  exact (add_le_add h le_rfl).trans (hb s a ha)

/-- The optimal value of the budget model is itself a valid certificate. -/
theorem valueFunction_sub_le_budgetModel (hβ : β < 1) (w c : S → ℝ)
    (hc : ∀ s, bellman M β w s - w s ≤ c s) :
    valueFunction M β hβ - w ≤ valueFunction (budgetModel M c) β hβ :=
  valueFunction_sub_le_of_budget M β hβ w c _ hc (isLeast_lossBudget M β hβ c).1


/-- A constant per-visit loss recovers the familiar geometric bound. -/
theorem valueFunction_sub_le_of_uniform (hβ : β < 1) (w : S → ℝ) (c : ℝ)
    (hc : ∀ s, bellman M β w s - w s ≤ c) (s : S) :
    valueFunction M β hβ s - w s ≤ c / (1 - (β : ℝ)) := by
  have h : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ
  refine valueFunction_sub_le_of_budget M β hβ w (fun _ ↦ c)
    (fun _ ↦ c / (1 - (β : ℝ))) hc ?_ s
  intro i a _
  rw [FinDist.expect_const]
  linarith only [div_mul_cancel₀ c h.ne']

end MathEconLib.DynamicProgramming.StochasticBellman

end
