/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith

/-!
# Exact value-preserving action pruning

Restrict feasible menus without changing rewards or transition rows.
At the original discounted optimum, retaining a maximizing action at
each state is necessary and sufficient for preserving the entire value
function. A uniform local shortfall gives the sharp discounted loss
certificate, with the dimensionless factor \((1-\beta)^{-1}\).

The results concern all initial states, not a fixed initial
distribution. This is a small compositional form of the classical
discounted Bellman optimality/residual argument.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] (M : Model S A)

/-- Retain any nonempty menu at each state, keeping the original
conditional laws and rewards. Subset constraints are explicit in
the comparison theorems rather than hidden in the representation. -/
def Model.restrictMenu (K : S → Finset A) (hK : ∀ s, (K s).Nonempty) : Model S A where
  menu := K
  available := hK
  reward := M.reward
  row := M.row

theorem bellman_restrictMenu_le (β : ℝ≥0) (K : S → Finset A)
    (hK : ∀ s, (K s).Nonempty) (hsub : ∀ s, K s ⊆ M.menu s)
    (v : S → ℝ) (s : S) :
    bellman (M.restrictMenu K hK) β v s ≤ bellman M β v s := by
  obtain ⟨a,ha,he⟩ := attained (M.restrictMenu K hK) β v s
  rw [he]
  exact score_le_bellman M β v s (hsub s ha)

/-- The restricted discounted fixed point equals the original one
if and only if every restricted menu keeps an original maximizer.
This converse is why a missing load-bearing action cannot be ignored. -/
theorem value_restrictMenu_eq_iff (β : ℝ≥0) (hβ : β < 1)
    (K : S → Finset A) (hK : ∀ s, (K s).Nonempty) (hsub : ∀ s, K s ⊆ M.menu s) :
    valueFunction (M.restrictMenu K hK) β hβ = valueFunction M β hβ ↔
      ∀ s, ∃ a ∈ K s, score M β (valueFunction M β hβ) s a = valueFunction M β hβ s := by
  constructor
  · intro h s
    have hfix := fixed (M.restrictMenu K hK) β hβ
    rw [h] at hfix
    obtain ⟨a,ha,he⟩ := attained (M.restrictMenu K hK) β (valueFunction M β hβ) s
    exact ⟨a,ha,he.symm.trans (congrFun hfix s)⟩
  · intro h
    symm
    apply (contracts (M.restrictMenu K hK) β hβ).fixedPoint_unique
    funext s
    obtain ⟨a,ha,he⟩ := h s
    apply le_antisymm
    · exact (bellman_restrictMenu_le M β K hK hsub _ s).trans_eq
        (congrFun (fixed M β hβ) s)
    · rw [←he]
      exact score_le_bellman (M.restrictMenu K hK) β _ s ha

/-- Removing actions cannot improve the discounted value at any state. -/
theorem value_restrictMenu_le (β : ℝ≥0) (hβ : β < 1)
    (K : S → Finset A) (hK : ∀ s, (K s).Nonempty) (hsub : ∀ s, K s ⊆ M.menu s)
    (s : S) :
    valueFunction (M.restrictMenu K hK) β hβ s ≤ valueFunction M β hβ s := by
  let R := M.restrictMenu K hK
  let V := valueFunction M β hβ
  let W := valueFunction R β hβ
  change W s ≤ V s
  by_contra hn
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => W i-V i)
    ⟨s,Finset.mem_univ _⟩
  have hjpos : 0 < W j-V j := (sub_pos.mpr (lt_of_not_ge hn)).trans_le
    (hj s (Finset.mem_univ _))
  obtain ⟨a,ha,he⟩ := attained R β W j
  have hW : W j=score M β W j a := (congrFun (fixed R β hβ) j).symm.trans he
  have hV : score M β V j a≤V j :=
    (score_le_bellman M β V j (hsub j ha)).trans_eq (congrFun (fixed M β hβ) j)
  have hE : (M.row j a).expect W-(M.row j a).expect V ≤ W j-V j := by
    rw [←FinDist.expect_sub]
    simpa only [FinDist.expect_const] using
      (M.row j a).expect_mono (W-V) (fun _ => W j-V j)
        (fun i => hj i (Finset.mem_univ _))
  have hE' := mul_le_mul_of_nonneg_left hE β.coe_nonneg
  have hβ' : (β:ℝ)<1 := by exact_mod_cast hβ
  have hlt : (β:ℝ)*(W j-V j)<W j-V j := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hβ' hjpos
  unfold score at hW hV
  linarith only [hW,hV,hE',hlt]

/-- Local lost score at the original value, not a norm of unused actions,
pays for pruning. This is the sharp normalized inequality at all states. -/
theorem normalized_pruning_loss_le (β : ℝ≥0) (hβ : β < 1)
    (K : S → Finset A) (hK : ∀ s, (K s).Nonempty) {ε : ℝ}
    (hretain : ∀ s, ∃ a∈K s, valueFunction M β hβ s-ε≤
      score M β (valueFunction M β hβ) s a) (s : S) :
    (1-(β:ℝ))*(valueFunction M β hβ s-
      valueFunction (M.restrictMenu K hK) β hβ s) ≤ ε := by
  let R := M.restrictMenu K hK
  let V := valueFunction M β hβ
  let W := valueFunction R β hβ
  change (1-(β:ℝ))*(V s-W s)≤ε
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => V i-W i)
    ⟨s,Finset.mem_univ _⟩
  obtain ⟨a,ha,hV⟩ := hretain j
  have hW : score M β W j a≤W j :=
    (score_le_bellman R β W j ha).trans_eq (congrFun (fixed R β hβ) j)
  have hE : (M.row j a).expect V-(M.row j a).expect W ≤ V j-W j := by
    rw [←FinDist.expect_sub]
    simpa only [FinDist.expect_const] using
      (M.row j a).expect_mono (V-W) (fun _ => V j-W j)
        (fun i => hj i (Finset.mem_univ _))
  have hE' := mul_le_mul_of_nonneg_left hE β.coe_nonneg
  have hjbound : (1-(β:ℝ))*(V j-W j)≤ε := by
    unfold score at hV hW
    linarith only [hV,hW,hE']
  have hβ' : (β:ℝ)<1 := by exact_mod_cast hβ
  exact (mul_le_mul_of_nonneg_left (hj s (Finset.mem_univ _)) (by linarith)).trans hjbound

theorem pruning_loss_le (β : ℝ≥0) (hβ : β < 1)
    (K : S → Finset A) (hK : ∀ s, (K s).Nonempty) {ε : ℝ}
    (hretain : ∀ s, ∃ a∈K s, valueFunction M β hβ s-ε≤
      score M β (valueFunction M β hβ) s a) (s : S) :
    valueFunction M β hβ s-valueFunction (M.restrictMenu K hK) β hβ s ≤
      ε/(1-(β:ℝ)) := by
  have hβ' : (β:ℝ)<1 := by exact_mod_cast hβ
  apply (le_div_iff₀ (by linarith : 0<1-(β:ℝ))).2
  rw [mul_comm]
  exact normalized_pruning_loss_le M β hβ K hK hretain s

/-- Every value-preserving menu restriction contains a choice of one
action per state whose singleton menus also preserve the value. -/
theorem prune_to_singleton (β : ℝ≥0) (hβ : β < 1)
    (K : S → Finset A) (hK : ∀ s, (K s).Nonempty) (hsub : ∀ s, K s ⊆ M.menu s)
    (hval : valueFunction (M.restrictMenu K hK) β hβ=valueFunction M β hβ) :
    ∃ p : S → A, (∀ s,p s∈K s) ∧
      valueFunction (M.restrictMenu (fun s => {p s}) (fun _ => Finset.singleton_nonempty _))
        β hβ=valueFunction M β hβ := by
  classical
  have h := (value_restrictMenu_eq_iff M β hβ K hK hsub).mp hval
  choose p hp hscore using h
  refine ⟨p,hp,?_⟩
  apply (value_restrictMenu_eq_iff M β hβ (fun s => {p s})
    (fun _ => Finset.singleton_nonempty _) (by
      intro s a ha
      rw [Finset.mem_singleton] at ha
      rw [ha]
      exact hsub s (hp s))).mpr
  intro s
  exact ⟨p s,Finset.mem_singleton_self _,hscore s⟩

end MathEconLib.DynamicProgramming.StochasticBellman
