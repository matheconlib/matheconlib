/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Auditing prevention rankings under a hard capacity limit

A planner assigns k identical slots to distinct assets at every date. Unused capacity can
be represented by dummy assets with no effect. A proposed ranking may come from individual
break-even prices, but the audit uses the joint action scores at the proposed policy's value.
These include both immediate flows and the effect on all future allocations.

A replacement of a selected asset by an excluded one can be tested on any common background.
If rankings predict these differences exactly, sorting is necessary and sufficient for
optimality from every state. With errors, only min(k, n-k) exchanges can accumulate per date.
-/

@[expose] public section

open MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLib.Examples.PreventionAllocation

variable {I : Type*} [DecidableEq I]

/-- Each exchange can lose at most δ. The number charged is the actual number
of replacements needed to reach the competing bundle. -/
theorem exchange_bound (u : Finset I → ℝ) (A : Finset I) {δ : ℝ}
    (swap : ∀ i ∈ A, ∀ j ∉ A, ∀ C : Finset I, C.card + 1 = A.card → i ∉ C → j ∉ C →
      u (insert j C) - u (insert i C) ≤ δ)
    (B : Finset I) (size : B.card = A.card) :
    u B - u A ≤ ((B \ A).card : ℝ) * δ := by
  by_cases h : B ⊆ A
  · rw [Finset.eq_of_subset_of_card_le h size.ge]
    simp
  obtain ⟨j, hj⟩ := Finset.sdiff_nonempty.mpr h
  obtain ⟨hjB, hjA⟩ := Finset.mem_sdiff.mp hj
  have hn : ¬ A ⊆ B := fun hab ↦ h (Finset.eq_of_subset_of_card_le hab size.le).ge
  obtain ⟨i, hi⟩ := Finset.sdiff_nonempty.mpr hn
  obtain ⟨hiA, hiB⟩ := Finset.mem_sdiff.mp hi
  have hi' : i ∉ B.erase j := fun hm ↦ hiB (Finset.mem_of_mem_erase hm)
  have hc : (B.erase j).card + 1 = A.card := by
    rw [← size, Finset.card_erase_add_one hjB]
  have hs := swap i hiA j hjA (B.erase j) hc hi' (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hjB] at hs
  have hd : insert i (B.erase j) \ A = (B \ A).erase j := by
    ext x
    by_cases hx : x = i
    · subst x; simp [hiA]
    · simp [hx, and_assoc]
  have ht := exchange_bound u A swap (insert i (B.erase j))
    (by rw [Finset.card_insert_of_notMem hi', hc])
  rw [hd] at ht
  have he : (((B \ A).erase j).card : ℝ) + 1 = (B \ A).card := by
    exact_mod_cast Finset.card_erase_add_one hj
  rw [← he, add_mul, one_mul]
  linarith
termination_by (B \ A).card
decreasing_by
  rw [hd]
  exact Finset.card_erase_lt_of_mem hj

/-- An additive score table gives exact swap predictions. The baseline may depend on
the state, and only feasible bundles need to have this representation. -/
theorem swap_of_additive (u : Finset I → ℝ) (w : I → ℝ) (b : ℝ) (k : ℕ)
    (repr : ∀ B : Finset I, B.card = k → u B = b + ∑ i ∈ B, w i)
    {i j : I} {C : Finset I} (hc : C.card + 1 = k) (hi : i ∉ C) (hj : j ∉ C) :
    u (insert j C) - u (insert i C) = w j - w i := by
  rw [repr _ ((Finset.card_insert_of_notMem hj).trans hc),
    repr _ ((Finset.card_insert_of_notMem hi).trans hc), Finset.sum_insert hj, Finset.sum_insert hi]
  linarith

variable {S : Type*} [Fintype S] [Fintype I]
variable (M : Model S (Finset I)) (β : ℝ≥0) (hβ : β < 1)
variable (π : S → Finset I) (v : S → ℝ) (w : S → I → ℝ) (k : ℕ)
variable (menu : ∀ s B, B ∈ M.menu s ↔ B.card = k)
variable (feas : ∀ s, π s ∈ M.menu s) (eval : policyStep M β π v = v)

include menu feas eval in
/-- θ bounds ranking inversions. η bounds how far a replacement can outperform
its index prediction, uniformly over common backgrounds. -/
theorem welfare_loss_le {θ η : ℝ} (hn : 0 ≤ θ + η)
    (rank : ∀ s, ∀ i ∈ π s, ∀ j ∉ π s, w s j - w s i ≤ θ)
    (predict : ∀ s, ∀ i ∈ π s, ∀ j ∉ π s, ∀ C : Finset I,
      C.card + 1 = k → i ∉ C → j ∉ C →
      score M β v s (insert j C) - score M β v s (insert i C) ≤ w s j - w s i + η)
    (x : S) : valueFunction M β hβ x - v x ≤
      (min k (Fintype.card I - k) : ℕ) * (θ + η) / (1 - (β : ℝ)) := by
  let V := valueFunction M β hβ
  let d := fun s ↦ V s - v s
  obtain ⟨s, _, hm⟩ := Finset.univ.exists_max_image d ⟨x, Finset.mem_univ _⟩
  obtain ⟨B, hB, he⟩ := attained M β V s
  have hv : V s = score M β V s B := (congrFun (fixed M β hβ) s).symm.trans he
  have hp : score M β v s (π s) = v s := congrFun eval s
  have ha := (menu s _).mp (feas s)
  have hb := (menu s _).mp hB
  have hu := exchange_bound (score M β v s) (π s) (δ := θ + η)
    (fun i hi j hj C hc h1 h2 ↦ (predict s i hi j hj C (hc.trans ha) h1 h2).trans
      (add_le_add_left (rank s i hi j hj) _)) B (hb.trans ha.symm)
  have hc : (B \ π s).card ≤ min k (Fintype.card I - k) := by
    refine le_min ((Finset.card_le_card Finset.sdiff_subset).trans_eq hb) ?_
    have sub : B \ π s ⊆ (π s)ᶜ := fun _ h ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2
    simpa only [Finset.card_compl, ha] using Finset.card_le_card sub
  have hh := hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hn)
  have hd : (M.row s B).expect V - (M.row s B).expect v ≤ d s := by
    rw [← MathEconLib.Probability.FinDist.expect_sub]
    exact ((M.row s B).expect_mono d (fun _ ↦ d s) (fun t ↦ hm t (Finset.mem_univ _))).trans_eq
      ((M.row s B).expect_const _)
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  refine (hm x (Finset.mem_univ _)).trans ((le_div_iff₀ (sub_pos.mpr hβ')).mpr ?_)
  rw [hp] at hh
  unfold score at hh hv
  have hs : d s = V s - v s := rfl
  linarith only [hs, hv, hh, mul_le_mul_of_nonneg_left hd β.coe_nonneg]

omit [Fintype I] in
include menu feas eval in
/-- When exchange predictions are exact, a policy realizes optimal welfare from every
starting state iff its chosen items weakly outrank the excluded ones. Ties are unrestricted. -/
theorem optimal_iff_ranked
    (exactSwap : ∀ s, ∀ i ∈ π s, ∀ j ∉ π s, ∀ C : Finset I,
      C.card + 1 = k → i ∉ C → j ∉ C →
      score M β v s (insert j C) - score M β v s (insert i C) = w s j - w s i) :
    v = valueFunction M β hβ ↔ ∀ s, ∀ i ∈ π s, ∀ j ∉ π s, w s j ≤ w s i := by
  constructor
  · intro he s i hi j hj
    have hc := (Finset.card_erase_add_one hi).trans ((menu s _).mp (feas s))
    have hj' : j ∉ (π s).erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
    have hd := exactSwap s i hi j hj _ hc (Finset.notMem_erase _ _) hj'
    rw [Finset.insert_erase hi] at hd
    have hm := score_le_bellman M β v s (a := insert j ((π s).erase i))
      ((menu s _).mpr ((Finset.card_insert_of_notMem hj').trans hc))
    have hv : bellman M β v s = v s := by rw [he, fixed]
    have hp : score M β v s (π s) = v s := congrFun eval s
    linarith only [hd, hm, hv, hp]
  · intro hr
    apply (contracts M β hβ).fixedPoint_unique
    funext s
    have hp : score M β v s (π s) = v s := congrFun eval s
    refine le_antisymm (Finset.sup'_le _ _ ?_)
      (hp.symm.le.trans (score_le_bellman M β v s (feas s)))
    intro B hB
    have ha := (menu s _).mp (feas s)
    have hu := exchange_bound (score M β v s) (π s) (δ := 0)
      (fun i hi j hj C hc h1 h2 ↦ (exactSwap s i hi j hj C (hc.trans ha) h1 h2).le.trans
        (sub_nonpos.mpr (hr s i hi j hj))) B (((menu s _).mp hB).trans ha.symm)
    rw [hp, mul_zero] at hu
    exact sub_nonpos.mp hu

open MathEconLib.Probability

private theorem farthest (A : Finset I) :
    ∃ B : Finset I, B.card = A.card ∧
      (B \ A).card = min A.card (Fintype.card I - A.card) := by
  rw [← Finset.card_compl]
  rcases le_total A.card Aᶜ.card with h | h
  · obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq h
    refine ⟨B, hc, ?_⟩
    have he : B \ A = B := by
      ext i
      exact ⟨fun hi ↦ (Finset.mem_sdiff.mp hi).1,
        fun hi ↦ Finset.mem_sdiff.mpr ⟨hi, Finset.mem_compl.mp (hB hi)⟩⟩
    rw [he, hc, min_eq_left h]
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq (Nat.sub_le A.card Aᶜ.card)
    have hd : Disjoint Aᶜ C := Finset.disjoint_left.mpr fun _ hi hj ↦
      Finset.mem_compl.mp hi (hC hj)
    refine ⟨Aᶜ ∪ C, by rw [Finset.card_union_of_disjoint hd, hc, Nat.add_sub_of_le h], ?_⟩
    have he : (Aᶜ ∪ C) \ A = Aᶜ := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_compl]
      tauto
    rw [he, min_eq_right h]

/-- A one-state planner can lose the entire bound. Each asset outside the incumbent
bundle pays δ per period. The audit assigns every asset index zero, so θ = 0 and η = δ. -/
noncomputable def persistent (A : Finset I) (δ : ℝ) : Model Unit (Finset I) where
  menu _ := Finset.univ.powersetCard A.card
  available _ := ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  reward _ B := ∑ i ∈ B, if i ∉ A then δ else 0
  row _ _ := FinDist.pure ()

theorem persistent_loss (A : Finset I) {δ : ℝ} (hδ : 0 ≤ δ) :
    policyStep (persistent A δ) β (fun _ ↦ A) (fun _ ↦ 0) = (fun _ ↦ 0) ∧
    valueFunction (persistent A δ) β hβ () =
      (min A.card (Fintype.card I - A.card) : ℕ) * δ / (1 - (β : ℝ)) := by
  let P := persistent A δ
  have hm : ∀ s B, B ∈ P.menu s ↔ B.card = A.card := by
    intro s B
    simp [P, persistent, Finset.mem_powersetCard]
  have hp : policyStep P β (fun _ ↦ A) (fun _ ↦ 0) = (fun _ ↦ 0) := by
    funext s
    simp only [policyStep, score, P, persistent, FinDist.expect_pure, mul_zero, add_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [hi]
  refine ⟨hp, le_antisymm ?_ ?_⟩
  · have hu := welfare_loss_le P β hβ (fun _ ↦ A) (fun _ ↦ 0) (fun _ _ ↦ 0)
      A.card hm (fun s ↦ (hm s A).mpr rfl) hp (θ := 0) (η := δ) (by simpa using hδ)
      (by intros; simp) (by
        intro s i hi j hj C _ hiC hjC
        simp [score, P, persistent, FinDist.expect_pure, Finset.sum_insert hiC,
          Finset.sum_insert hjC, hi, hj]) ()
    simpa only [sub_zero, zero_add] using hu
  · obtain ⟨B, hc, hd⟩ := farthest A
    let V := valueFunction P β hβ
    have hl : score P β V () B ≤ V () :=
      (score_le_bellman P β V () ((hm () B).mpr hc)).trans_eq (congrFun (fixed P β hβ) ())
    have he : P.reward () B = ((B \ A).card : ℝ) * δ := by
      simp only [P, persistent, ← Finset.sum_filter, Finset.filter_notMem_eq_sdiff,
        Finset.sum_const, nsmul_eq_mul]
    unfold score at hl
    rw [he, hd, show P.row () B = FinDist.pure () from rfl, FinDist.expect_pure] at hl
    have hb : (β : ℝ) < 1 := by exact_mod_cast hβ
    change _ ≤ V ()
    apply (div_le_iff₀ (sub_pos.mpr hb)).mpr
    linarith only [hl]

/-- Protecting both complementary assets pays one. No single replacement from
the incumbent pair helps, despite a strictly better feasible pair. -/
example :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    let u := fun C : Finset (Fin 4) ↦ if C = B then 1 else 0
    A.card = B.card ∧ u A < u B ∧ ∀ i ∈ A, ∀ j ∉ A, u (insert j (A.erase i)) ≤ u A := by
  decide

end MathEconLib.Examples.PreventionAllocation
