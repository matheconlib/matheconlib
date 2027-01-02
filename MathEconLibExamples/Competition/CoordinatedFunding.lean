/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.FieldPortfolio
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Coordinated research funding and prize budgets

A public announcement selects one efficient portfolio before participation.
Offers depend on that announcement. Risk-neutral labs with public costs
receive their own award on verifiable success. The research constraint
and the sponsor's cash constraint are separate. Weak participation allows
indifference. A positive expected margin removes it.

Compare Singer, *Budget Feasible Mechanisms*, for private-cost procurement.
Here we price participation under full information and success-only payment.
-/

@[expose] public section

namespace MathEconLibExamples.FieldPortfolio.Market

open MathEconLib.Probability ScientificDiversity

variable {L F Ω : Type*} (M : Market L F)

/-- Total real costs to be covered by expected awards. -/
noncomputable def floorCost (s : Finset L) := ∑ i ∈ s, M.cost i

/-- Expected prize expenditure for the participating set. -/
noncomputable def bill (a : L → ℝ) (s : Finset L) := ∑ i ∈ s, a i * M.chance i

/-- Realized expenditure in one success scenario. -/
noncomputable def payout (a : L → ℝ) (s : Finset L) (win : L → Bool) :=
  ∑ i ∈ s, if win i then a i else 0

/-- Correlations can change the cash reserve without changing the mean. -/
theorem mean_payout [Fintype Ω] (μ : FinDist Ω) (win : Ω → L → Bool)
    (a : L → ℝ) (s : Finset L)
    (marginal : ∀ i ∈ s, hit μ (fun w ↦ win w i) = M.chance i) :
    μ.expect (fun w ↦ payout a s (win w)) = M.bill a s := by
  simp only [payout, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum, bill]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← marginal i hi]
  simp only [hit, FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases e : win w i = true <;> simp [e, mul_comm]

/-- Any supported set must recover its costs in expectation. -/
theorem floor_le {a : L → ℝ} {s : Finset L} (ha : M.Accepts a s) :
    M.floorCost s ≤ M.bill a s :=
  Finset.sum_le_sum fun i hi ↦ (ha i).1 hi

section Offers
variable [DecidableEq L]

/-- Only signaled labs receive an offer. The margin is in expected dollars. -/
noncomputable def offer (s : Finset L) (r : ℝ) (i : L) :=
  if i ∈ s then (M.cost i + r) / M.chance i else 0

theorem offered (h : M.Regular) {s : Finset L} {i : L} (hi : i ∈ s) (r : ℝ) :
    M.offer s r i * M.chance i = M.cost i + r := by
  rw [offer, ite_eq_left hi, div_mul_cancel₀ _ (h.possible i).ne']

theorem offer_nonneg (h : M.Regular) (s : Finset L) {r : ℝ} (hr : 0 ≤ r) (i : L) :
    0 ≤ M.offer s r i := by
  unfold offer
  split
  · exact div_nonneg (add_nonneg (h.positive i).le hr) (h.possible i).le
  · exact le_rfl

/-- At zero margin the target is supported but acceptance can be weak. -/
theorem accepts_offer (h : M.Regular) (s : Finset L) {r : ℝ} (hr : 0 ≤ r) :
    M.Accepts (M.offer s r) s := by
  intro i
  constructor
  · intro hi
    rw [M.offered h hi]
    exact le_add_of_nonneg_right hr
  · intro hi
    rw [offer, ite_eq_right hi, zero_mul]
    exact (h.positive i).le

/-- A positive margin pins down the response without assuming tie-breaking. -/
theorem response_offer (h : M.Regular) (s t : Finset L) {r : ℝ} (hr : 0 < r) :
    M.Accepts (M.offer s r) t ↔ t = s := by
  constructor
  · intro a
    ext i
    constructor
    · intro hi
      by_contra hn
      have b := (a i).1 hi
      rw [offer, ite_eq_right hn, zero_mul] at b
      exact (h.positive i).not_ge b
    · intro hi
      by_contra hn
      have b := (a i).2 hn
      rw [M.offered h hi] at b
      exact (lt_add_of_pos_right _ hr).not_ge b
  · rintro rfl
    exact M.accepts_offer h _ hr.le

theorem offer_bill (h : M.Regular) (s : Finset L) (r : ℝ) :
    M.bill (M.offer s r) s = M.floorCost s + s.card * r := by
  unfold bill floorCost
  calc
    _ = ∑ i ∈ s, (M.cost i + r) := Finset.sum_congr rfl fun _ hi ↦ M.offered h hi r
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end Offers

/-- The minimum expected expenditure for weak implementation is attained. -/
theorem weak_budget (h : M.Regular) (s : Finset L) (B : ℝ) :
    (∃ a, (∀ i, 0 ≤ a i) ∧ M.Accepts a s ∧ M.bill a s ≤ B) ↔ M.floorCost s ≤ B := by
  classical
  constructor
  · rintro ⟨_, _, ha, hb⟩
    exact (M.floor_le ha).trans hb
  · intro hb
    exact ⟨_, M.offer_nonneg h s le_rfl, M.accepts_offer h s le_rfl,
      by simpa [M.offer_bill h] using hb⟩

private theorem must_gain {s : Finset L} {a : L → ℝ}
    (ha : ∀ t, M.Accepts a t ↔ t = s) (i : L) (hi : i ∈ s) :
    M.cost i < a i * M.chance i := by
  classical
  have acc := (ha s).mpr rfl
  refine lt_of_not_ge fun he ↦ ?_
  have drop : M.Accepts a (s.erase i) := by
    intro j
    rw [Finset.mem_erase]
    refine ⟨fun hj ↦ (acc j).1 hj.2, fun hj ↦ ?_⟩
    by_cases e : j = i
    · exact e.symm ▸ he
    · exact (acc j).2 fun hj' ↦ hj ⟨e, hj'⟩
  exact (Finset.erase_ne_self.mpr hi) ((ha _).mp drop)

/-- An indifferent participant can leave while everyone else still best responds. -/
theorem strict_cost {s : Finset L} (hs : s.Nonempty) {a : L → ℝ}
    (ha : ∀ t, M.Accepts a t ↔ t = s) : M.floorCost s < M.bill a s := by
  exact Finset.sum_lt_sum_of_nonempty hs (M.must_gain ha)

/-- Every strictly larger expected budget suffices, even without coordinated
acceptance at ties. For a nonempty target the lower endpoint is excluded. -/
theorem strict_budget (h : M.Regular) {s : Finset L} (hs : s.Nonempty) (B : ℝ) :
    (∃ a, (∀ i, 0 ≤ a i) ∧ (∀ t, M.Accepts a t ↔ t = s) ∧ M.bill a s ≤ B) ↔
      M.floorCost s < B := by
  classical
  constructor
  · rintro ⟨_, _, ha, hb⟩
    exact (M.strict_cost hs ha).trans_le hb
  · intro hb
    have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    have hr := div_pos (sub_pos.mpr hb) hc
    refine ⟨_, M.offer_nonneg h s hr.le, fun t ↦ M.response_offer h s t hr, ?_⟩
    rw [M.offer_bill h, mul_div_cancel₀ _ hc.ne']
    exact le_of_eq (add_sub_cancel _ _)

/-- Statewise minimum cash to support the target. The same award schedule
minimizes every payout, so the scenario family can encode arbitrary dependence. -/
theorem cash_budget (h : M.Regular) (s : Finset L) (win : Ω → L → Bool) (B : ℝ) :
    (∃ a, (∀ i, 0 ≤ a i) ∧ M.Accepts a s ∧ ∀ w, payout a s (win w) ≤ B) ↔
      ∀ w, (∑ i ∈ s, if win w i then M.cost i / M.chance i else 0) ≤ B := by
  classical
  constructor
  · rintro ⟨a, _, ha, hb⟩ w
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hb w)
    split
    · exact (div_le_iff₀ (h.possible i)).mpr ((ha i).1 hi)
    · exact le_rfl
  · intro hb
    refine ⟨_, M.offer_nonneg h s le_rfl, M.accepts_offer h s le_rfl, fun w ↦ ?_⟩
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hb w)
    simp [offer, hi]

/-- Exact hard cap for unique participation when every subset can succeed.
Use the scenario test above for a restricted support with weak participation. -/
theorem strict_cash (h : M.Regular) {s : Finset L} (hs : s.Nonempty) (B : ℝ) :
    (∃ a, (∀ i, 0 ≤ a i) ∧ (∀ t, M.Accepts a t ↔ t = s) ∧
      ∀ win, payout a s win ≤ B) ↔ (∑ i ∈ s, M.cost i / M.chance i) < B := by
  classical
  constructor
  · rintro ⟨a, _, ha, hb⟩
    have all : ∑ i ∈ s, a i ≤ B := by simpa [payout] using hb (fun _ ↦ true)
    exact lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty hs fun i hi ↦
      (div_lt_iff₀ (h.possible i)).mpr (M.must_gain ha i hi)) all
  · intro hb
    let d := (B - ∑ i ∈ s, M.cost i / M.chance i) / s.card
    have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    have hd : 0 < d := div_pos (sub_pos.mpr hb) hc
    let a := fun i ↦ if i ∈ s then M.cost i / M.chance i + d else 0
    have nn (i) : 0 ≤ a i := by
      unfold a
      split
      · exact (add_pos (div_pos (h.positive i) (h.possible i)) hd).le
      · exact le_rfl
    have gain (i) (hi : i ∈ s) : M.cost i < a i * M.chance i := by
      rw [← div_lt_iff₀ (h.possible i)]
      simp [a, hi, hd]
    have out (i) (hi : i ∉ s) : a i * M.chance i < M.cost i := by
      simpa [a, hi] using h.positive i
    refine ⟨a, nn, fun t ↦ ⟨fun ht ↦ ?_, ?_⟩, fun win ↦ ?_⟩
    · ext i
      exact ⟨fun hi ↦ Classical.byContradiction fun hn ↦ (out i hn).not_ge ((ht i).1 hi),
        fun hi ↦ Classical.byContradiction fun hn ↦ (gain i hi).not_ge ((ht i).2 hn)⟩
    · rintro rfl i
      exact ⟨fun hi ↦ (gain i hi).le, fun hi ↦ (out i hi).le⟩
    · calc
        payout a s win ≤ ∑ i ∈ s, a i := by
          apply Finset.sum_le_sum
          intro i _
          split
          · exact le_rfl
          · exact nn i
        _ = ∑ i ∈ s, (M.cost i / M.chance i + d) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [a, hi]
        _ = B := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          unfold d
          rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel]

variable [Fintype F] [DecidableEq F]

/-- A public signal can reproduce the entire efficient correspondence.
Even if independent fixed prizes fail, each announcement induces exactly
one affordable portfolio, with no external participation tie-break. -/
theorem coordinated [DecidableEq L] (h : M.Regular) {r : ℝ} (hr : 0 < r) (t : Finset L) :
    (∃ s, M.Optimal s ∧ M.Accepts (M.offer s r) t) ↔ M.Optimal t ∧ M.Fits t := by
  simp only [M.response_offer h _ _ hr]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hs, hs.1⟩
  · exact fun ht ↦ ⟨t, ht.1, rfl⟩

/-- One expected appropriation covers the entire efficient correspondence
with unique responses precisely when it strictly covers every nonempty
efficient signal. The empty signal needs no expenditure. -/
theorem menu_budget (h : M.Regular) {B : ℝ} (hb : 0 ≤ B) :
    (∃ policy : Finset L → L → ℝ, ∀ s, M.Optimal s →
      (∀ i, 0 ≤ policy s i) ∧ (∀ t, M.Accepts (policy s) t ↔ t = s) ∧
        M.bill (policy s) s ≤ B) ↔
      ∀ s, M.Optimal s → s.Nonempty → M.floorCost s < B := by
  classical
  constructor
  · rintro ⟨p, hp⟩ s hs hn
    exact (M.strict_budget h hn B).mp ⟨p s, hp s hs⟩
  · intro bound
    have one (s : Finset L) : ∃ a, M.Optimal s →
        (∀ i, 0 ≤ a i) ∧ (∀ t, M.Accepts a t ↔ t = s) ∧ M.bill a s ≤ B := by
      by_cases hs : M.Optimal s
      · rcases s.eq_empty_or_nonempty with rfl | hn
        · exact ⟨_, fun _ ↦ ⟨M.offer_nonneg h ∅ zero_le_one,
            fun t ↦ M.response_offer h ∅ t zero_lt_one, by simpa [bill] using hb⟩⟩
        obtain ⟨a, ha⟩ := (M.strict_budget h hn B).mpr (bound s hs hn)
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨fun _ ↦ 0, fun h' ↦ (hs h').elim⟩
    exact Classical.axiomOfChoice one

/-- Select a least expensive efficient signal. The lower bound covers
all alternative weakly supported efficient portfolios and all award vectors. -/
theorem cheapest [Finite L] (h : M.Regular) :
    ∃ s a, M.Optimal s ∧ (∀ i, 0 ≤ a i) ∧ M.Accepts a s ∧
      M.bill a s = M.floorCost s ∧
      ∀ t b, M.Optimal t → M.Accepts b t → M.bill a s ≤ M.bill b t := by
  classical
  let _ := Fintype.ofFinite L
  obtain ⟨u, hu⟩ := M.exists_optimal h.budget
  let menu := Finset.univ.filter M.Optimal
  have hn : menu.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  obtain ⟨s, hs, best⟩ := menu.exists_min_image M.floorCost hn
  have eq : M.bill (M.offer s 0) s = M.floorCost s := by simp [M.offer_bill h]
  refine ⟨s, _, (Finset.mem_filter.mp hs).2, M.offer_nonneg h s le_rfl,
    M.accepts_offer h s le_rfl, eq, fun t b ht hb ↦ ?_⟩
  rw [eq]
  exact (best t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)).trans (M.floor_le hb)

end MathEconLibExamples.FieldPortfolio.Market
