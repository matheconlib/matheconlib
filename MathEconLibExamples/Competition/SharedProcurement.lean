/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.TruthfulFunding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Joint procurement with correlated discovery and a hard cash cap

A report profile x lists all lab costs. With a Cartesian domain this is
dominant-strategy procurement. On a restricted domain only deviations that
stay in the domain are tested. Risk-neutral labs are paid on own success,
with a fixed amount per winning bid, independent of other realized outcomes.

The highest winning cost on a finite grid is an attained minimum expected
payment. This specializes the threshold characterization in single-parameter
procurement (see Singer, Budget Feasible Mechanisms, 2010). The planner can
therefore search finite allocation tables instead of real-valued contracts.
-/

@[expose] public section

namespace MathEconLibExamples.SharedProcurement

open MathEconLib.Probability FieldPortfolio

/-- X indexes joint reports, L labs and Ω the scenarios in which payouts
must be honored. All costs are nonnegative and success chances positive. -/
structure Model (X L Ω : Type*) where
  cost : X → L → ℝ
  p : L → ℝ
  win : Ω → L → Bool
  value : Finset L → ℝ
  budget : ℝ
  costs : ∀ x i, 0 ≤ cost x i
  positive : ∀ i, 0 < p i
  cash : 0 ≤ budget

variable {X L Ω : Type*}

/-- A single discovery pays H once. The joint law is unrestricted.
Every listed state is covered, even if assigned zero probability. -/
noncomputable def science [Fintype Ω] (μ : FinDist Ω) (win : Ω → L → Bool)
    (cost : X → L → ℝ) (H B : ℝ) (hc : ∀ x i, 0 ≤ cost x i)
    (hp : ∀ i, 0 < ScientificDiversity.hit μ (fun w ↦ win w i)) (hb : 0 ≤ B) :
    Model X L Ω where
  cost := cost
  p i := ScientificDiversity.hit μ (fun w ↦ win w i)
  win := win
  value s := H * ScientificDiversity.hit μ 
    (fun w ↦ decide (0 < (s.filter fun i ↦ win w i = true).card))
  budget := B
  costs := hc
  positive := hp
  cash := hb

namespace Model

variable (M : Model X L Ω) (a : X → Finset L) (r : X → L → ℝ)

/-- Only lab i changes its report. -/
def Same (i : L) (x y : X) := ∀ j, j ≠ i → M.cost x j = M.cost y j

/-- Expected utility at true profile x from submitting profile y. -/
noncomputable def utility (i : L) (x y : X) : ℝ := by
  classical
  exact if i ∈ a y then r y i * M.p i - M.cost x i else 0

/-- Individual rationality and truthful reporting, in expectation. -/
def Honest := ∀ i x, 0 ≤ M.utility a r i x x ∧
  ∀ y, M.Same i x y → M.utility a r i x y ≤ M.utility a r i x x

/-- One treasury pays all successful winners simultaneously. -/
def Solvent := ∀ x w, Market.payout (r x) (a x) (M.win w) ≤ M.budget

/-- A strictly cheaper deviation from a winning cost must win too. -/
def Downward := ∀ i x y, M.Same i x y → i ∈ a y → M.cost x i < M.cost y i → i ∈ a x

/-- Each winning lab must receive enough to cover every other winning
report it can make. This also pins down a lower bound on the joint bill. -/
theorem cover (h : M.Honest a r) {i : L} {x y : X} (e : M.Same i x y)
    (hx : i ∈ a x) (hy : i ∈ a y) : M.cost y i ≤ r x i * M.p i := by
  have ir := (h i y).1
  have ic := (h i x).2 y e
  simp only [utility, ite_eq_left hy, ite_eq_left hx] at ir ic
  linarith

theorem downward (h : M.Honest a r) : M.Downward a := by
  intro i x y e hy lt
  by_contra hx
  have ir := (h i y).1
  have ic := (h i x).2 y e
  simp only [utility, ite_eq_left hy, ite_eq_right hx] at ir ic
  linarith

variable [Fintype X]

/-- Winning profiles holding all other reports fixed. -/
noncomputable def bids (x : X) (i : L) : Finset X := by
  classical
  exact Finset.univ.filter fun y ↦ M.Same i x y ∧ i ∈ a y

private theorem bids_mem {x y : X} {i : L} :
    y ∈ M.bids a x i ↔ M.Same i x y ∧ i ∈ a y := by
  classical
  simp [bids]

/-- Minimum success-contingent award. Losing bids receive no transfers. -/
noncomputable def award (x : X) (i : L) : ℝ := by
  classical
  let s := M.bids a x i
  exact if h : s.Nonempty then M.cost (s.exists_max_image (fun y ↦ M.cost y i) h).choose i /
    M.p i else 0

private theorem highest {x : X} {i : L} (hx : i ∈ a x) :
    ∃ y, M.Same i x y ∧ i ∈ a y ∧ M.award a x i * M.p i = M.cost y i ∧
      ∀ z, M.Same i x z → i ∈ a z → M.cost z i ≤ M.cost y i := by
  have hn : (M.bids a x i).Nonempty :=
    ⟨x, (M.bids_mem a).mpr ⟨fun _ _ ↦ rfl, hx⟩⟩
  let e := (M.bids a x i).exists_max_image (fun y ↦ M.cost y i) hn
  obtain ⟨he, hy⟩ := (M.bids_mem a).mp e.choose_spec.1
  refine ⟨e.choose, he, hy, ?_, 
    fun z hz f ↦ e.choose_spec.2 z ((M.bids_mem a).mpr ⟨hz, f⟩)⟩
  unfold award
  rw [dite_eq_left hn, div_mul_cancel₀ _ (M.positive i).ne']

theorem least (h : M.Honest a r) {x : X} {i : L} (hx : i ∈ a x) :
    M.award a x i ≤ r x i := by
  obtain ⟨_, e, hy, eq, _⟩ := M.highest a hx
  apply le_of_mul_le_mul_right _ (M.positive i)
  rw [eq]
  exact M.cover a r h e hx hy

theorem truthful (d : M.Downward a) : M.Honest a (M.award a) := by
  intro i x
  have ir : 0 ≤ M.utility a (M.award a) i x x := by
    by_cases hx : i ∈ a x
    · obtain ⟨_, _, _, eq, bound⟩ := M.highest a hx
      rw [utility, ite_eq_left hx, eq]
      exact sub_nonneg.mpr (bound x (fun _ _ ↦ rfl) hx)
    · simp [utility, hx]
  refine ⟨ir, fun y e ↦ ?_⟩
  by_cases hy : i ∈ a y
  · obtain ⟨z, ey, hz, eq, _⟩ := M.highest a hy
    have ez : M.Same i x z := fun j hj ↦ (e j hj).trans (ey j hj)
    rw [utility, ite_eq_left hy, eq]
    by_cases hx : i ∈ a x
    · obtain ⟨_, _, _, pay, bound⟩ := M.highest a hx
      rw [utility, ite_eq_left hx, pay]
      have le := bound z ez hz
      linarith
    · exact (sub_nonpos.mpr (le_of_not_gt (mt (d i x z ez hz) hx))).trans ir
  · rw [utility, ite_eq_right hy]
    exact ir

/-- A finite test for existence of a truthful, voluntary and jointly
affordable prize schedule implementing the allocation table. -/
theorem implement_iff :
    (∃ pay, M.Honest a pay ∧ M.Solvent a pay) ↔ M.Downward a ∧ M.Solvent a (M.award a) := by
  constructor
  · rintro ⟨pay, h, cap⟩
    refine ⟨M.downward a pay h, fun x w ↦ ?_⟩
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (cap x w)
    split
    · exact M.least a pay h hi
    · exact le_rfl
  · exact fun h ↦ ⟨_, M.truthful a h.1, h.2⟩

/-- A public-cost planner can reimburse each lab exactly in expectation.
The same cash cap applies in every listed outcome. -/
def Affordable (x : X) (s : Finset L) :=
  ∀ w, Market.payout (fun i ↦ M.cost x i / M.p i) s (M.win w) ≤ M.budget

/-- Expected value of research net of real costs. -/
noncomputable def welfare (x : X) (s : Finset L) := M.value s - ∑ i ∈ s, M.cost x i

/-- A uniform bound against every public-cost comparator. -/
def Within (D : ℝ) := ∀ x s, M.Affordable x s →
  M.welfare x s - M.welfare x (a x) ≤ D

omit [Fintype X] in
theorem affordable (h : M.Honest a r) (cap : M.Solvent a r) (x : X) : M.Affordable x (a x) := by
  intro w
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (cap x w)
  split
  · exact (div_le_iff₀ (M.positive i)).mpr (M.cover a r h (fun _ _ ↦ rfl) hi hi)
  · exact le_rfl

variable [Fintype L] [Nonempty X]

/-- Worst loss across reports and affordable portfolios. -/
noncomputable def regret : ℝ := by
  classical
  let test : Finset (X × Finset L) := Finset.univ.filter fun z ↦ M.Affordable z.1 z.2
  have hn : test.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨(x, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w ↦
      by simpa [Market.payout] using M.cash⟩⟩
  exact test.sup' hn fun z ↦ M.welfare z.1 z.2 - M.welfare z.1 (a z.1)

theorem regret_iff (D : ℝ) : M.regret a ≤ D ↔ M.Within a D := by
  classical
  unfold regret
  simp [Finset.sup'_le_iff, Within]

/-- The exact minimax guarantee is attained by a table of winners with
minimum awards. All alternatives, including arbitrary real prizes, are
covered by the lower bound. -/
theorem minimax :
    ∃ best : X → Finset L, M.Honest best (M.award best) ∧ M.Solvent best (M.award best) ∧
      ∀ D, (∃ b pay, M.Honest b pay ∧ M.Solvent b pay ∧ M.Within b D) ↔
         M.regret best ≤ D := by
  classical
  let menu : Finset (X → Finset L) :=
    Finset.univ.filter fun b ↦ M.Downward b ∧ M.Solvent b (M.award b)
  have hn : menu.Nonempty := by
    refine ⟨fun _ ↦ ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp [Downward]
    · intro x w
      simpa [Market.payout] using M.cash
  obtain ⟨b, hb, leastLoss⟩ := menu.exists_min_image (fun t ↦ M.regret t) hn
  obtain ⟨d, cap⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨b, M.truthful b d, cap, fun D ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, pay, ht, ct, bound⟩
    have mem : t ∈ menu := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (M.implement_iff t).mp ⟨pay, ht, ct⟩⟩
    exact (leastLoss t mem).trans ((M.regret_iff t D).mpr bound)
  · intro bound
    exact ⟨b, _, M.truthful b d, cap, (M.regret_iff b D).mp bound⟩

end Model

end MathEconLibExamples.SharedProcurement
