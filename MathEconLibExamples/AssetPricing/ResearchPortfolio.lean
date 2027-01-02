/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.FactorInformation
import Mathlib.Tactic.Linarith

/-!
# Buying research under a shared budget

Choose a bundle before observing any reports. The premium policy can then use the
baseline and the purchased coordinates. A fee consumes budget and enters welfare once.
The benchmark, timing and quadratic trading cost are those of FactorInformation.

Joint information value need not equal the sum of standalone values. For background,
see Krause and Guestrin (2005), *Optimal Nonmyopic Value of Information in Graphical
Models*, and Chen and Waggoner (2016), *Informational Substitutes*.
-/

@[expose] public section

namespace MathEconLibExamples.ResearchPortfolio

open FactorInformation

variable {S T J K : Type*} {D : J → Type*} [Fintype K]
variable (μ : ℕ → ℝ) (β : S → ℕ → K → ℝ) (base : S → T)
variable (report : ∀ j, S → D j) (cost : J → ℝ)

/-- Only purchased reports appear in the observation. -/
def observe (A : Finset J) (s : S) : T × ((j : A) → D j.val) :=
  (base s, fun j ↦ report j.val s)

/-- Total fee in the same units as the welfare guarantee. -/
noncomputable def fee (A : Finset J) : ℝ := ∑ j ∈ A, cost j

/-- A joint radius exists for every bundle whenever the baseline has a finite optimum. -/
theorem joint_radii {R : ℝ} (h : Optimal μ β base R) :
    ∃ r : Finset J → ℝ, ∀ A, Optimal μ β (observe base report A) (r A) := by
  have he (A : Finset J) := refinement μ β base h (observe base report A) Prod.fst (fun _ ↦ rfl)
  choose r hr _ using he
  exact ⟨r, hr⟩

variable {γ R B : ℝ} {r : Finset J → ℝ}

/-- Adding reports weakly reduces the optimal radius, even for redundant signals. -/
theorem radius_antitone (hr : ∀ A, Optimal μ β (observe base report A) (r A)) :
    Antitone r := by
  intro A C h
  obtain ⟨t, ht, hle⟩ := refinement μ β _ (hr A) (observe base report C)
    (fun y ↦ (y.1, fun j ↦ y.2 ⟨j.val, h j.property⟩)) (fun _ ↦ rfl)
  exact (hr C).2 ht.1 |>.trans hle

/-- Guaranteed improvement before paying for the reports. -/
noncomputable def gross (γ R : ℝ) (r : Finset J → ℝ) (A : Finset J) : ℝ :=
  willingness γ R (r A)

/-- The empty purchase has exactly zero gross value. -/
theorem empty_value (h : Optimal μ β base R)
    (hr : ∀ A, Optimal μ β (observe base report A) (r A)) :
    gross γ R r ∅ = 0 := by
  obtain ⟨x, hx, h1⟩ := refinement μ β _ h (observe base report ∅) Prod.fst (fun _ ↦ rfl)
  obtain ⟨y, hy, h2⟩ := refinement μ β _ (hr ∅) base
    (fun t ↦ (t, fun j ↦ False.elim (Finset.notMem_empty _ j.property))) (by
      intro s
      refine Prod.ext rfl ?_
      funext j
      exact False.elim (Finset.notMem_empty _ j.property))
  have he : r ∅ = R := le_antisymm (((hr ∅).2 hx.1).trans h1) ((h.2 hy.1).trans h2)
  simp [gross, willingness, he]

theorem gross_mono (hg : 0 < γ)
    (hr : ∀ A, Optimal μ β (observe base report A) (r A)) :
    Monotone (gross γ R r) := by
  intro A C h
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left ((sq_le_sq₀ (hr C).1.1 (hr A).1.1).mpr
      (radius_antitone μ β base report hr h)) _) (by positivity)

/-- A feasible bundle whose guaranteed net value dominates every feasible alternative. -/
def Best (menu : Finset J) (B : ℝ) (v : Finset J → ℝ) (A : Finset J) : Prop :=
  A ⊆ menu ∧ fee cost A ≤ B ∧ ∀ C ⊆ menu, fee cost C ≤ B →
    v C - fee cost C ≤ v A - fee cost A

/-- Exact finite selection. Prices of bundles may include complementarities. -/
theorem exists_best (menu : Finset J) (hb : 0 ≤ B) (v : Finset J → ℝ) :
    ∃ A, Best cost menu B v A := by
  classical
  let choices := menu.powerset.filter (fun A ↦ fee cost A ≤ B)
  have h : ∅ ∈ choices := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa [fee] using hb⟩
  obtain ⟨A, ha, hm⟩ := choices.exists_max_image (fun C ↦ v C - fee cost C) ⟨_, h⟩
  obtain ⟨hs, hf⟩ := Finset.mem_filter.mp ha
  exact ⟨A, Finset.mem_powerset.mp hs, hf, fun C hc hB ↦
    hm C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hc, hB⟩)⟩

section Search

variable [DecidableEq J]

/-- Evidence that no completion beats a target. L contains mandatory purchases
and W lists the undecided ones. The value bound grants every undecided report
for free. A split covers both possible decisions on j. -/
inductive Bound (B : ℝ) (v : Finset J → ℝ) (target : ℝ) : Finset J → Finset J → Prop
  | over {L W} (h : B < fee cost L) : Bound B v target L W
  | prune {L W} (h : v (L ∪ W) - fee cost L ≤ target) : Bound B v target L W
  | split {L W j} (skip : Bound B v target L W) (buy : Bound B v target (insert j L) W) :
      Bound B v target L (insert j W)

/-- A search certificate is sound and complete. At worst it splits down to
individual bundles. The early exits use only fee and gross value monotonicity. -/
theorem bound_iff (hc : ∀ j, 0 ≤ cost j) {v : Finset J → ℝ} (hv : Monotone v)
    (target : ℝ) (L W : Finset J) :
    Bound cost B v target L W ↔
      ∀ A, L ⊆ A → A ⊆ L ∪ W → fee cost A ≤ B → v A - fee cost A ≤ target := by
  have hm : Monotone (fee cost) :=
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ ↦ hc j)
  constructor
  · intro h
    induction h with
    | over h => exact fun _ hL _ hb ↦ False.elim (h.not_ge ((hm hL).trans hb))
    | prune h => exact fun _ hL hU _ ↦ (sub_le_sub (hv hU) (hm hL)).trans h
    | @split L W j _ _ ih₁ ih₂ =>
      intro A hL hU hb
      by_cases hj : j ∈ A
      · apply ih₂ A (Finset.insert_subset_iff.mpr ⟨hj, hL⟩) _ hb
        intro i hi
        specialize hU hi
        simp only [Finset.mem_union, Finset.mem_insert] at hU ⊢
        tauto
      · apply ih₁ A hL _ hb
        intro i hi
        have hn : i ≠ j := by rintro rfl; contradiction
        simpa [hn] using hU hi
  · induction W using Finset.induction_on generalizing L with
    | empty =>
      intro h
      rcases le_or_gt (fee cost L) B with hb | hb
      · apply Bound.prune
        simpa using h L (Finset.Subset.refl L) Finset.subset_union_left hb
      · exact Bound.over hb
    | @insert j W _ ih =>
      intro h
      apply Bound.split
      · apply ih
        exact fun A hl hu ↦ h A hl (hu.trans (Finset.union_subset_union
          (Finset.Subset.refl L) (Finset.subset_insert _ _)))
      · apply ih
        intro A hl hu
        apply h A ((Finset.subset_insert _ _).trans hl)
        refine hu.trans ?_
        intro i hi
        simp only [Finset.mem_union, Finset.mem_insert] at hi ⊢
        tauto

end Search

/-- Net improvement g is secured by one policy against every baseline regret
guarantee, every scenario and every finite trading menu. -/
def Secures (γ : ℝ) (A : Finset J) (g : ℝ) : Prop :=
  ∃ q, ∀ L, (∃ p, ∀ s I, regret μ β base γ p s I ≤ L) →
    ∀ s I, regret μ β (observe base report A) γ q s I + fee cost A + g ≤ L

variable [Nonempty S]

/-- Exact net welfare from any bundle, including joint and redundant signals. -/
theorem secures_iff (hg : 0 < γ) (h : Optimal μ β base R)
    (hr : ∀ A, Optimal μ β (observe base report A) (r A)) (A : Finset J) (g : ℝ) :
    Secures μ β base report cost γ A g ↔ g ≤ gross γ R r A - fee cost A := by
  rw [Secures, welfare_gain_iff μ β base hg h _ (hr A), gross]
  constructor <;> intro hl <;> linarith

/-- An affordable portfolio wins the research competition exactly when it
can match every improvement that any affordable portfolio can guarantee. -/
theorem best_iff (hg : 0 < γ) (h : Optimal μ β base R)
    (hr : ∀ A, Optimal μ β (observe base report A) (r A)) (menu A : Finset J) :
    Best cost menu B (gross γ R r) A ↔ A ⊆ menu ∧ fee cost A ≤ B ∧
      ∀ C ⊆ menu, fee cost C ≤ B → ∀ g, Secures μ β base report cost γ C g →
        Secures μ β base report cost γ A g := by
  simp only [secures_iff μ β base report cost hg h hr, Best]
  constructor
  · exact fun ⟨hs, hf, hm⟩ ↦ ⟨hs, hf, fun C hc hb _ he ↦ he.trans (hm C hc hb)⟩
  · exact fun ⟨hs, hf, hm⟩ ↦ ⟨hs, hf, fun C hc hb ↦ hm C hc hb _ le_rfl⟩

omit [Nonempty S] in
/-- A finite certificate for the exact optimizer test, allowing ties. -/
theorem best_iff_bound [DecidableEq J] (hc : ∀ j, 0 ≤ cost j) (hg : 0 < γ)
    (hr : ∀ A, Optimal μ β (observe base report A) (r A)) (menu A : Finset J) :
    Best cost menu B (gross γ R r) A ↔ A ⊆ menu ∧ fee cost A ≤ B ∧
      Bound cost B (gross γ R r) (gross γ R r A - fee cost A) ∅ menu := by
  rw [bound_iff cost hc (gross_mono μ β base report hg hr)]
  simp [Best]

/-- A shared budget admits a maximizing bundle and an attaining signal policy.
Buying nothing is feasible, hence the optimal net improvement is nonnegative. -/
theorem optimal_acquisition (hg : 0 < γ) (h : Optimal μ β base R)
    (menu : Finset J) (hb : 0 ≤ B) :
    ∃ A ⊆ menu, fee cost A ≤ B ∧ ∃ g : ℝ, 0 ≤ g ∧
      Secures μ β base report cost γ A g ∧
      ∀ C ⊆ menu, fee cost C ≤ B → ∀ z, Secures μ β base report cost γ C z → z ≤ g := by
  obtain ⟨ρ, hr⟩ := joint_radii μ β base report h
  obtain ⟨A, ha, hf, hm⟩ := exists_best cost menu hb (gross γ R ρ)
  have he := secures_iff μ β base report cost hg h hr
  refine ⟨A, ha, hf, gross γ R ρ A - fee cost A, ?_, (he _ _).mpr le_rfl,
    fun C hc hB z hz ↦ ((he C z).mp hz).trans (hm C hc hB)⟩
  have h0 := hm ∅ (Finset.empty_subset _) (by simpa [fee] using hb)
  simpa only [empty_value μ β base report h hr, fee, Finset.sum_empty, sub_zero] using h0

/-- A strictly inferior bundle cannot match the winner even by changing its
premium policy. Each attempted policy has a finite violating trading menu. -/
theorem inferior_witness (hg : 0 < γ) (h : Optimal μ β base R)
    (hr : ∀ A, Optimal μ β (observe base report A) (r A)) (A C : Finset J)
    (hlt : gross γ R r C - fee cost C < gross γ R r A - fee cost A) :
    ∀ q, ∃ s I, R ^ 2 / (2 * γ) <
      regret μ β (observe base report C) γ q s I + fee cost C +
        (gross γ R r A - fee cost A) := by
  intro q
  have hf : willingness γ R (r C) < fee cost C + (gross γ R r A - fee cost A) := by
    change gross γ R r C < _
    linarith
  simpa only [add_assoc] using overpriced μ β base hg h _ (hr C) hf q

end MathEconLibExamples.ResearchPortfolio
