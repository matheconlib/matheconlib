/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.StudyDisplacement
import Mathlib.Tactic.Linarith

/-!
# External research grants and construction reserves

A donor pays part of a study bill before construction. The original menu
contains the affordable bundles. Full restoration means retaining the best
expected informed construction payoff, with feasibility in every report.
It need not preserve every bundle. The domestic government must also weakly
prefer participation to its best fixed choice.

See MathEconLib #1730, extending the displacement model in #1728.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.StudyGrant

open Probability SharedStudy StudyDisplacement ServiceCover

variable {I T : Type*} [Fintype T] (π : FinDist T) (g : T → I → ℝ) (c : I → ℝ)
  {F : Finset (Finset I)} (h : F.Nonempty)

/-- A construction reserve supports some full-value policy, including on ties. -/
def Fits (r : ℝ) : Prop :=
  ∃ b : T → Finset I, (∀ t, b t ∈ F ∧ cost c (b t) ≤ r) ∧
    π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) = π.expect (fun t ↦ best c h (g t))

/-- Full restoration can be tested at actual construction bills. -/
theorem fits_iff_cutoff (r : ℝ) :
    Fits π g c h r ↔ ∃ s : F, cost c s.val ≤ r ∧
      informed π g c s = π.expect (fun t ↦ best c h (g t)) := by
  constructor
  · rintro ⟨b, hb, he⟩
    have hn : (Finset.univ : Finset T).Nonempty := by
      by_contra hn
      have hz := π.sum_one
      rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hz
      exact zero_ne_one hz
    obtain ⟨t, _, ht⟩ := Finset.univ.exists_max_image (fun a ↦ cost c (b a)) hn
    let s : F := ⟨b t, (hb t).1⟩
    refine ⟨s, (hb t).2, le_antisymm ?_ ?_⟩
    · obtain ⟨u, hu, hv⟩ := (informed_optimum π g c (cutoff_nonempty c s)).1
      exact (informed_optimum π g c h).2 ⟨u, fun a ↦ (Finset.mem_filter.mp (hu a)).1, hv⟩
    · exact (informed_optimum π g c (cutoff_nonempty c s)).2
        ⟨b, fun a ↦ Finset.mem_filter.mpr ⟨(hb a).1, ht a (Finset.mem_univ a)⟩, he⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨b, hb, hv⟩ := (informed_optimum π g c (cutoff_nonempty c s)).1
    refine ⟨b, fun t ↦ ?_, hv.trans he⟩
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp (hb t)
    exact ⟨hm, hc.trans hs⟩

/-- The cheapest full-value cutoff exists. No uniqueness of the optimal policy is needed. -/
theorem exists_reserve : ∃ r, IsLeast {q | Fits π g c h q} r := by
  classical
  obtain ⟨s, _, hs⟩ := F.exists_max_image (cost c) h
  obtain ⟨b, hb, he⟩ := (informed_optimum π g c h).1
  obtain ⟨u, _, hu⟩ := (fits_iff_cutoff π g c h (cost c s)).mp
    ⟨b, fun t ↦ ⟨hb t, hs _ (hb t)⟩, he⟩
  let good := F.attach.filter fun v ↦ informed π g c v = π.expect (fun t ↦ best c h (g t))
  have hn : good.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩⟩
  obtain ⟨v, hv, hm⟩ := good.exists_min_image (fun a ↦ cost c a.val) hn
  refine ⟨cost c v.val, (fits_iff_cutoff π g c h _).mpr
    ⟨v, le_rfl, (Finset.mem_filter.mp hv).2⟩, ?_⟩
  intro r hr
  obtain ⟨a, ha, heq⟩ := (fits_iff_cutoff π g c h r).mp hr
  exact (hm a (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq⟩)).trans ha

/-- Least construction bill sufficient to retain the informed optimum. -/
def reserve : ℝ := (exists_reserve π g c h).choose

/-- Budget slack is usable even when the original optimum has ties. -/
theorem fits_iff (r : ℝ) : Fits π g c h r ↔ reserve π g c h ≤ r := by
  have hs := (exists_reserve π g c h).choose_spec
  refine ⟨fun hr ↦ hs.2 hr, fun hr ↦ ?_⟩
  obtain ⟨b, hb, he⟩ := hs.1
  exact ⟨b, fun t ↦ ⟨(hb t).1, (hb t).2.trans hr⟩, he⟩

variable (B P : ℝ)

/-- Grants are earmarked for the study. Domestic participation is evaluated
at the actual policy that retains full informed construction value. -/
def Restores (G : ℝ) : Prop :=
  0 ≤ G ∧ G ≤ P ∧ ∃ b : T → Finset I,
    (∀ t, b t ∈ F ∧ cost c (b t) + (P - G) ≤ B) ∧
    π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) = π.expect (fun t ↦ best c h (g t)) ∧
    best c h (prior π g) ≤ π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) - (P - G)

/-- The grant must cover both the cash shortfall and any excess of the
study price over its separate-budget information value. -/
def minimumGrant : ℝ :=
  max 0 (max (P + reserve π g c h - B) (P - fee π g c h))

/-- Necessary and sufficient conditions, with the bill itself as the grant cap. -/
theorem restores_iff (G : ℝ) :
    Restores π g c h B P G ↔ minimumGrant π g c h B P ≤ G ∧ G ≤ P := by
  unfold minimumGrant
  rw [max_le_iff, max_le_iff]
  constructor
  · rintro ⟨hg, hcap, b, hb, he, hp⟩
    have hr := (fits_iff π g c h (B - (P - G))).mp
      ⟨b, fun t ↦ ⟨(hb t).1, le_sub_iff_add_le.mpr (hb t).2⟩, he⟩
    unfold fee
    exact ⟨⟨hg, by constructor <;> linarith⟩, hcap⟩
  · rintro ⟨⟨hg, hr, hp⟩, hcap⟩
    obtain ⟨b, hb, he⟩ := (fits_iff π g c h (B - (P - G))).mpr (by linarith)
    refine ⟨hg, hcap, b, fun t ↦ ⟨(hb t).1, le_sub_iff_add_le.mp (hb t).2⟩, he, ?_⟩
    unfold fee at hp
    linarith

/-- A nonnegative research bill can always be covered when construction was
initially feasible. The lower endpoint actually works. -/
theorem minimum_attained (hB : ∀ s ∈ F, cost c s ≤ B) (hP : 0 ≤ P) :
    IsLeast {G | Restores π g c h B P G} (minimumGrant π g c h B P) := by
  obtain ⟨b, hb, he⟩ := (informed_optimum π g c h).1
  have hr := (fits_iff π g c h B).mp ⟨b, fun t ↦ ⟨hb t, hB _ (hb t)⟩, he⟩
  refine ⟨(restores_iff π g c h B P _).mpr ⟨le_rfl, ?_⟩,
    fun G hG ↦ ((restores_iff π g c h B P G).mp hG).1⟩
  exact max_le hP (max_le (by linarith) (sub_le_self _ (fee_nonneg π g c h)))

/-- Minimum grant for participation alone. The chosen policy may sacrifice
some of the information value to stay within budget. -/
theorem adoption_minimum (hB : ∀ s ∈ F, cost c s ≤ B) (hP : 0 ≤ P) :
    IsLeast {G | 0 ≤ G ∧ G ≤ P ∧ Pays π g c h B (P - G)}
      (max 0 (P - threshold π g c h B)) := by
  have ht := threshold_nonneg π g c h B hB
  refine ⟨⟨le_max_left _ _, max_le hP (by linarith), (pays_iff π g c h B _).mpr ?_⟩, ?_⟩
  · linarith [le_max_right (0 : ℝ) (P - threshold π g c h B)]
  · rintro G ⟨hg, _, hp⟩
    exact max_le hg (by linarith [(pays_iff π g c h B _).mp hp])

/-- A grant restoring the informed optimum also induces participation. -/
theorem adoption_le_restoration (hB : ∀ s ∈ F, cost c s ≤ B) (hP : 0 ≤ P) :
    max 0 (P - threshold π g c h B) ≤ minimumGrant π g c h B P := by
  obtain ⟨hg, hc, b, hb, _, hp⟩ := (minimum_attained π g c h B P hB hP).1
  exact (adoption_minimum π g c h B P hB hP).2 ⟨hg, hc, b, hb, hp⟩

/-- With full restoration and a dollar-for-dollar transfer, domestic surplus
less donor spending is independent of the grant. -/
theorem combined_surplus (G : ℝ) (b : T → Finset I)
    (he : π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) = π.expect (fun t ↦ best c h (g t))) :
    (π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) - (P - G) - best c h (prior π g)) - G =
      fee π g c h - P := by
  unfold fee
  linarith

end MathEconLib.Optimization.StudyGrant
