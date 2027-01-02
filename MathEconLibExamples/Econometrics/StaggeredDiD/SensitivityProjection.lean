/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Identification
public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityBand

/-!
# Adding trend restrictions to a counterfactual model

The model may predict a law, a vector, or a mean. For an observed panel, fix each
control's prediction `q c` for the untreated follow-up mean of the target cohort.
For a candidate counterfactual `t`, `g t` extracts the corresponding scalar.
The extra restrictions concern this scalar alone. They must hold for the same
model that reproduces the observation. If `g` is an expectation, the application
must justify its existence on the candidate laws.
-/

@[expose] public section

open MathEconLib.Identification

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {M O T C : Type*} {models : Set M} {observe : M → O} {target : M → T} {p : O}

/-- Restricting an identified counterfactual through a scalar functional retains
exactly the attainable targets whose functional lies in the sensitivity band. -/
theorem identifiedSet_with_trend_bounds (models : Set M) (observe : M → O)
    (target : M → T) (p : O) (g : T → ℝ) (q δ : C → ℝ) :
    identifiedSet {m ∈ models | g (target m) ∈ band q δ} observe target p =
      identifiedSet models observe target p ∩ g ⁻¹' band q δ := by
  ext t
  simp only [mem_identifiedSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨m, ⟨hm, hb⟩, hp, rfl⟩
    exact ⟨⟨m, hm, hp, rfl⟩, hb⟩
  · rintro ⟨⟨m, hm, hp, rfl⟩, hb⟩
    exact ⟨m, ⟨hm, hb⟩, hp, rfl⟩

/-- With a unique attainable law, adding the mean restrictions either keeps that
law or rules out every model. This criterion works for any number of controls. -/
theorem compatible_point_target_iff {t : T}
    (ht : identifiedSet models observe target p = {t}) (g : T → ℝ) (q δ : C → ℝ) :
    (identifiedSet {m ∈ models | g (target m) ∈ band q δ} observe target p).Nonempty ↔
      ∀ c, |q c - g t| ≤ δ c := by
  rw [identifiedSet_with_trend_bounds, ht]
  simp [Set.Nonempty, band]

/-- Subtracting a counterfactual prediction from the recorded follow-up mean
translates every bound on that prediction into the same bound on the ATT. -/
theorem mem_att_band_iff (post m : ℝ) (q δ : C → ℝ) :
    post - m ∈ band (fun c ↦ post - q c) δ ↔ m ∈ band q δ := by
  simp only [band, Set.mem_ofPred_eq, sub_sub_sub_cancel_left, abs_sub_comm m]

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
