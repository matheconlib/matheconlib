/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Intersections of deterministic sensitivity intervals

The band intersects the intervals centered at `d c` with radii `r c`. Finite,
nonempty control sets admit exact endpoint, feasibility, and strict-sign formulas.
The formulas also hold for arbitrary control types when extremizers are supplied.
All statements concern real-number geometry; radii need not be assumed nonnegative.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

variable {C : Type*}

/-- Values lying within every specified radius of its center. -/
def band (d r : C → ℝ) : Set ℝ := {τ | ∀ c, |d c - τ| ≤ r c}

/-- Membership is equivalent to satisfying every lower and upper endpoint. -/
theorem mem_band_iff (d r : C → ℝ) (τ : ℝ) :
    τ ∈ band d r ↔ ∀ c, d c - r c ≤ τ ∧ τ ≤ d c + r c := by
  simp only [band, Set.mem_ofPred_eq, abs_le]
  constructor <;> intro h c <;> obtain ⟨h₁, h₂⟩ := h c <;> constructor <;> linarith

/-- Witnesses attaining the largest lower endpoint and smallest upper endpoint
identify the intersection, including when it is empty. -/
theorem band_eq_Icc_of_extrema (d r : C → ℝ) (lo hi : C)
    (hlo : ∀ c, d c - r c ≤ d lo - r lo)
    (hhi : ∀ c, d hi + r hi ≤ d c + r c) :
    band d r = Set.Icc (d lo - r lo) (d hi + r hi) := by
  ext τ
  rw [mem_band_iff, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨(h lo).1, (h hi).2⟩,
    fun h c ↦ ⟨(hlo c).trans h.1, h.2.trans (hhi c)⟩⟩

/-- Zero is feasible precisely when every center lies within its own radius. -/
@[simp] theorem zero_mem_band_iff (d r : C → ℝ) :
    0 ∈ band d r ↔ ∀ c, |d c| ≤ r c := by
  simp [band]

/-- Center extrema give the exact band when all radii coincide. -/
theorem commonRadius_band_eq_Icc_of_extrema (d : C → ℝ) (ρ : ℝ) (cmin cmax : C)
    (hmin : ∀ c, d cmin ≤ d c) (hmax : ∀ c, d c ≤ d cmax) :
    band d (fun _ ↦ ρ) = Set.Icc (d cmax - ρ) (d cmin + ρ) :=
  band_eq_Icc_of_extrema d (fun _ ↦ ρ) cmax cmin
    (fun c ↦ sub_le_sub_right (hmax c) ρ) (fun c ↦ by linarith [hmin c])

/-- The smallest common radius allowing a feasible value is half the center range. -/
theorem commonRadius_nonempty_iff_of_extrema (d : C → ℝ) (ρ : ℝ) (cmin cmax : C)
    (hmin : ∀ c, d cmin ≤ d c) (hmax : ∀ c, d c ≤ d cmax) :
    (band d (fun _ ↦ ρ)).Nonempty ↔ (d cmax - d cmin) / 2 ≤ ρ := by
  rw [commonRadius_band_eq_Icc_of_extrema d ρ cmin cmax hmin hmax, Set.nonempty_Icc]
  constructor <;> intro h <;> linarith

/-- A nonempty band is strictly positive exactly when its attained lower endpoint is. -/
theorem band_pos_iff_of_extrema (d r : C → ℝ) (lo hi : C)
    (hlo : ∀ c, d c - r c ≤ d lo - r lo)
    (hhi : ∀ c, d hi + r hi ≤ d c + r c) (hne : (band d r).Nonempty) :
    (∀ τ ∈ band d r, 0 < τ) ↔ 0 < d lo - r lo := by
  rw [band_eq_Icc_of_extrema d r lo hi hlo hhi] at hne ⊢
  have hle := Set.nonempty_Icc.mp hne
  exact ⟨fun h ↦ h _ ⟨le_rfl, hle⟩, fun h _ hτ ↦ h.trans_le hτ.1⟩

/-- A nonempty band is strictly negative exactly when its attained upper endpoint is. -/
theorem band_neg_iff_of_extrema (d r : C → ℝ) (lo hi : C)
    (hlo : ∀ c, d c - r c ≤ d lo - r lo)
    (hhi : ∀ c, d hi + r hi ≤ d c + r c) (hne : (band d r).Nonempty) :
    (∀ τ ∈ band d r, τ < 0) ↔ d hi + r hi < 0 := by
  rw [band_eq_Icc_of_extrema d r lo hi hlo hhi] at hne ⊢
  have hle := Set.nonempty_Icc.mp hne
  exact ⟨fun h ↦ h _ ⟨hle, le_rfl⟩, fun h _ hτ ↦ hτ.2.trans_lt h⟩

section Finite

variable [Fintype C] [Nonempty C]

/-- Largest lower endpoint among the finitely many controls. -/
noncomputable def lowerEndpoint (d r : C → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun c ↦ d c - r c)

/-- Smallest upper endpoint among the finitely many controls. -/
noncomputable def upperEndpoint (d r : C → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun c ↦ d c + r c)

/-- For a finite nonempty control type, the band is the interval between extremal endpoints. -/
theorem band_eq_Icc (d r : C → ℝ) :
    band d r = Set.Icc (lowerEndpoint d r) (upperEndpoint d r) := by
  ext τ
  simp only [mem_band_iff, Set.mem_Icc, lowerEndpoint, upperEndpoint,
    Finset.sup'_le_iff, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
  exact forall_and

omit [Fintype C] in
/-- Pairwise compatibility of all lower and upper endpoints is equivalent to feasibility. -/
theorem band_nonempty_iff [Finite C] (d r : C → ℝ) :
    (band d r).Nonempty ↔ ∀ c c', d c - r c ≤ d c' + r c' := by
  let := Fintype.ofFinite C
  rw [band_eq_Icc, Set.nonempty_Icc]
  simp only [lowerEndpoint, upperEndpoint, Finset.sup'_le_iff, Finset.le_inf'_iff,
    Finset.mem_univ, forall_const]
  exact forall_comm

/-- Under a common radius, feasibility is equivalent to the half-range bound. -/
theorem commonRadius_nonempty_iff (d : C → ℝ) (ρ : ℝ) :
    (band d (fun _ ↦ ρ)).Nonempty ↔
      (Finset.univ.sup' Finset.univ_nonempty d -
        Finset.univ.inf' Finset.univ_nonempty d) / 2 ≤ ρ := by
  obtain ⟨cmin, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  obtain ⟨cmax, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  rw [hmin, hmax]
  exact commonRadius_nonempty_iff_of_extrema d ρ cmin cmax
    (fun c ↦ hmin ▸ Finset.inf'_le d (Finset.mem_univ c))
    (fun c ↦ hmax ▸ Finset.le_sup' d (Finset.mem_univ c))

/-- Strict positivity is characterized by the lower endpoint, conditional on feasibility. -/
theorem band_pos_iff (d r : C → ℝ) (hne : (band d r).Nonempty) :
    (∀ τ ∈ band d r, 0 < τ) ↔ 0 < lowerEndpoint d r := by
  rw [band_eq_Icc] at hne ⊢
  have hle := Set.nonempty_Icc.mp hne
  exact ⟨fun h ↦ h _ ⟨le_rfl, hle⟩, fun h _ hτ ↦ h.trans_le hτ.1⟩

/-- Strict negativity is characterized by the upper endpoint, conditional on feasibility. -/
theorem band_neg_iff (d r : C → ℝ) (hne : (band d r).Nonempty) :
    (∀ τ ∈ band d r, τ < 0) ↔ upperEndpoint d r < 0 := by
  rw [band_eq_Icc] at hne ⊢
  have hle := Set.nonempty_Icc.mp hne
  exact ⟨fun h ↦ h _ ⟨hle, le_rfl⟩, fun h _ hτ ↦ hτ.2.trans_lt h⟩

end Finite

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
