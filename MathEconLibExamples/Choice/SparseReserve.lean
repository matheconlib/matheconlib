/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.Analysis.SparseReserve

/-!
# Compressing the stress scenarios of a pooled reserve

A scenario specifies one call on the reserve per project. With unit exposures
these are the pooled and dedicated requirements in MEL #1944 (AdaptiveMerger,
f0a26b8b52c1502eb693258248698d1c4816095a). For MEL #1845 (HarvestReserve,
22b52d472e8a62f279e482fbfb642d85b95656d7) use the calls
`loss (m j) (Y ω j) (z j)` per project. The result concerns coverage in
every scenario. It makes no assertion about probabilities or quantile reserves.

The pooling gap takes the minimum over rows in the real analogue of
`TokenLib.WeightedPooling.weightedDeficit_identity` from Svyable/TokenLib,
`TokenLib/Semantics/WeightedPooling.lean` at
e3dbb2c1bd10eeaaefdfaca4f6aa6b82669cd63a. The deletion test compares actual
column peaks before using deficits computed relative to those peaks.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SparseReserve

open Finset MathEconLib.SparseReserve

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I]
  [Fintype J] (raw : Ω → J → ℝ)

/-- The largest call on each project's account. -/
def peak (j : J) : ℝ := univ.sup' univ_nonempty fun ω => raw ω j

/-- Shortfalls from the actual column maxima. -/
def deficit (ω : Ω) : J → ℝ := peak raw - raw ω

/-- Capital for separate accounts at project exposures `w`. -/
def dedicated (w : J → ℝ) : ℝ := w ⬝ᵥ peak raw

/-- Capital needed when all projects draw on the same account. -/
def pooledNeed (w : J → ℝ) : ℝ := univ.sup' univ_nonempty fun ω => w ⬝ᵥ raw ω

/-- A budget suffices exactly when it covers every weighted call. -/
theorem pooledNeed_le_iff (w : J → ℝ) (R : ℝ) :
    pooledNeed raw w ≤ R ↔ ∀ ω, w ⬝ᵥ raw ω ≤ R := by
  simp [pooledNeed]

/-- With one unit of each project, cover the largest row sum. -/
theorem pooledNeed_one :
    pooledNeed raw 1 = univ.sup' univ_nonempty (fun ω => ∑ j, raw ω j) := by
  simp only [pooledNeed, one_dotProduct]

/-- With one unit of each project, separate accounts sum the column peaks. -/
theorem dedicated_one : dedicated raw 1 = ∑ j, peak raw j :=
  one_dotProduct _

/-- The gain from pooling equals the smallest weighted shortfall. -/
theorem pooling_gap (w : J → ℝ) :
    dedicated raw w - pooledNeed raw w =
      univ.inf' univ_nonempty (fun ω => w ⬝ᵥ deficit raw ω) := by
  obtain ⟨ω, hω, he⟩ := univ.exists_mem_eq_sup' univ_nonempty (fun i => w ⬝ᵥ raw i)
  apply le_antisymm
  · refine le_inf' _ _ fun i hi => ?_
    rw [deficit, dotProduct_sub]
    exact sub_le_sub_left (le_sup' (fun k => w ⬝ᵥ raw k) hi) _
  · rw [pooledNeed, he, dedicated]
    simpa only [deficit, dotProduct_sub] using inf'_le (fun k => w ⬝ᵥ deficit raw k) hω

variable (keep : I → Ω)

/-- Single-project portfolios detect any lost column maximum. -/
theorem peak_eq_of_pooledNeed_eq
    (h : ∀ w : J → ℝ, 0 ≤ w → pooledNeed (raw ∘ keep) w = pooledNeed raw w) :
    peak (raw ∘ keep) = peak raw := by
  classical
  funext j
  simpa [pooledNeed, peak] using h (Pi.single j 1) (by simp)

/-- A compression valid at all exposures also preserves every dedicated budget. -/
theorem dedicated_eq_of_pooledNeed_eq
    (h : ∀ w : J → ℝ, 0 ≤ w → pooledNeed (raw ∘ keep) w = pooledNeed raw w) :
    dedicated (raw ∘ keep) = dedicated raw := by
  funext w
  rw [dedicated, dedicated, peak_eq_of_pooledNeed_eq raw keep h]

/-- Deleting scenarios preserves pooled capital at all nonnegative exposures
exactly when the peaks survive and each omitted row has a certificate using at
most as many retained rows as projects. Supports may vary with the row. -/
theorem pooledNeed_eq_iff_sparse [Nonempty J] :
    (∀ w : J → ℝ, 0 ≤ w → pooledNeed (raw ∘ keep) w = pooledNeed raw w) ↔
      peak (raw ∘ keep) = peak raw ∧
      ∀ ω ∉ Set.range keep, ∃ s : Finset I, s.card ≤ Fintype.card J ∧
        ∃ p : I → ℝ, (∀ i ∈ s, 0 < p i) ∧ ∑ i ∈ s, p i = 1 ∧
          ∑ i ∈ s, p i • deficit (raw ∘ keep) i ≤ deficit raw ω := by
  constructor
  · intro h
    have hp := peak_eq_of_pooledNeed_eq raw keep h
    refine ⟨hp, fun ω _ => (redundant_iff_sparse _ _).mp ?_⟩
    intro w hw
    have hc : w ⬝ᵥ raw ω ≤ pooledNeed (raw ∘ keep) w := by
      rw [h w hw]
      exact le_sup' (fun k => w ⬝ᵥ raw k) (mem_univ ω)
    simpa only [pooledNeed, le_sup'_iff, mem_univ, true_and, deficit, hp, dotProduct_sub,
      sub_le_sub_iff_left] using hc
  · rintro ⟨hp, cert⟩ w hw
    apply le_antisymm
    · exact (pooledNeed_le_iff _ _ _).mpr fun i =>
        le_sup' (fun k => w ⬝ᵥ raw k) (mem_univ (keep i))
    · refine (pooledNeed_le_iff _ _ _).mpr fun ω => ?_
      by_cases hω : ω ∈ Set.range keep
      · obtain ⟨i, rfl⟩ := hω
        exact le_sup' (fun k => w ⬝ᵥ raw (keep k)) (mem_univ i)
      · have hc := (redundant_iff_sparse _ _).mpr (cert ω hω) w hw
        simpa only [pooledNeed, le_sup'_iff, mem_univ, true_and, deficit, hp, dotProduct_sub,
          sub_le_sub_iff_left] using hc

/-- Recomputing deficits on the smaller table without checking the peaks is
unsound. Keeping only the zero call makes both deficits zero, yet the fund
underestimates required capital by one. -/
theorem recentering_fails :
    let x : Bool → Unit → ℝ := fun b _ => if b then 1 else 0
    let k : Unit → Bool := fun _ => false
    deficit (x ∘ k) () = deficit x true ∧
      pooledNeed (x ∘ k) 1 = 0 ∧ pooledNeed x 1 = 1 := by
  intro x k
  simp [funext_iff, deficit, peak, pooledNeed_one, x, k]

end MathEconLib.Examples.SparseReserve
