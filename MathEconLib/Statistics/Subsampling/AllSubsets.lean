/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Permutations
public import Mathlib.Data.Finset.Sort

/-! # Uniform averages over unordered subsamples -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace MathEconLib.Statistics.Subsampling.AllSubsets

/-- All subsets of a finite sample with the specified cardinality. -/
def Subset (N m : ℕ) := {s : Finset (Fin N) // s.card = m}
instance {N m : ℕ} : DecidableEq (Subset N m) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin N) // s.card = m})
instance {N m : ℕ} : Fintype (Subset N m) :=
  inferInstanceAs (Fintype {s : Finset (Fin N) // s.card = m})

/-- List the selected observations in increasing order of their original indices. -/
def enum {N m : ℕ} (s : Subset N m) : Fin m ≃ s.val :=
  (s.val.orderIsoOfFin s.property).toEquiv

/-- Relabel the observations in a subset using a permutation. -/
def mapSubset {N m : ℕ} (r : Equiv.Perm (Fin N)) (s : Subset N m) : Subset N m :=
  ⟨s.val.map r.toEmbedding, by simpa using s.property⟩

/-- A permutation of the sample induces a bijection on fixed-size subsets. -/
def subsetEquiv {N m : ℕ} (r : Equiv.Perm (Fin N)) : Subset N m ≃ Subset N m where
  toFun := mapSubset r
  invFun := mapSubset r.symm
  left_inv s := by apply Subtype.ext; simp [mapSubset, Finset.map_map]
  right_inv s := by apply Subtype.ext; simp [mapSubset, Finset.map_map]

theorem mapSubset_mul {N m : ℕ} (r t : Equiv.Perm (Fin N)) (s : Subset N m) :
    mapSubset (r * t) s = mapSubset r (mapSubset t s) := by
  apply Subtype.ext
  simp [mapSubset, Finset.map_map, Equiv.Perm.mul_def]

/-- The subset selected by an injective list of sample indices. -/
def imageSubset {N m : ℕ} (f : Fin m → Fin N) (hf : Function.Injective f) : Subset N m :=
  ⟨Finset.univ.map ⟨f, hf⟩, by simp⟩

/-- The size restriction guarantees the existence of a block at every n. -/
theorem hasBlock {b : ℕ → ℕ} (hfit : ∀ n, b n ≤ n) (n : ℕ) :
    Nonempty (Subset n (b n)) :=
  ⟨imageSubset (Permutations.initialEmbedding (hfit n))
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h))⟩

/-- Transitivity and two reindexings give the exact uniform-subset average. -/
theorem average_eq {N m : ℕ} (s₀ : Subset N m) (y : Subset N m → ℝ) :
    (∑ r : Equiv.Perm (Fin N), y (mapSubset r s₀)) /
      Fintype.card (Equiv.Perm (Fin N)) =
    (∑ s, y s) / Fintype.card (Subset N m) := by
  classical
  let : Nonempty (Subset N m) := ⟨s₀⟩
  have ht : ∀ s : Subset N m, ∃ r : Equiv.Perm (Fin N), mapSubset r s₀ = s := by
    intro s
    obtain ⟨r, hr⟩ := Equiv.Perm.exists_map_finset_eq s₀.val s.val
      (s₀.property.trans s.property.symm)
    exact ⟨r, Subtype.ext hr⟩
  choose σ hσ using ht
  have htransport : ∀ s r, mapSubset (Equiv.mulRight (σ s) r) s₀ = mapSubset r s := by
    intro s r
    change mapSubset (r * σ s) s₀ = _
    rw [mapSubset_mul, hσ]
  rw [Reindex.balanced_average_eq (fun s => Equiv.mulRight (σ s))]
  simp_rw [htransport]
  have hsum : ∀ r : Equiv.Perm (Fin N), (∑ s, y (mapSubset r s)) = ∑ s, y s :=
    fun r => Equiv.sum_comp (subsetEquiv r) y
  simp_rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

/-- Every subset occurs with the same relative frequency among permutations. -/
theorem frequency_eq {N m : ℕ} (s₀ s : Subset N m) :
    (∑ r : Equiv.Perm (Fin N), if mapSubset r s₀ = s then (1 : ℝ) else 0) /
      Fintype.card (Equiv.Perm (Fin N)) = 1 / (Fintype.card (Subset N m) : ℝ) := by
  classical
  simpa using average_eq s₀ (fun t => if t = s then (1 : ℝ) else 0)

end MathEconLib.Statistics.Subsampling.AllSubsets
