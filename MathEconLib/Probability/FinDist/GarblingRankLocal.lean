/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.GarblingRowBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Common garbling from local tests of rank plus one states -/

@[expose] public section
open BigOperators
namespace MathEconLib.Probability.FinDist
variable {Θ Y Z : Type*} [Finite Θ] [Fintype Y] [Fintype Z]

/-- Testing every set of at most one more state than the source row rank is sufficient.
The proof only uses a single spanning set and its single-state extensions. -/
theorem common_garbling_of_rank_local [Nonempty Θ]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (h : ∀ S : Finset Θ,
      S.card ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fun θ y ↦ (P θ).pmf y))) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, finMixture (P θ) M = Q θ) :
    ∃ M : Y → FinDist Z, ∀ θ, finMixture (P θ) M = Q θ := by
  classical
  let v : Θ → Y → ℝ := fun θ y ↦ (P θ).pmf y
  obtain ⟨B, b, hb, hspan, hli⟩ := exists_linearIndependent' ℝ v
  let : Finite B := Finite.of_injective b hb
  let : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [← hspan, finrank_span_eq_card hli]
  have he (θ : Θ) : ∃ c : B → ℝ, ∀ y, (P θ).pmf y =
      ∑ i, c i * (P (b i)).pmf y := by
    have hm : v θ ∈ Submodule.span ℝ (Set.range (v ∘ b)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self θ)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    refine ⟨c, fun y ↦ ?_⟩
    have hc' := congrFun hc y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, v] using hc'.symm
  choose c hc using he
  apply common_garbling_of_basis_extensions P Q b c hc
  intro θ
  let S : Finset Θ := insert θ (Finset.univ.image b)
  have hS : S.card ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) + 1 := by
    calc
      S.card ≤ (Finset.univ.image b).card + 1 := Finset.card_insert_le _ _
      _ ≤ Fintype.card B + 1 := Nat.add_le_add_right (Finset.card_image_le.trans_eq
        Finset.card_univ) 1
      _ = _ := by rw [hcard]
  obtain ⟨M, hM⟩ := h S hS
  exact ⟨M, fun i ↦ hM (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b
    (Finset.mem_univ i))), hM θ (Finset.mem_insert_self _ _)⟩

end MathEconLib.Probability.FinDist
