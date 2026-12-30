/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.GarblingRankLocal
public import MathEconLib.Probability.FinDist.TotalVariation
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local tests for noisy common garbling

For a finite experiment of likelihood-row rank r and m target labels,
testing TV feasibility on at most r(m−1)+1 states suffices. The common
feasible array of basis rows has only r(m−1) free real coordinates.
Apply the finite Helly theorem to its statewise convex feasible subsets.
No optimization algorithm or priority claim is implied.
-/

@[expose] public section
open BigOperators
namespace MathEconLib.Probability.FinDist

variable {Θ Y Z B : Type*} [Fintype Y] [Fintype Z]

/-- Convex mixtures of stochastic kernels commute with a fixed source row. -/
theorem finMixture_kernel_mixture (p : FinDist Y) (M N : Y → FinDist Z) (t : unitInterval) :
    p.finMixture (fun y ↦ FinDist.mixture t (M y) (N y)) =
      FinDist.mixture t (p.finMixture M) (p.finMixture N) := by
  apply FinDist.ext
  intro z
  simp only [finMixture_pmf, mixture_pmf, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_left_comm]

/-- TV to a fixed target is convex under mixtures of distributions. -/
theorem tv_mixture_le (p q s : FinDist Z) (t : unitInterval) :
    (FinDist.mixture t p q).tv s ≤ (t : ℝ) * p.tv s + (1-(t : ℝ)) * q.tv s := by
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  unfold tv
  rw [show (t : ℝ) * ((∑ x, |p.pmf x - s.pmf x|) / 2) +
      (1 - (t : ℝ)) * ((∑ x, |q.pmf x - s.pmf x|) / 2) =
        (∑ x, ((t : ℝ) * |p.pmf x - s.pmf x| +
        (1 - (t : ℝ)) * |q.pmf x - s.pmf x|)) / 2 by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro z _
  rw [mixture_pmf, show (t : ℝ) * p.pmf z + (1 - (t : ℝ)) * q.pmf z - s.pmf z =
    (t : ℝ) * (p.pmf z - s.pmf z) + (1-(t : ℝ)) * (q.pmf z - s.pmf z) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg ht'])

section Coordinates
variable [Fintype B] [DecidableEq Z]
variable (z₀ : Z)

/-- Omitting one target coordinate loses no information for a probability row. -/
theorem eq_of_pmf_eq_off (p q : FinDist Z)
    (h : ∀ z : {z : Z // z ≠ z₀}, p.pmf z = q.pmf z) : p = q := by
  apply FinDist.ext
  intro z
  by_cases hz : z = z₀
  · subst z
    have hp := Finset.sum_erase_add Finset.univ p.pmf (Finset.mem_univ z₀)
    have hq := Finset.sum_erase_add Finset.univ q.pmf (Finset.mem_univ z₀)
    rw [p.sum_one] at hp
    rw [q.sum_one] at hq
    rw [show (∑ x ∈ (Finset.univ : Finset Z).erase z₀, p.pmf x) =
      ∑ x ∈ (Finset.univ : Finset Z).erase z₀, q.pmf x by
      apply Finset.sum_congr rfl
      intro a ha
      exact h ⟨a, (Finset.mem_erase.mp ha).1⟩] at hp
    linarith
  · exact h ⟨z,hz⟩

/-- Project the achievable basis row array: retain all but one target label. -/
noncomputable def garblingCoordinates (P : Θ → FinDist Y) (b : B → Θ) (M : Y → FinDist Z) :
    (B × {z : Z // z ≠ z₀}) → ℝ :=
  fun p ↦ ((P (b p.1)).finMixture M).pmf p.2

/-- Equal projected basis arrays imply equal garbled rows on all source states. -/
theorem garbling_eq_of_coordinates (P : Θ → FinDist Y) (b : B → Θ)
    (c : Θ → B → ℝ) (hP : ∀ θ y, (P θ).pmf y = ∑ i, c θ i * (P (b i)).pmf y)
    (M N : Y → FinDist Z)
    (h : garblingCoordinates z₀ P b M = garblingCoordinates z₀ P b N) (θ : Θ) :
    (P θ).finMixture M = (P θ).finMixture N := by
  have hb (i : B) : (P (b i)).finMixture M = (P (b i)).finMixture N :=
    eq_of_pmf_eq_off z₀ _ _ (fun z ↦ congrFun h (i,z))
  apply FinDist.ext
  intro z
  rw [garbling_preserves_row_relation P b θ (c θ) M (hP θ),
    garbling_preserves_row_relation P b θ (c θ) N (hP θ)]
  simp only [hb]

/-- The dimension of the projected basis row coordinates is r(m−1). -/
theorem garbling_coordinate_dimension :
    Module.finrank ℝ ((B × {z : Z // z ≠ z₀}) → ℝ) =
      Fintype.card B * (Fintype.card Z - 1) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod]
  congr 1
  exact Fintype.card_subtype_compl (p := fun z : Z ↦ z = z₀) |>.trans (by simp)

/-- An actual attainable coordinate set at each state with fixed TV cap. -/
noncomputable def garblingCapSet (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (b : B → Θ) (δ : ℝ) (θ : Θ) : Set ((B × {z : Z // z ≠ z₀}) → ℝ) :=
  { x | ∃ M : Y → FinDist Z, garblingCoordinates z₀ P b M = x ∧
    ((P θ).finMixture M).tv (Q θ) ≤ δ }

omit [Fintype B] [DecidableEq Z] in
/-- Each per-state attainable coordinate set is convex, including arbitrary TV caps. -/
theorem garblingCapSet_convex (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (b : B → Θ) (δ : ℝ) (θ : Θ) :
    Convex ℝ (garblingCapSet z₀ P Q b δ θ) := by
  intro x hx y hy a b' ha hb hab
  rcases hx with ⟨M,hM,hmt⟩
  rcases hy with ⟨N,hN,hnt⟩
  let t : unitInterval := ⟨a, ha, by linarith⟩
  have htb : 1 - (t : ℝ) = b' := by change 1-a=b'; linarith
  refine ⟨fun z ↦ FinDist.mixture t (M z) (N z), ?_, ?_⟩
  · funext p
    change ((P (b p.1)).finMixture (fun z ↦ FinDist.mixture t (M z) (N z))).pmf p.2 =
      a*x p+b'* y p
    rw [finMixture_kernel_mixture, mixture_pmf, htb]
    have hm := congrFun hM p
    have hn := congrFun hN p
    exact congrArg₂ (fun u v ↦ a*u+b'*v) hm hn
  · rw [finMixture_kernel_mixture]
    calc
      _ ≤ (t : ℝ) * ((P θ).finMixture M).tv (Q θ) +
        (1-(t : ℝ)) * ((P θ).finMixture N).tv (Q θ) := tv_mixture_le _ _ _ _
      _ ≤ a*δ+b'*δ := by
        rw [htb]
        exact add_le_add (mul_le_mul_of_nonneg_left hmt ha) (mul_le_mul_of_nonneg_left hnt hb)
      _ = δ := by rw [← add_mul, hab, one_mul]

/-- Local TV feasibility on basis-dimension plus one states implies one common kernel.
The family of source states may be indexed by any nonempty finite type. -/
theorem common_noisy_garbling_of_basis_local [Fintype Θ] [Nonempty Θ]
    (z₀ : Z) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (b : B → Θ) (c : Θ → B → ℝ)
    (hP : ∀ θ y, (P θ).pmf y = ∑ i, c θ i * (P (b i)).pmf y) (δ : ℝ)
    (h : ∀ S : Finset Θ, S.card ≤ Fintype.card B * (Fintype.card Z - 1) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, ((P θ).finMixture M).tv (Q θ) ≤ δ) :
    ∃ M : Y → FinDist Z, ∀ θ, ((P θ).finMixture M).tv (Q θ) ≤ δ := by
  classical
  have hi : (⋂ θ ∈ (Finset.univ : Finset Θ), garblingCapSet z₀ P Q b δ θ).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ)
    · exact fun θ _ ↦ garblingCapSet_convex z₀ P Q b δ θ
    · intro S _ hS
      rw [garbling_coordinate_dimension z₀] at hS
      obtain ⟨M,hM⟩ := h S hS
      refine ⟨garblingCoordinates z₀ P b M, Set.mem_biInter ?_⟩
      intro θ hθ
      exact ⟨M,rfl,hM θ hθ⟩
  obtain ⟨x,hx⟩ := hi
  have hx' : ∀ θ, x ∈ garblingCapSet z₀ P Q b δ θ :=
    fun θ ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hx θ) (Finset.mem_univ θ)
  obtain ⟨M,hM,_⟩ := hx' (Classical.choice ‹Nonempty Θ›)
  refine ⟨M, fun θ ↦ ?_⟩
  obtain ⟨N,hN,hθ⟩ := hx' θ
  rw [garbling_eq_of_coordinates z₀ P b c hP M N (hM.trans hN.symm)]
  exact hθ

end Coordinates

/-- The exact rank-and-alphabet local cutoff for a common TV cap. -/
theorem common_noisy_garbling_of_rank_local [Finite Θ] [Nonempty Θ] [Nonempty Z]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (δ : ℝ)
    (h : ∀ S : Finset Θ, S.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun θ y ↦ (P θ).pmf y))) *
        (Fintype.card Z - 1) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, ((P θ).finMixture M).tv (Q θ) ≤ δ) :
    ∃ M : Y → FinDist Z, ∀ θ, ((P θ).finMixture M).tv (Q θ) ≤ δ := by
  classical
  let : Fintype Θ := Fintype.ofFinite Θ
  let v : Θ → Y → ℝ := fun θ y ↦ (P θ).pmf y
  obtain ⟨B,b,hb,hspan,hli⟩ := exists_linearIndependent' ℝ v
  let : Finite B := Finite.of_injective b hb
  let : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [← hspan, finrank_span_eq_card hli]
  have he (θ : Θ) : ∃ c : B → ℝ, ∀ y, (P θ).pmf y =
      ∑ i, c i * (P (b i)).pmf y := by
    have hm : v θ ∈ Submodule.span ℝ (Set.range (v ∘ b)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self θ)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    refine ⟨c, fun y ↦ ?_⟩
    have hc' := congrFun hc y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, v] using hc'.symm
  choose c hc using he
  apply common_noisy_garbling_of_basis_local (Classical.choice ‹Nonempty Z›) P Q b c hc δ
  intro S hS
  rw [hcard] at hS
  exact h S hS

/-- Equivalent local test, with exactly the same tolerance in both directions. -/
theorem common_noisy_garbling_rank_local_iff [Finite Θ] [Nonempty Θ] [Nonempty Z]
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (δ : ℝ) :
    (∃ M : Y → FinDist Z, ∀ θ, ((P θ).finMixture M).tv (Q θ) ≤ δ) ↔
    (∀ S : Finset Θ, S.card ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun θ y ↦ (P θ).pmf y))) *
        (Fintype.card Z - 1) + 1 →
      ∃ M : Y → FinDist Z, ∀ θ ∈ S, ((P θ).finMixture M).tv (Q θ) ≤ δ) := by
  constructor
  · rintro ⟨M,hM⟩ S _
    exact ⟨M, fun θ _ ↦ hM θ⟩
  · exact common_noisy_garbling_of_rank_local P Q δ

end MathEconLib.Probability.FinDist
