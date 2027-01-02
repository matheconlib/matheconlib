/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite workloads in referral networks

An agent processes one task and forwards it with probability `c i`. Conditional on
forwarding, the next agent has law `P i`. Otherwise processing ends. The cost table
solves `v i = k i + c i * (P i).expect v` for per-visit charges `k`.

* `noTrap_iff_unit` tests solvability of the unit workload equation by inspecting
  only certain forwarding and positive-probability edges.
* `noTrap_iff_unique` extends this test to arbitrary signed local costs.
* `compare_cost` compares subsolutions with supersolutions, so local inequalities
  suffice to bound the entire network's cost.

A dispatcher always refers to a specialist who closes half of the jobs and returns
the rest. Their unit workloads are 4 and 3. If the specialist always returns the
job instead, the two agents form a trap.

Related background is John G. Kemeny and J. Laurie Snell (1960), *Finite Markov
Chains*, Van Nostrand, chapter 3. We work directly with the recursive equations.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist.Referral

variable {S : Type*} [Fintype S] (P : S → FinDist S) (c : S → ℝ)

/-- No nonempty group always forwards within itself. Edges of probability zero
place no restrictions on a group. -/
def NoTrap : Prop :=
  ∀ A : Finset S, A.Nonempty → (∀ i ∈ A, c i = 1) →
    (∀ i ∈ A, ∀ j, 0 < (P i).pmf j → j ∈ A) → False

variable (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1)

include hc in
private theorem maximum_principle (hn : NoTrap P c) (v : S → ℝ)
    (hv : ∀ i, v i ≤ c i * (P i).expect v) (s : S) : v s ≤ 0 := by
  apply le_of_not_gt
  intro hs
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ v ⟨s, Finset.mem_univ _⟩
  have top (j : S) : v j ≤ v m := hm j (Finset.mem_univ _)
  have pos := hs.trans_le (top s)
  let A := Finset.univ.filter fun i ↦ v i = v m
  have tight (i : S) (hi : i ∈ A) : c i = 1 ∧ (P i).expect v = v m := by
    have h := (P i).expect_mono v (fun _ ↦ v m) top
    rw [expect_const] at h
    have h₁ := (hv i).trans (mul_le_mul_of_nonneg_left h (hc i).1)
    rw [(Finset.mem_filter.mp hi).2] at h₁
    have he : c i = 1 := le_antisymm (hc i).2
      (le_of_mul_le_mul_right (by rw [one_mul]; exact h₁) pos)
    have h₂ := hv i
    rw [he, one_mul, (Finset.mem_filter.mp hi).2] at h₂
    exact ⟨he, le_antisymm h h₂⟩
  refine hn A ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    (fun i hi ↦ (tight i hi).1) ?_
  intro i hi j hj
  have he := (tight i hi).2
  have h : ∀ a, v a ≤ (P i).expect v := fun a ↦ (top a).trans he.ge
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (eq_expect_of_pmf_pos_of_forall_le_expect h hj).trans he⟩

include hc in
/-- A lower and an upper bound on local net costs imply the same ordering of total costs. -/
theorem compare_cost (hn : NoTrap P c) {v w : S → ℝ}
    (h : ∀ i, v i - c i * (P i).expect v ≤ w i - c i * (P i).expect w) : v ≤ w := by
  intro i
  apply sub_nonpos.mp
  refine maximum_principle P c hc hn (fun j ↦ v j - w j) ?_ i
  intro j
  rw [expect_sub, mul_sub]
  linarith only [h j]

private noncomputable def charge : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun v i := v i - c i * (P i).expect v
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, expect_add]
    ring
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, expect_smul, RingHom.id_apply, smul_eq_mul]
    ring

include hc in
private theorem solve (hn : NoTrap P c) (k : S → ℝ) :
    ∃! v : S → ℝ, ∀ i, v i = k i + c i * (P i).expect v := by
  have inj : Function.Injective (charge P c) := by
    intro v w h
    exact le_antisymm (compare_cost P c hc hn (fun i ↦ (congrFun h i).le))
      (compare_cost P c hc hn (fun i ↦ (congrFun h i).ge))
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp inj) k
  refine ⟨v, fun i ↦ sub_eq_iff_eq_add.mp (congrFun hv i), ?_⟩
  intro w hw
  apply inj
  rw [hv]
  exact funext fun i ↦ sub_eq_iff_eq_add.mpr (hw i)

private theorem noTrap_of_unit {v : S → ℝ}
    (h : ∀ i, v i = 1 + c i * (P i).expect v) : NoTrap P c := by
  intro A ha hf he
  obtain ⟨i, hi, hm⟩ := A.exists_min_image v ha
  have hl := (P i).expect_mono_of_support (fun _ ↦ v i) v
    (fun j hj ↦ hm j (he i hi j (Finset.mem_filter.mp hj).2))
  rw [expect_const] at hl
  have hh := h i
  rw [hf i hi, one_mul] at hh
  linarith

include hc in
/-- A single unit workload calculation detects all closed forwarding groups. -/
theorem noTrap_iff_unit :
    NoTrap P c ↔ ∃ v : S → ℝ, ∀ i, v i = 1 + c i * (P i).expect v := by
  exact ⟨fun hn ↦ (solve P c hc hn (fun _ ↦ 1)).exists,
    fun ⟨_, h⟩ ↦ noTrap_of_unit P c h⟩

include hc in
/-- Every vector of local charges has a unique finite cost table exactly in the
absence of a closed group of certain forwarders. -/
theorem noTrap_iff_unique :
    NoTrap P c ↔ ∀ k : S → ℝ, ∃! v : S → ℝ, ∀ i, v i = k i + c i * (P i).expect v := by
  exact ⟨solve P c hc, fun h ↦ (noTrap_iff_unit P c hc).mpr ((h (fun _ ↦ 1)).exists)⟩

end MathEconLib.Probability.FinDist.Referral
