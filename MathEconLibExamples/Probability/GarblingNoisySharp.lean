/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module
public import MathEconLib.Probability.FinDist.TotalVariation
public import MathEconLib.Probability.FinDist.GarblingRankLocal
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Sharp noisy common garbling: specialist and pooled experiments

The classical total-variation deficiency convention is half the L1 distance.
A pure target tests only the mass assigned to its designated output.
The specialist family below has one state per source row and ordinary target
label, plus a pooled state. The pooled state requests a new target label.
-/

@[expose] public section
open BigOperators
namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- TV from a point mass is one minus the mass on its designated target. -/
theorem tv_pure_eq_one_sub (d : FinDist α) (a : α) :
    d.tv (FinDist.pure a) = 1 - d.pmf a := by
  have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
  have hs := Finset.sum_erase_add Finset.univ d.pmf ha
  have hs' : ∑ x ∈ (Finset.univ : Finset α).erase a, d.pmf x = 1 - d.pmf a := by
    rw [d.sum_one] at hs
    linarith
  unfold tv
  rw [← Finset.sum_erase_add _ _ ha]
  rw [show ∑ x ∈ (Finset.univ : Finset α).erase a,
      |d.pmf x - (FinDist.pure a).pmf x| =
      ∑ x ∈ (Finset.univ : Finset α).erase a, d.pmf x by
    apply Finset.sum_congr rfl
    intro x hx
    rw [FinDist.pure_pmf_of_ne (Ne.symm (Finset.mem_erase.mp hx).1), sub_zero,
      abs_of_nonneg (d.nonneg x)]]
  rw [FinDist.pure_pmf_self, abs_of_nonpos (sub_nonpos.mpr (d.pmf_le_one a)), hs']
  ring

section Specialists
variable (r k : ℕ) [NeZero r]

/-- The source reveals the specialist's row; the pooled state is uniform. -/
noncomputable def specialistSource : Option (Fin r × Fin k) → FinDist (Fin r)
  | none => FinDist.uniform
  | some p => FinDist.pure p.1

/-- Every specialist requests its ordinary label, the pooled state requests none. -/
noncomputable def specialistTarget :
    Option (Fin r × Fin k) → FinDist (Option (Fin k))
  | none => FinDist.pure none
  | some p => FinDist.pure (some p.2)

/-- The target mass constraint for a specialist state. -/
theorem specialist_tv_some (M : Fin r → FinDist (Option (Fin k))) (i : Fin r) (j : Fin k) :
    (finMixture (specialistSource r k (some (i,j))) M).tv
      (specialistTarget r k (some (i,j))) = 1 - (M i).pmf (some j) := by
  rw [specialistSource, specialistTarget, finMixture_pure_left, tv_pure_eq_one_sub]

/-- The target mass constraint for the pooled state. -/
theorem specialist_tv_none (M : Fin r → FinDist (Option (Fin k))) :
    (finMixture (specialistSource r k none) M).tv (specialistTarget r k none) =
      1 - (r : ℝ)⁻¹ * ∑ i, (M i).pmf none := by
  rw [specialistSource, specialistTarget, tv_pure_eq_one_sub, finMixture_pmf]
  simp only [uniform_pmf, Fintype.card_fin, Finset.mul_sum]

/-- A full-family TV cap cannot be below the uniform-kernel optimum. -/
theorem specialist_full_lower (M : Fin r → FinDist (Option (Fin k))) (δ : ℝ)
    (h : ∀ s, (finMixture (specialistSource r k s) M).tv (specialistTarget r k s) ≤ δ) :
    1 - 1 / ((k : ℝ) + 1) ≤ δ := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one
  have hs (i : Fin r) (j : Fin k) : 1 - δ ≤ (M i).pmf (some j) := by
    have hh := h (some (i,j))
    rw [specialist_tv_some] at hh
    linarith
  have hrow (i : Fin r) : (k : ℝ) * (1 - δ) ≤ ∑ j, (M i).pmf (some j) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) ↦ hs i j))
  have hnone (i : Fin r) : (M i).pmf none + (k : ℝ) * (1 - δ) ≤ 1 := by
    have ht := (M i).sum_one
    rw [Fintype.sum_option] at ht
    linarith [hrow i]
  have hp := h none
  rw [specialist_tv_none] at hp
  have hp' : (r : ℝ) * (1 - δ) ≤ ∑ i, (M i).pmf none := by
    have h' : 1 - δ ≤ (r : ℝ)⁻¹ * ∑ i, (M i).pmf none := by linarith
    calc
      (r : ℝ) * (1 - δ) ≤ (r : ℝ) * ((r : ℝ)⁻¹ * ∑ i, (M i).pmf none) :=
        mul_le_mul_of_nonneg_left h' hr.le
      _ = _ := by field_simp
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) ↦ hnone i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hbound : (r : ℝ) * ((k : ℝ) + 1) * (1 - δ) ≤ (r : ℝ) := by nlinarith
  have hbound' : ((k : ℝ) + 1) * (1 - δ) ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hr).mp
    nlinarith only [hbound]
  have hh : 1 - δ ≤ 1 / ((k : ℝ) + 1) :=
    (le_div_iff₀ hk).2 (by rw [mul_comm]; exact hbound')
  linarith

/-- Uniform output achieves the full lower bound, including the degenerate k=0 case. -/
theorem specialist_full_attains :
    ∃ M : Fin r → FinDist (Option (Fin k)), ∀ s,
      (finMixture (specialistSource r k s) M).tv (specialistTarget r k s) =
        1 - 1 / ((k : ℝ) + 1) := by
  refine ⟨fun _ ↦ FinDist.uniform, ?_⟩
  intro s
  cases s with
  | none =>
    rw [specialist_tv_none]
    simp only [uniform_pmf, Fintype.card_option, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
    field_simp
  | some p =>
    rw [specialist_tv_some, uniform_pmf, Fintype.card_option, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, one_div]

/-- Specialist entry after removing one state; the absent specialist's entry may be zero. -/
noncomputable def deletedMass (drop : Option (Fin r × Fin k)) (a : ℝ)
    (i : Fin r) (j : Fin k) : ℝ :=
  if some (i,j) = drop then 0 else a

/-- The remaining mass in each row is placed in the pooled output. -/
noncomputable def deletedKernel (drop : Option (Fin r × Fin k)) (a : ℝ)
    (ha : 0 ≤ a) (hk : (k : ℝ) * a ≤ 1) (i : Fin r) :
    FinDist (Option (Fin k)) :=
  ⟨fun z ↦ match z with
    | none => 1 - ∑ j, deletedMass r k drop a i j
    | some j => deletedMass r k drop a i j,
    by
      intro z
      cases z with
      | none =>
        apply sub_nonneg.mpr
        calc
          _ ≤ ∑ _j : Fin k, a := Finset.sum_le_sum (fun j _ ↦ by
            unfold deletedMass
            split_ifs <;> linarith)
          _ ≤ 1 := by simpa using hk
      | some j =>
        change 0 ≤ deletedMass r k drop a i j
        unfold deletedMass
        split_ifs <;> linarith,
    by
      rw [Fintype.sum_option]
      ring⟩

/-- The small ordinary entries sum to exactly one fewer entry when a specialist is deleted. -/
theorem deletedMass_sum_some (i₀ : Fin r) (j₀ : Fin k) (a : ℝ) :
    (∑ i, ∑ j, deletedMass r k (some (i₀,j₀)) a i j) =
      ((r : ℝ) * (k : ℝ) - 1) * a := by
  classical
  have hp := Fintype.sum_prod_type (fun p : Fin r × Fin k ↦
    deletedMass r k (some (i₀,j₀)) a p.1 p.2)
  rw [← hp]
  have hsum : ∑ p : Fin r × Fin k, deletedMass r k (some (i₀,j₀)) a p.1 p.2 =
      ∑ p : Fin r × Fin k, if p = (i₀,j₀) then 0 else a := by
    apply Finset.sum_congr rfl
    intro p _
    simp [deletedMass]
  rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀,j₀))]
  simp only [ite_true]
  rw [show (∑ p ∈ (Finset.univ : Finset (Fin r × Fin k)).erase (i₀,j₀),
      if p = (i₀,j₀) then 0 else a) = ∑ _p ∈
        (Finset.univ : Finset (Fin r × Fin k)).erase (i₀,j₀), a by
    apply Finset.sum_congr rfl
    intro p hp
    rw [ite_eq_right (Finset.mem_erase.mp hp).1]]
  simp only [add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ (i₀,j₀)), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  have hcard : 1 ≤ r * k := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (NeZero.ne r) (Nat.ne_of_gt (Nat.zero_lt_of_lt j₀.isLt)))
  rw [Nat.cast_sub hcard]
  simp

/-- For every omitted state, a constructive cap strictly below the full optimum is feasible
on all other states. Here k≥1, hence the number of output labels is at least two. -/
theorem specialist_delete_feasible (hk : 0 < k) (drop : Option (Fin r × Fin k)) :
    ∃ M : Fin r → FinDist (Option (Fin k)), ∀ s, s ≠ drop →
      (finMixture (specialistSource r k s) M).tv (specialistTarget r k s) ≤
        1 - (r : ℝ) / ((r : ℝ) * ((k : ℝ) + 1) - 1) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let d : ℝ := (r : ℝ) * ((k : ℝ) + 1) - 1
  have hd : 0 < d := by
    dsimp [d]
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith)
      (show 0 ≤ (k : ℝ) - 1 by linarith)]
  let a : ℝ := (r : ℝ) / d
  have ha : 0 ≤ a := div_nonneg hr.le hd.le
  have hka : (k : ℝ) * a ≤ 1 := by
    dsimp [a]
    rw [← mul_div_assoc, div_le_iff₀ hd]
    dsimp [d]
    linarith [hr1]
  refine ⟨deletedKernel r k drop a ha hka, ?_⟩
  intro s hs
  cases s with
  | some p =>
    rcases p with ⟨i,j⟩
    rw [specialist_tv_some]
    change 1 - deletedMass r k drop a i j ≤ 1 - a
    rw [deletedMass, ite_eq_right hs]
  | none =>
    cases drop with
    | none => exact False.elim (hs rfl)
    | some p =>
      rcases p with ⟨i₀,j₀⟩
      rw [specialist_tv_none]
      change 1 - (r : ℝ)⁻¹ * (∑ i, (1 - ∑ j, deletedMass r k (some (i₀,j₀)) a i j)) ≤ 1 - a
      rw [Finset.sum_sub_distrib, deletedMass_sum_some]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have he : d * a = r := by dsimp [a]; field_simp
      have hv : (r : ℝ) * a = (r : ℝ) - ((r : ℝ) * (k : ℝ) - 1) * a := by
        dsimp [d] at he
        nlinarith [he]
      rw [← hv, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- All pure source rows occur, so the rank of the experiment is precisely r. -/
theorem specialist_source_rank (hk : 0 < k) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun s y ↦
      (specialistSource r k s).pmf y))) = r := by
  let j : Fin k := ⟨0, hk⟩
  have hsub : Set.range (Pi.basisFun ℝ (Fin r)) ⊆
      Set.range (fun s y ↦ (specialistSource r k s).pmf y) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨some (i,j), ?_⟩
    funext y
    change (FinDist.pure i : FinDist (Fin r)).pmf y = Pi.basisFun ℝ (Fin r) i y
    rw [pure_pmf, Pi.basisFun_apply]
    by_cases h : i = y
    · subst y
      simp
    · simp [h, Ne.symm h]
  have htop := Submodule.span_mono (R := ℝ) hsub
  rw [(Pi.basisFun ℝ (Fin r)).span_eq] at htop
  rw [top_le_iff.mp htop, finrank_top, Module.finrank_fin_fun]

/-- Every proper state subset can meet the same smaller tolerance. -/
theorem specialist_proper_local (hk : 0 < k) (S : Finset (Option (Fin r × Fin k)))
    (hS : S.card ≤ r * k) :
    ∃ M : Fin r → FinDist (Option (Fin k)), ∀ s ∈ S,
      (finMixture (specialistSource r k s) M).tv (specialistTarget r k s) ≤
        1 - (r : ℝ) / ((r : ℝ) * ((k : ℝ) + 1) - 1) := by
  classical
  have hcard : S.card < Fintype.card (Option (Fin r × Fin k)) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    omega
  have hex : ∃ drop, drop ∉ S := by
    by_contra! h
    have heq : S = Finset.univ := Finset.eq_univ_of_forall h
    rw [heq, Finset.card_univ] at hcard
    exact (lt_irrefl _ hcard)
  obtain ⟨drop,hdrop⟩ := hex
  obtain ⟨M, hM⟩ := specialist_delete_feasible r k hk drop
  exact ⟨M, fun s hs ↦ hM s (fun he ↦ hdrop (he ▸ hs))⟩

/-- The local tolerance is strictly smaller than the global one. -/
theorem specialist_strict_gap (hk : 0 < k) :
    1 - (r : ℝ) / ((r : ℝ) * ((k : ℝ) + 1) - 1) <
      1 - 1 / ((k : ℝ) + 1) := by
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (r : ℝ) * ((k : ℝ) + 1) - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith)
      (show 0 ≤ (k : ℝ) - 1 by linarith)]
  have hc : 0 < (k : ℝ) + 1 := by linarith
  have hh : 1 / ((k : ℝ) + 1) < (r : ℝ) / ((r : ℝ) * ((k : ℝ) + 1) - 1) :=
    (div_lt_div_iff₀ hc hd).2 (by linarith)
  linarith

/-- A sharp counterfamily to every smaller local-to-global test of this form. -/
theorem specialist_sharp (hk : 0 < k) :
    (∀ S : Finset (Option (Fin r × Fin k)), S.card ≤ r * k →
      ∃ M : Fin r → FinDist (Option (Fin k)), ∀ s ∈ S,
        (finMixture (specialistSource r k s) M).tv (specialistTarget r k s) ≤
          1 - (r : ℝ) / ((r : ℝ) * ((k : ℝ) + 1) - 1)) ∧
    ¬ (∃ M : Fin r → FinDist (Option (Fin k)), ∀ s,
        (finMixture (specialistSource r k s) M).tv (specialistTarget r k s) ≤
          1 - (r : ℝ) / ((r : ℝ) * ((k : ℝ) + 1) - 1)) := by
  refine ⟨specialist_proper_local r k hk, ?_⟩
  rintro ⟨M,hM⟩
  exact (not_le_of_gt (specialist_strict_gap r k hk)) (specialist_full_lower r k M _ hM)

end Specialists

/-- Rank two and three target labels: every four-state test passes at 3/5, but the five-state
test fails. Its actual global optimum is 2/3 by the uniform attaining kernel. -/
theorem noisy_rank_two_three_outputs :
    (∀ S : Finset (Option (Fin 2 × Fin 2)), S.card ≤ 4 →
      ∃ M : Fin 2 → FinDist (Option (Fin 2)), ∀ s ∈ S,
        (finMixture (specialistSource 2 2 s) M).tv (specialistTarget 2 2 s) ≤ 3/5) ∧
    (∀ M : Fin 2 → FinDist (Option (Fin 2)), ∀ δ : ℝ,
      (∀ s, (finMixture (specialistSource 2 2 s) M).tv (specialistTarget 2 2 s) ≤ δ) →
      2/3 ≤ δ) ∧
    (∃ M : Fin 2 → FinDist (Option (Fin 2)), ∀ s,
      (finMixture (specialistSource 2 2 s) M).tv (specialistTarget 2 2 s) = 2/3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨M,hM⟩ := specialist_proper_local 2 2 (by decide) S hS
    refine ⟨M, fun s hs ↦ ?_⟩
    have h := hM s hs
    norm_num at h ⊢
    linarith
  · intro M δ hM
    have h := specialist_full_lower 2 2 M δ hM
    norm_num at h ⊢
    linarith
  · obtain ⟨M,hM⟩ := specialist_full_attains 2 2
    exact ⟨M, fun s ↦ by have h := hM s; norm_num at h ⊢; linarith⟩

end MathEconLib.Probability.FinDist
