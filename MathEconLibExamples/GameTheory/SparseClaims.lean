/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Short certificates of insufficient coalition funding

Each player is covered with total weight one. Empty groups receive zero weight.
Even with arbitrary signed outside earnings, a strongest weighted claim needs at most
as many positive entries as players. This is a certificate-size result only.
The proof takes an extreme maximizer and perturbs any dependence of its active columns.

The balanced-collection criterion motivating the application is due to Bondareva
(1963) and Shapley (1967), On balanced sets and cores, doi:10.1002/nav.3800140404.
For the size bound on minimal balanced collections and the resulting certificate,
see Meir, Rosenschein and Malizia (2011), *Subsidies, Stability, and Restricted
Cooperation in Coalitional Games*, Lemma 5 and Corollary 6,
doi:10.5591/978-1-57735-516-8/IJCAI11-060.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SparseClaims

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Membership column for one coalition. -/
def col (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

/-- Normalized weights on nonempty coalitions. -/
def feasible (w : Finset I → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ w ∅ = 0 ∧ ∀ i, ∑ S, w S * col S i = 1

/-- Total claim at a given weighting. -/
def claim (v w : Finset I → ℝ) : ℝ := ∑ S, w S * v S

private theorem compact_weights :
    IsCompact {w : Finset I → ℝ | feasible w} := by
  have hc : IsClosed {w : Finset I → ℝ | feasible w} := by
    unfold feasible
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const))
  apply (isCompact_Icc (a := (0 : Finset I → ℝ)) (b := 1)).of_isClosed_subset hc
  intro w hw
  refine ⟨hw.1, fun S => ?_⟩
  change w S ≤ 1
  rcases S.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · rw [he, hw.2.1]
    exact zero_le_one
  have h := single_le_sum (f := fun T => w T * col T i)
    (fun T _ => mul_nonneg (hw.1 T) (by unfold col; split <;> simp)) (mem_univ S)
  rw [hw.2.2 i] at h
  simpa [col, hi] using h

private theorem dependence (w : Finset I → ℝ)
    (h : Fintype.card I < (univ.filter fun S => 0 < w S).card) :
    ∃ d : Finset I → ℝ, (∀ S, d S ≠ 0 → 0 < w S) ∧
      (∀ i, ∑ S, d S * col S i = 0) ∧ ∃ S, d S ≠ 0 := by
  let A := univ.filter fun S => 0 < w S
  have hn : ¬LinearIndependent ℝ (fun S : A => col S.val) := by
    intro hi
    have hk := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe] at hk
    exact h.not_ge hk
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  let d (S : Finset I) := if hs : S ∈ A then g ⟨S, hs⟩ else 0
  refine ⟨d, ?_, ?_, j.val, by simpa [d, j.property] using hj⟩
  · intro S hs
    by_cases hm : S ∈ A
    · exact (mem_filter.mp hm).2
    · exact False.elim (hs (by simp [d, hm]))
  · intro i
    let p : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have he := congrArg p hg
    rw [map_sum, map_zero] at he
    simp only [map_smul, smul_eq_mul] at he
    rw [← sum_subset (subset_univ A) (f := fun S => d S * col S i)
      (by intro S _ hs; simp [d, hs]), ← sum_finset_coe]
    refine Eq.trans (sum_congr rfl ?_) he
    intro S _
    simp [d, p]

private theorem small_step {w d : Finset I → ℝ} (hw : feasible w)
    (hd : ∀ S, d S ≠ 0 → 0 < w S) (hn : ∃ S, d S ≠ 0) :
    ∃ e : ℝ, 0 < e ∧ ∀ S, e * |d S| ≤ w S := by
  obtain ⟨T, hT⟩ := hn
  let A := univ.filter fun S => d S ≠ 0
  have ha : A.Nonempty := ⟨T, mem_filter.mpr ⟨mem_univ _, hT⟩⟩
  obtain ⟨j, hj, hmin⟩ := exists_min_image A (fun S => w S / |d S|) ha
  have hj' := (mem_filter.mp hj).2
  refine ⟨_, div_pos (hd j hj') (abs_pos.mpr hj'), fun S => ?_⟩
  by_cases hs : d S = 0
  · rw [hs, abs_zero, mul_zero]
    exact hw.1 S
  · exact (le_div_iff₀ (abs_pos.mpr hs)).mp (hmin S (mem_filter.mpr ⟨mem_univ _, hs⟩))

private theorem perturb {w d : Finset I → ℝ} (hw : feasible w)
    (hs : ∀ S, d S ≠ 0 → 0 < w S) (hd : ∀ i, ∑ S, d S * col S i = 0)
    {t : ℝ} (ht : ∀ S, |t| * |d S| ≤ w S) :
    feasible (fun S => w S + t * d S) := by
  have he : d ∅ = 0 := by
    by_contra h
    exact (hs ∅ h).ne hw.2.1.symm
  refine ⟨fun S => ?_, by simp [he, hw.2.1], fun i => ?_⟩
  · have h := ht S
    rw [← abs_mul] at h
    linarith [(abs_le.mp h).1]
  · simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hw.2.2 i, hd i,
      mul_zero, add_zero]

omit [DecidableEq I] in
private theorem shift_claim (v w d : Finset I → ℝ) (t : ℝ) :
    claim v (fun S => w S + t * d S) = claim v w + t * claim v d := by
  simp only [claim, add_mul, mul_assoc, sum_add_distrib, mul_sum]

/-- Some feasible weighting attains the largest total claim with at most as many positively
weighted coalitions as there are players. Coalition values may have any sign. -/
theorem sparse_max (v : Finset I → ℝ) :
    ∃ w, feasible w ∧ (univ.filter fun S => 0 < w S).card ≤ Fintype.card I ∧
      ∀ z, feasible z → claim v z ≤ claim v w := by
  have hn : {w : Finset I → ℝ | feasible w}.Nonempty := by
    by_cases hI : Nonempty I
    · let := hI
      have hne : (univ : Finset I) ≠ ∅ := univ_nonempty.ne_empty
      refine ⟨fun S => if S = univ then 1 else 0, fun S => ?_, ?_, fun i => ?_⟩
      · by_cases h : S = univ <;> simp [h]
      · simp [Ne.symm hne]
      · rw [sum_eq_single univ]
        · simp [col]
        · intro S _ hs
          simp [hs]
        · simp
    · let : IsEmpty I := not_nonempty_iff.mp hI
      exact ⟨fun _ => 0, fun _ => le_rfl, rfl, fun i => isEmptyElim i⟩
  have hc : Continuous (claim v) := by unfold claim; fun_prop
  obtain ⟨u, hu, hmax⟩ := compact_weights.exists_isMaxOn hn hc.continuousOn
  let M := {w : Finset I → ℝ | feasible w} ∩ {w | claim v w = claim v u}
  have hM : IsCompact M := compact_weights.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨w, hw⟩ := hM.extremePoints_nonempty ⟨u, hu, rfl⟩
  obtain ⟨⟨hf, he⟩, hleft⟩ := mem_extremePoints_iff_left.mp hw
  change claim v w = claim v u at he
  refine ⟨w, hf, ?_, fun z hz => (show claim v z ≤ claim v u from hmax hz).trans he.ge⟩
  apply le_of_not_gt
  intro h
  obtain ⟨d, hs, hd, hnz⟩ := dependence w h
  obtain ⟨e, hp, hb⟩ := small_step hf hs hnz
  have plus := perturb hf hs hd (t := e) (by rwa [abs_of_pos hp])
  have minus := perturb hf hs hd (t := -e) (by rwa [abs_neg, abs_of_pos hp])
  have h₁ : claim v (fun S => w S + e * d S) ≤ claim v u := hmax plus
  have h₂ : claim v (fun S => w S + -e * d S) ≤ claim v u := hmax minus
  rw [shift_claim] at h₁ h₂
  have eq := hleft (fun S => w S + e * d S) ⟨plus, by
    change claim v _ = claim v u
    rw [shift_claim]
    linarith⟩ (fun S => w S + -e * d S) ⟨minus, by
    change claim v _ = claim v u
    rw [shift_claim]
    linarith⟩ (by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext S
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
  obtain ⟨S, hS⟩ := hnz
  have hh : w S + e * d S = w S := congrFun eq S
  exact (mul_ne_zero hp.ne' hS) (by linarith)

/-- If a weighted objection succeeds, a sparse one succeeds. -/
theorem sparse_objection (v : Finset I → ℝ) (B : ℝ)
    (h : ∃ z, feasible z ∧ B < claim v z) :
    ∃ w, feasible w ∧ (univ.filter fun S => 0 < w S).card ≤ Fintype.card I ∧ B < claim v w := by
  obtain ⟨z, hz, hb⟩ := h
  obtain ⟨w, hw, hs, hmax⟩ := sparse_max v
  exact ⟨w, hw, hs, hb.trans_le (hmax z hz)⟩


private def singletonWorth (S : Finset I) : ℝ := if S.card = 1 then 1 else 0

private theorem singleton_feasible : feasible (singletonWorth : Finset I → ℝ) := by
  refine ⟨fun S => ?_, by simp [singletonWorth], fun i => ?_⟩
  · unfold singletonWorth
    split <;> norm_num
  · rw [sum_eq_single ({i} : Finset I)]
    · simp [singletonWorth, col]
    · intro S _ hne
      by_cases hs : S.card = 1
      · obtain ⟨j, rfl⟩ := card_eq_one.mp hs
        have hij : i ≠ j := by
          intro h
          subst j
          exact hne rfl
        simp [singletonWorth, col, hij]
      · simp [singletonWorth, hs]
    · simp

-- Only singleton coalitions have positive worth in this game.
omit [DecidableEq I] in
private theorem singleton_claim (w : Finset I → ℝ) :
    claim singletonWorth w = ∑ i : I, w {i} := by
  classical
  let A := univ.image (fun i : I => ({i} : Finset I))
  have hA (S : Finset I) : S ∈ A ↔ S.card = 1 := by
    simp only [A, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      simp
    · intro h
      obtain ⟨i, hi⟩ := card_eq_one.mp h
      exact ⟨i, hi.symm⟩
  unfold claim
  rw [← sum_subset (subset_univ A) (f := fun S => w S * singletonWorth S)
    (by
      intro S _ hs
      have hne : S.card ≠ 1 := fun h => hs ((hA S).mpr h)
      simp [singletonWorth, hne])]
  unfold A
  rw [sum_image]
  · simp [singletonWorth]
  · intro i _ j _ h
    simpa using h

private theorem singleton_weight_le (w : Finset I → ℝ) (hw : feasible w) (i : I) :
    w {i} ≤ 1 := by
  have h := single_le_sum (f := fun S => w S * col S i)
    (fun S _ => mul_nonneg (hw.1 S) (by unfold col; split <;> norm_num))
    (mem_univ ({i} : Finset I))
  rw [hw.2.2 i] at h
  simpa [col] using h

private theorem singleton_weights_eq (w : Finset I → ℝ) (hw : feasible w)
    (hmax : ∀ z : Finset I → ℝ, feasible z → claim singletonWorth z ≤ claim singletonWorth w) :
    w = singletonWorth := by
  have hle : (∑ i : I, w {i}) ≤ ∑ _ : I, (1 : ℝ) :=
    sum_le_sum fun i _ => singleton_weight_le w hw i
  have hge := hmax singletonWorth singleton_feasible
  rw [singleton_claim, singleton_claim] at hge
  have heq : (∑ i : I, w {i}) = ∑ _ : I, (1 : ℝ) :=
    le_antisymm hle (by simpa [singletonWorth] using hge)
  have hzero : ∑ i : I, (1 - w {i}) = 0 := by
    rw [sum_sub_distrib, heq, sub_self]
  have hone (i : I) : w {i} = 1 := by
    have h := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (singleton_weight_le w hw i))).mp hzero i (mem_univ i)
    linarith
  funext S
  by_cases hs : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hs
    simp [singletonWorth, hone]
  · rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [singletonWorth, hw.2.1]
    have hne : S ≠ {i} := by
      intro h
      subst S
      simp at hs
    have hrest : ∑ T ∈ univ.erase ({i} : Finset I), w T * col T i = 0 := by
      have h := add_sum_erase univ (fun T => w T * col T i) (mem_univ ({i} : Finset I))
      rw [hw.2.2 i] at h
      simpa [col, hone, sub_eq_zero] using h
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun T _ => mul_nonneg (hw.1 T) (by unfold col; split <;> norm_num))).mp hrest S
        (mem_erase.mpr ⟨hne, mem_univ S⟩)
    simpa [col, hi, singletonWorth, hs] using hz

omit [DecidableEq I] in
private theorem singleton_support :
    (univ.filter fun S : Finset I => 0 < singletonWorth S).card = Fintype.card I := by
  classical
  have heq : (univ.filter fun S : Finset I => 0 < singletonWorth S) =
      univ.image (fun i : I => ({i} : Finset I)) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image]
    by_cases h : S.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      simp [singletonWorth]
    · simp only [singletonWorth, h, ite_false, lt_irrefl, false_iff]
      rintro ⟨i, rfl⟩
      simp at h
  rw [heq, card_image_of_injective]
  · simp
  · intro i j h
    simpa using h

-- In the game with singleton worth one and all other worths zero, the strongest
-- normalized balanced claim is unique and necessarily uses all n singletons.
example (n : ℕ) :
    ∃ w : Finset (Fin n) → ℝ, feasible w ∧
      claim singletonWorth w = n ∧
      (univ.filter fun S => 0 < w S).card = n ∧
      (∀ z : Finset (Fin n) → ℝ, feasible z → claim singletonWorth z ≤ claim singletonWorth w) ∧
      ∀ z : Finset (Fin n) → ℝ, feasible z →
        claim singletonWorth z = claim singletonWorth w → z = w := by
  obtain ⟨w, hw, _, hmax⟩ := sparse_max (singletonWorth : Finset (Fin n) → ℝ)
  have he := singleton_weights_eq w hw hmax
  refine ⟨w, hw, ?_, ?_, hmax, ?_⟩
  · rw [he, singleton_claim]
    simp [singletonWorth]
  · rw [he, singleton_support]
    simp
  · intro z hz hzmax
    rw [he]
    apply singleton_weights_eq z hz
    intro u hu
    exact (hmax u hu).trans_eq hzmax.symm

end MathEconLib.Examples.SparseClaims
