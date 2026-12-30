/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Zero squared-error segmentation and insufficient-label certificates

For indexed finite observations, assignments to k labels and k freely chosen
representatives, zero squared-distance loss is achievable exactly when at
most k distinct observations occur. This formulation uses native finite sums,
metric distance and functions, not a new clustering representation. It
weights every observation index equally, so repeated observations are counted
with multiplicity.

For insufficient labels, two distinct observations share a label. Their
distance supplies a positive lower bound on any candidate's squared-error
loss. A finite minimum of the distances between distinct observations yields
a uniform positive gap. The zero optimum is attained; no general positive
optimum in arbitrary metric spaces or algorithmic convergence is claimed.
-/

@[expose] public section

open scoped BigOperators

namespace MathEconLib.Statistics

variable {I E : Type*} [Fintype I] [MetricSpace E]

/-- Squared-distance segmentation has nonnegative loss, even with no observed rows. -/
theorem segmentation_loss_nonneg {k : ℕ} (x : I → E) (c : Fin k → E) (g : I → Fin k) :
    0 ≤ ∑ i, dist (x i) (c (g i)) ^ 2 :=
  Finset.sum_nonneg fun _i _ ↦ sq_nonneg _

/-- Zero loss means that every observed point is exactly represented. -/
theorem segmentation_loss_eq_zero_iff {k : ℕ} (x : I → E)
    (c : Fin k → E) (g : I → Fin k) :
    (∑ i, dist (x i) (c (g i)) ^ 2) = 0 ↔ ∀ i, x i = c (g i) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _i _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const]
  constructor
  · intro h i
    apply dist_eq_zero.mp
    nlinarith only [h i]
  · intro h i
    rw [h i, dist_self, zero_pow (by decide)]

/-- Every zero-loss segmentation needs at least as many labels as distinct observations. -/
theorem card_image_le_of_segmentation_zero [DecidableEq E] {k : ℕ}
    (x : I → E) (c : Fin k → E) (g : I → Fin k)
    (h : (∑ i, dist (x i) (c (g i)) ^ 2) = 0) :
    (Finset.univ.image x).card ≤ k := by
  have hzero := (segmentation_loss_eq_zero_iff x c g).mp h
  have hsub : Finset.univ.image x ⊆ Finset.univ.image c := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨g i, Finset.mem_univ _, (hzero i).symm⟩
  calc
    _ ≤ (Finset.univ.image c).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

/-- Exact zero attainment, with unused centers filled by an arbitrary ambient
point. Nonempty ambient space is needed if the data are empty and k is positive.
The theorem also allows k = 0 and an empty observation type. -/
theorem exists_segmentation_zero_iff [DecidableEq E] [Nonempty E] (x : I → E) (k : ℕ) :
    (∃ (c : Fin k → E) (g : I → Fin k), (∑ i, dist (x i) (c (g i)) ^ 2) = 0) ↔
      (Finset.univ.image x).card ≤ k := by
  classical
  constructor
  · rintro ⟨c, g, h⟩
    exact card_image_le_of_segmentation_zero x c g h
  · intro h
    let s := Finset.univ.image x
    have hc : Fintype.card s ≤ Fintype.card (Fin k) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let a (i : I) : s := ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    let c (j : Fin k) : E :=
      if hj : ∃ z : s, e z = j then (Classical.choose hj).val else Classical.choice ‹Nonempty E›
    refine ⟨c, e ∘ a, (segmentation_loss_eq_zero_iff _ _ _).2 ?_⟩
    intro i
    have hi : ∃ z : s, e z = e (a i) := ⟨a i, rfl⟩
    have he : Classical.choose hi = a i := e.injective (Classical.choose_spec hi)
    change x i = c (e (a i))
    unfold c
    rw [dite_eq_left hi, he]

omit [MetricSpace E] in
/-- Too few labels force a collision among distinct observed values. -/
theorem exists_distinct_same_label [DecidableEq E] {k : ℕ} (x : I → E)
    (g : I → Fin k) (h : k < (Finset.univ.image x).card) :
    ∃ i j, x i ≠ x j ∧ g i = g j := by
  classical
  by_contra hn
  let s := Finset.univ.image x
  have hrep (a : s) : ∃ i, x i = a.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
    exact ⟨i, hi⟩
  let rep (a : s) : I := Classical.choose (hrep a)
  have hr (a : s) : x (rep a) = a.val := Classical.choose_spec (hrep a)
  have hinj : Function.Injective (fun a : s ↦ g (rep a)) := by
    intro a b hab
    apply Subtype.ext
    by_contra hh
    apply hn
    exact ⟨rep a, rep b, by simpa only [hr] using hh, hab⟩
  have hc := Fintype.card_le_of_injective (fun a : s ↦ g (rep a)) hinj
  rw [Fintype.card_coe, Fintype.card_fin] at hc
  exact (not_le_of_gt h) hc

/-- Two distinct observed values assigned to the same label incur at least half
their squared separation, regardless of the location of their common center. -/
theorem same_label_squared_loss_lower {k : ℕ} (x : I → E) (c : Fin k → E)
    (g : I → Fin k) {i j : I} (hij : i ≠ j) (hg : g i = g j) :
    dist (x i) (x j) ^ 2 / 2 ≤ ∑ t, dist (x t) (c (g t)) ^ 2 := by
  classical
  have hs : (∑ t ∈ ({i,j} : Finset I), dist (x t) (c (g t)) ^ 2) ≤
      ∑ t, dist (x t) (c (g t)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ ↦ sq_nonneg _)
  rw [Finset.sum_pair hij] at hs
  have ht : dist (x i) (x j) ≤ dist (x i) (c (g i)) + dist (x j) (c (g j)) := by
    calc
      _ ≤ dist (x i) (c (g i)) + dist (c (g i)) (x j) := dist_triangle _ _ _
      _ = _ := by rw [dist_comm (c (g i)) (x j), hg]
  have hsq : dist (x i) (x j) ^ 2 ≤
      (dist (x i) (c (g i)) + dist (x j) (c (g j))) ^ 2 :=
    (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).2 ht
  nlinarith only [hs, hsq, sq_nonneg (dist (x i) (c (g i)) - dist (x j) (c (g j)))]

/-- A positive lower bound applies uniformly when the labels are too few.
This rules out convergence to zero loss even if a positive optimum need not be
attained in the ambient metric space. If no assignments exist, the bound is
vacuous. -/
theorem exists_uniform_positive_segmentation_gap [DecidableEq E] (x : I → E) (k : ℕ)
    (h : k < (Finset.univ.image x).card) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (c : Fin k → E) (g : I → Fin k),
      ε ≤ ∑ t, dist (x t) (c (g t)) ^ 2 := by
  classical
  let s : Finset (I × I) := Finset.univ.filter fun z ↦ x z.1 ≠ x z.2
  by_cases hs : s.Nonempty
  · let δ := s.inf' hs (fun z ↦ dist (x z.1) (x z.2))
    have hp : 0 < δ := (Finset.lt_inf'_iff hs).2 fun z hz ↦
      dist_pos.mpr (Finset.mem_filter.mp hz).2
    refine ⟨δ ^ 2 / 2, by positivity, fun c g ↦ ?_⟩
    obtain ⟨i, j, hne, hg⟩ := exists_distinct_same_label x g h
    have hij : i ≠ j := fun e ↦ hne (congrArg x e)
    have hm : (i,j) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hδ : δ ≤ dist (x i) (x j) := Finset.inf'_le _ hm
    have hsq := (sq_le_sq₀ hp.le dist_nonneg).2 hδ
    exact le_trans (by linarith only [hsq]) (same_label_squared_loss_lower x c g hij hg)
  · refine ⟨1, by norm_num, fun c g ↦ ?_⟩
    obtain ⟨i, j, hne, _⟩ := exists_distinct_same_label x g h
    exact False.elim (hs ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩)

end MathEconLib.Statistics
