/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.Information
import Mathlib.Topology.Sion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-prior randomization criterion

A single stochastic decoder from replacement reports to original reports minimizes
prior-weighted total variation error. A finite decision problem attains that loss.
The proof uses Sion's minimax theorem on stochastic matrices and bounded payoff tables.
States outside the support of the prior need not be recovered.

See Brendan van Rooyen, *Machine Learning via Transitions* (2015), §2.5, Theorem 2.31.
Here we maximize payoffs in [0,1] and use half the L1 distance for total variation.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

/-- Mean total variation error of simulating P by postprocessing Q with K. -/
noncomputable def reconstructionError (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (K : Z → FinDist Y) : ℝ :=
  ∑ t, π.pmf t * ((∑ y, |(P t).pmf y - (FinDist.finMixture (Q t) K).pmf y|) / 2)

private noncomputable def gapForm (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (k : Z → Y → ℝ) (v : Y → Θ → ℝ) : ℝ :=
  ∑ t, π.pmf t * ∑ y, ((P t).pmf y - ∑ z, (Q t).pmf z * k z y) * v y t

private theorem gap_eq (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (K : Z → FinDist Y) (v : Y → Θ → ℝ) :
    gapForm π P Q (fun z ↦ (K z).pmf) v = rulePayoff π P v id -
      rulePayoff π (fun t ↦ FinDist.finMixture (Q t) K) v id := by
  simp only [gapForm, rulePayoff, FinDist.expect_eq_sum, smul_eq_mul, id_eq,
    FinDist.finMixture_pmf, sub_mul, Finset.sum_sub_distrib, mul_sub]

private theorem row_identity (p q : FinDist Y) :
    ∑ y, max (p.pmf y - q.pmf y) 0 = (∑ y, |p.pmf y - q.pmf y|) / 2 := by
  have h (d : ℝ) : max d 0 = (|d| + d) / 2 := by
    rcases le_total 0 d with hd | hd
    · rw [max_eq_left hd, abs_of_nonneg hd]
      ring
    · rw [max_eq_right hd, abs_of_nonpos hd]
      ring
  simp only [h, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, FinDist.sum_one, sub_self, add_zero]

private theorem gap_le (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (K : Z → FinDist Y) (v : Y → Θ → ℝ) (hv : v ∈ Set.Icc 0 1) :
    gapForm π P Q (fun z ↦ (K z).pmf) v ≤ reconstructionError π P Q K := by
  unfold gapForm reconstructionError
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (π.nonneg t)
  rw [← row_identity]
  apply Finset.sum_le_sum
  intro y _
  let d := (P t).pmf y - (FinDist.finMixture (Q t) K).pmf y
  change d * v y t ≤ max d 0
  rcases le_total 0 d with h | h
  · exact (mul_le_of_le_one_right h (hv.2 y t)).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hv.1 y t)).trans (le_max_right _ _)

/-- Any decoder controls every finite decision problem with unit-interval payoffs. -/
theorem decisionValue_sub_le_reconstructionError {A : Type*} [Fintype A] [Nonempty A]
    (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) (K : Z → FinDist Y)
    (v : A → Θ → ℝ) (hv : v ∈ Set.Icc 0 1) :
    decisionValue π P v - decisionValue π Q v ≤ reconstructionError π P Q K := by
  obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P v
  have h := gap_le π P Q K (v ∘ r) ⟨fun y ↦ hv.1 (r y), fun y ↦ hv.2 (r y)⟩
  rw [gap_eq] at h
  rw [← hr]
  have hq := rulePayoff_le_decisionValue π (fun t ↦ FinDist.finMixture (Q t) K) v r
  exact (sub_le_sub le_rfl (hq.trans (decisionValue_garble_le π Q v K))).trans h

variable [Nonempty Y]

private theorem saddle (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
      ∀ L : Z → FinDist Y, ∀ w ∈ Set.Icc (0 : Y → Θ → ℝ) 1,
        gapForm π P Q (fun z ↦ (K z).pmf) w ≤ gapForm π P Q (fun z ↦ (L z).pmf) v := by
  let rows : Set (Y → ℝ) := {p | (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1}
  let X : Set (Z → Y → ℝ) := Set.univ.pi fun _ ↦ rows
  let B := Set.Icc (0 : Y → Θ → ℝ) 1
  have nx : X.Nonempty := ⟨fun _ ↦ (FinDist.uniform : FinDist Y).pmf,
    fun _ _ ↦ (FinDist.uniform : FinDist Y).property⟩
  have cr : Convex ℝ rows := by
    intro p hp q hq a b ha hb hab
    constructor
    · intro y
      exact add_nonneg (mul_nonneg ha (hp.1 y)) (mul_nonneg hb (hq.1 y))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]
  have cx : Convex ℝ X := convex_pi fun _ _ ↦ cr
  have kr : IsCompact rows :=
    isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (FinDist Y))
  have kx : IsCompact X := isCompact_univ_pi fun _ ↦ kr
  have nb : B.Nonempty := ⟨0, le_rfl, fun _ _ ↦ zero_le_one⟩
  have cb : Convex ℝ B := convex_Icc _ _
  have cv (v : Y → Θ → ℝ) : ConvexOn ℝ X (fun k ↦ gapForm π P Q k v) := by
    refine ⟨cx, ?_⟩
    intro k _ l _ a b _ _ hab
    simp only [gapForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro y _
    have h : (∑ z, (Q t).pmf z * (a * k z y + b * l z y)) =
        a * (∑ z, (Q t).pmf z * k z y) + b * (∑ z, (Q t).pmf z * l z y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h, show b = 1 - a by linarith]
    exact le_of_eq (by ring)
  have cc (k : Z → Y → ℝ) : ConcaveOn ℝ B (gapForm π P Q k) := by
    refine ⟨cb, ?_⟩
    intro v _ w _ a b _ _ _
    simp only [gapForm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro y _
    exact le_of_eq (by ring)
  obtain ⟨k, hk, v, hv, hs⟩ := Sion.exists_isSaddlePointOn (f := gapForm π P Q)
    nx cx kx (fun v _ ↦ (show Continuous (fun k ↦ gapForm π P Q k v) from by
      unfold gapForm; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun v _ ↦ (cv v).quasiconvexOn) cb nb isCompact_Icc
    (fun k _ ↦ (show Continuous (gapForm π P Q k) from by
      unfold gapForm; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun k _ ↦ (cc k).quasiconcaveOn)
  exact ⟨fun z ↦ ⟨k z, hk z (Set.mem_univ z)⟩, v, hv, fun L w hw ↦
    hs (fun z ↦ (L z).pmf) (fun z _ ↦ (L z).property) w hw⟩

/-- A single decoder and a report-indexed menu attain equal error and loss.
By the decoder bound, they are simultaneously optimal. -/
theorem exists_reconstructionError_eq_decisionValue_sub (π : FinDist Θ)
    (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ K : Z → FinDist Y, ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
      reconstructionError π P Q K = decisionValue π P v - decisionValue π Q v := by
  classical
  obtain ⟨K, v, hv, hs⟩ := saddle π P Q
  obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π Q v
  let L := fun z ↦ FinDist.pure (r z)
  let w := fun y t ↦ if (FinDist.finMixture (Q t) K).pmf y ≤ (P t).pmf y then (1 : ℝ) else 0
  have hw : w ∈ Set.Icc 0 1 := by
    constructor <;> intro y t <;> simp only [w, Pi.zero_apply, Pi.one_apply] <;>
      split <;> simp
  refine ⟨K, v, hv, le_antisymm ?_ (decisionValue_sub_le_reconstructionError π P Q K v hv)⟩
  have he : reconstructionError π P Q K = gapForm π P Q (fun z ↦ (K z).pmf) w := by
    unfold reconstructionError gapForm
    apply Finset.sum_congr rfl
    intro t _
    rw [← row_identity]
    apply congrArg (π.pmf t * ·)
    apply Finset.sum_congr rfl
    intro y _
    change max ((P t).pmf y - (FinDist.finMixture (Q t) K).pmf y) 0 =
      ((P t).pmf y - (FinDist.finMixture (Q t) K).pmf y) * w y t
    unfold w
    split
    · next h => rw [max_eq_left (sub_nonneg.mpr h), mul_one]
    · next h => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), mul_zero]
  rw [he]
  refine (hs L w hw).trans ?_
  rw [gap_eq]
  have hL : rulePayoff π (fun t ↦ FinDist.finMixture (Q t) L) v id =
      rulePayoff π Q v r := by
    rw [rulePayoff_eq_sum, rulePayoff_eq_sum]
    simp only [signalPayoff_garble, L, FinDist.pure_pmf, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  rw [hL, hr]
  exact sub_le_sub (rulePayoff_le_decisionValue π P v id) le_rfl

/-- An error budget is feasible exactly when every bounded report-indexed
menu meets the same decision-loss budget. The decoder cannot depend on the menu. -/
theorem exists_reconstruction_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (d : ℝ) :
    (∃ K : Z → FinDist Y, reconstructionError π P Q K ≤ d) ↔
      ∀ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 → decisionValue π P v - decisionValue π Q v ≤ d := by
  constructor
  · rintro ⟨K, hK⟩ v hv
    exact (decisionValue_sub_le_reconstructionError π P Q K v hv).trans hK
  · intro h
    obtain ⟨K, v, hv, he⟩ := exists_reconstructionError_eq_decisionValue_sub π P Q
    exact ⟨K, he.trans_le (h v hv)⟩

omit [Nonempty Y] in
/-- Zero reconstruction error requires exact recovery only on the prior support. -/
theorem reconstructionError_eq_zero_iff (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (K : Z → FinDist Y) :
    reconstructionError π P Q K = 0 ↔
      ∀ t, 0 < π.pmf t → FinDist.finMixture (Q t) K = P t := by
  let d := fun t y ↦ |(P t).pmf y - (FinDist.finMixture (Q t) K).pmf y|
  have hn (t : Θ) : 0 ≤ π.pmf t * ((∑ y, d t y) / 2) :=
    mul_nonneg (π.nonneg t) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two)
  unfold reconstructionError
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ hn t)]
  constructor
  · intro h t ht
    have hz := (mul_eq_zero.mp (h t (Finset.mem_univ t))).resolve_left ht.ne'
    have hs : ∑ y, d t y = 0 := by linarith
    apply FinDist.ext
    intro y
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (f := d t)
      (fun _ _ ↦ abs_nonneg _)).mp hs y (Finset.mem_univ y)
    exact (sub_eq_zero.mp (abs_eq_zero.mp hy)).symm
  · intro h t _
    rcases (π.nonneg t).eq_or_lt with ht | ht
    · rw [← ht, zero_mul]
    · simp [d, h t ht]

/-- Exact simulation on the prior support is equivalent to weakly improving
every unit-interval decision with one action per original report. -/
theorem exists_decoder_iff_decisionValue_le (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) :
    (∃ K : Z → FinDist Y, ∀ t, 0 < π.pmf t → FinDist.finMixture (Q t) K = P t) ↔
      ∀ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 → decisionValue π P v ≤ decisionValue π Q v := by
  have hn (K : Z → FinDist Y) : 0 ≤ reconstructionError π P Q K :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (π.nonneg t)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two)
  have he := exists_reconstruction_iff π P Q 0
  simp only [sub_nonpos] at he
  rw [← he]
  exact exists_congr fun K ↦ (reconstructionError_eq_zero_iff π P Q K).symm.trans
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (hn K)⟩

end MathEconLib.Decision
