/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Econometrics.Identification.Linear
public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Minimum additional linear measurements for identification

The dimension of the target image of the observation kernel gives the exact number
of additional scalar linear measurements needed to identify the target on unrestricted
fibers. A projection onto the observation kernel gives a compatible attaining family.

For a finite probability law with strictly positive cell weights, every signed
mass-zero kernel direction is locally realizable in both directions. Thus the same
linear obstruction is an actual failure of point identification in the simplex.
At boundary laws this need not hold.

The algebraic rank argument is a direct application of rank-nullity and the existence
of complements. It extends the native EC1 kernel criterion rather than introducing a
new model carrier or repeating its linear representation theorem.
-/

public section

open scoped BigOperators

namespace MathEconLib.Identification

section Linear

variable {B Y V : Type*} [AddCommGroup B] [Module ℝ B] [Module.Finite ℝ B]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup V] [Module ℝ V]

/-- A target can be identified by adding `n` scalar probes exactly when its image on
the original measurement kernel has dimension at most `n`. -/
theorem exists_linear_probes_iff (M : B →ₗ[ℝ] Y) (P : B →ₗ[ℝ] V) (n : ℕ) :
    (∃ Q : B →ₗ[ℝ] (Fin n → ℝ), ∀ x, M x = 0 → Q x = 0 → P x = 0) ↔
      Module.finrank ℝ (P.comp M.ker.subtype).range ≤ n := by
  classical
  let K := M.ker
  let p := P.comp K.subtype
  constructor
  · rintro ⟨Q, hQ⟩
    let q := Q.comp K.subtype
    have hk : q.ker ≤ p.ker := by
      intro x hx
      exact LinearMap.mem_ker.mpr
        (hQ x (LinearMap.mem_ker.mp x.property) (LinearMap.mem_ker.mp hx))
    have hp := p.finrank_range_add_finrank_ker
    have hq := q.finrank_range_add_finrank_ker
    have hm := Submodule.finrank_mono hk
    have hqr : Module.finrank ℝ q.range ≤ n := by
      simpa [Module.finrank_pi] using Submodule.finrank_le q.range
    change Module.finrank ℝ p.range ≤ n
    omega
  · intro h
    have hd : Module.finrank ℝ p.range ≤ Module.finrank ℝ (Fin n → ℝ) := by
      simpa [Module.finrank_pi] using h
    obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp hd
    obtain ⟨C, hC⟩ := K.exists_isCompl
    let Q := j.comp (p.rangeRestrict.comp (K.projectionOnto C hC))
    refine ⟨Q, fun x hm hq => ?_⟩
    let y : K := ⟨x, LinearMap.mem_ker.mpr hm⟩
    have hy : K.projectionOnto C hC x = y := K.projectionOnto_apply_left hC y
    change j (p.rangeRestrict (K.projectionOnto C hC x)) = 0 at hq
    rw [hy] at hq
    have hz : p.rangeRestrict y = 0 := hj (by simpa only [map_zero] using hq)
    exact congrArg Subtype.val hz

/-- The probe count describes identification on every nonempty observational fiber,
using the existing EC1 notion of point identification. -/
theorem exists_identifying_probes_iff (M : B →ₗ[ℝ] Y) (P : B →ₗ[ℝ] V) (n : ℕ) :
    (∃ Q : B →ₗ[ℝ] (Fin n → ℝ),
      ∀ x, IsPointIdentified Set.univ (M.prod Q) P ((M.prod Q) x)) ↔
      Module.finrank ℝ (P.comp M.ker.subtype).range ≤ n := by
  rw [← exists_linear_probes_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, fun x hm hq => ?_⟩
    have hk := (isPointIdentified_linear_iff (M.prod Q) P _ ⟨0, rfl⟩).mp (hQ 0)
    have hx : x ∈ (M.prod Q).ker := by
      apply LinearMap.mem_ker.mpr
      exact Prod.ext hm hq
    exact LinearMap.mem_ker.mp (hk hx)
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, fun x => (isPointIdentified_linear_iff (M.prod Q) P _ ⟨x, rfl⟩).mpr ?_⟩
    intro k hk
    have hz := LinearMap.mem_ker.mp hk
    exact LinearMap.mem_ker.mpr (hQ k (congrArg Prod.fst hz) (congrArg Prod.snd hz))

end Linear

section FiniteInterior

open Probability

variable {α Y : Type*} [Fintype α] [AddCommGroup Y] [Module ℝ Y]

/-- At a strictly positive finite law, a signed mass-zero direction that changes the
target but not the observation gives two actual compatible laws with distinct targets. -/
theorem exists_opposite_finDist_of_kernel_direction
    (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] ℝ)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i)
    (d : α → ℝ) (hd : ∑ i, d i = 0) (hM : M d = 0) (hP : P d ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ pPlus pMinus : FinDist α,
      pPlus.pmf = p.pmf + ε • d ∧ pMinus.pmf = p.pmf - ε • d ∧
      M pPlus.pmf = M p.pmf ∧ M pMinus.pmf = M p.pmf ∧ P pPlus.pmf ≠ P pMinus.pmf := by
  classical
  obtain ⟨i, _⟩ := p.exists_pmf_pos
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => p.pmf i / (|d i| + 1)) ⟨i, Finset.mem_univ i⟩
  let ε := p.pmf j / (|d j| + 1)
  have hε : 0 < ε := div_pos (hp j) (by positivity)
  have hb (i : α) : ε * |d i| ≤ p.pmf i := by
    have h := (le_div_iff₀ (show 0 < |d i| + 1 by positivity)).mp (hj i (Finset.mem_univ i))
    calc
      ε * |d i| ≤ ε * (|d i| + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
      _ ≤ p.pmf i := h
  have habs (i : α) : |ε * d i| ≤ p.pmf i := by
    rw [abs_mul, abs_of_pos hε]
    exact hb i
  let pPlus : FinDist α := ⟨p.pmf + ε • d, by
    intro i
    change 0 ≤ p.pmf i + ε * d i
    linarith [(abs_le.mp (habs i)).1], by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, hd, mul_zero, add_zero]⟩
  let pMinus : FinDist α := ⟨p.pmf - ε • d, by
    intro i
    change 0 ≤ p.pmf i - ε * d i
    linarith [(abs_le.mp (habs i)).2], by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one, hd, mul_zero, sub_zero]⟩
  refine ⟨ε, hε, pPlus, pMinus, rfl, rfl, ?_, ?_, ?_⟩
  · change M (p.pmf + ε • d) = M p.pmf
    rw [map_add, map_smul, hM, smul_zero, add_zero]
  · change M (p.pmf - ε • d) = M p.pmf
    rw [map_sub, map_smul, hM, smul_zero, sub_zero]
  · intro h
    change P (p.pmf + ε • d) = P (p.pmf - ε • d) at h
    rw [map_add, map_sub, map_smul] at h
    simp only [smul_eq_mul] at h
    exact (mul_ne_zero hε.ne' hP) (by linarith)

/-- At a positive law, identification in the probability simplex is equivalent to
vanishing of the target along all mass-zero observational kernel directions. -/
theorem isPointIdentified_finDist_iff (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] ℝ)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => P q.pmf) (M p.pmf) ↔
      ∀ d : α → ℝ, (∑ i, d i) = 0 → M d = 0 → P d = 0 := by
  constructor
  · intro hid d hd hM
    by_contra hP
    obtain ⟨_, _, pPlus, pMinus, _, _, hPlus, hMinus, hne⟩ :=
      exists_opposite_finDist_of_kernel_direction M P p hp d hd hM hP
    exact not_isPointIdentified_of_ne (Set.mem_univ pPlus) hPlus
      (Set.mem_univ pMinus) hMinus hne hid
  · intro h
    refine isPointIdentified_iff.mpr ⟨p, Set.mem_univ _, rfl, fun q _ hq => ?_⟩
    have hd : (∑ i, (q.pmf - p.pmf) i) = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, q.sum_one, p.sum_one, sub_self]
    have hM : M (q.pmf - p.pmf) = 0 := by rw [map_sub, hq, sub_self]
    exact sub_eq_zero.mp (by simpa only [map_sub] using h (q.pmf - p.pmf) hd hM)

end FiniteInterior

end MathEconLib.Identification
