/-
Copyright (c) 2026 Sven Hardy Benson, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Tetsuya Kaji
-/
module

public import MathEconLib.Econometrics.Identification.Linear
public import MathEconLib.Probability.FinDist.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Minimum additional linear measurements for identification

The dimension of the target image of the observation kernel gives the exact number
of additional arbitrary scalar linear measurements needed to identify the target on
unrestricted fibers over any field. Only this image must be finite-dimensional, and
attaining probes can be linear functions of the target itself. This count is merely
a lower bound for restricted hardware or a given menu of instruments: for example,
the target x₁ + x₂ needs one arbitrary probe but two separate coordinate readings.

For finite probability laws, total mass is already known. At a strictly positive
law the exact probe count includes mass as an original observation. At boundary laws
nonnegativity may reduce the count further: a mass-zero direction is feasible for
a small positive step exactly when it is nonnegative on every null cell. The exact
criterion applies to arbitrary real vector-valued linear targets at every law.

This extends the native EC1 kernel criterion without a new model carrier. The
finite-image, target-factorized, and boundary-law generalizations are contributed
by Tetsuya Kaji in his approved review of MathEconLib #2035 at 46825d5, with permission
to adapt the supplied Lean code freely. The source incorporates AI-assisted work.
-/

public section

open scoped BigOperators

namespace MathEconLib.Identification

section Linear

variable {K B Y V : Type*} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]

/-- Enough probes can always be chosen as linear functions of the target itself. -/
theorem exists_target_probes (M : B →ₗ[K] Y) (P : B →ₗ[K] V)
    [Module.Finite K (P.comp M.ker.subtype).range] {n : ℕ}
    (h : Module.finrank K (P.comp M.ker.subtype).range ≤ n) :
    ∃ J : V →ₗ[K] (Fin n → K), ∀ x, M x = 0 → J (P x) = 0 → P x = 0 := by
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp
    (h.trans_eq (Module.finrank_fin_fun K).symm)
  obtain ⟨J, hJ⟩ := j.exists_extend
  refine ⟨J, fun x hm hq => ?_⟩
  let y : (P.comp M.ker.subtype).range := ⟨P x, ⟨x, LinearMap.mem_ker.mpr hm⟩, rfl⟩
  have hy : j y = 0 := (LinearMap.congr_fun hJ y).symm.trans hq
  exact congrArg Subtype.val (hj (hy.trans (map_zero j).symm))

/-- A target can be identified by adding `n` scalar probes exactly when its image on
the original measurement kernel has dimension at most `n`. The coefficient space may be
infinite-dimensional. -/
theorem exists_linear_probes_iff (M : B →ₗ[K] Y) (P : B →ₗ[K] V)
    [Module.Finite K (P.comp M.ker.subtype).range] (n : ℕ) :
    (∃ Q : B →ₗ[K] (Fin n → K), ∀ x, M x = 0 → Q x = 0 → P x = 0) ↔
      Module.finrank K (P.comp M.ker.subtype).range ≤ n := by
  constructor
  · rintro ⟨Q, hQ⟩
    let p := P.comp M.ker.subtype
    let q := Q.comp M.ker.subtype
    have hk : q.rangeRestrict.ker ≤ p.rangeRestrict.ker := by
      simp only [LinearMap.ker_rangeRestrict]
      exact fun x hx => hQ x x.property hx
    obtain ⟨f, hf⟩ : ∃ f : q.range →ₗ[K] p.range, f ∘ₗ q.rangeRestrict = p.rangeRestrict :=
      ⟨q.rangeRestrict.liftOfSurjective q.surjective_rangeRestrict ⟨_, hk⟩,
        LinearMap.ext fun x => LinearMap.equivOfSurjective_apply q.surjective_rangeRestrict hk⟩
    have hs : Function.Surjective f := by
      refine Function.Surjective.of_comp (g := q.rangeRestrict) ?_
      rw [← LinearMap.coe_comp, hf]
      exact p.surjective_rangeRestrict
    exact (LinearMap.finrank_le_finrank_of_surjective hs).trans
      ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K))
  · intro h
    obtain ⟨J, hJ⟩ := exists_target_probes M P h
    exact ⟨J.comp P, hJ⟩

/-- The probe count describes identification on every nonempty observational fiber,
using the existing EC1 notion of point identification. -/
theorem exists_identifying_probes_iff (M : B →ₗ[K] Y) (P : B →ₗ[K] V)
    [Module.Finite K (P.comp M.ker.subtype).range] (n : ℕ) :
    (∃ Q : B →ₗ[K] (Fin n → K),
      ∀ x, IsPointIdentified Set.univ (M.prod Q) P ((M.prod Q) x)) ↔
      Module.finrank K (P.comp M.ker.subtype).range ≤ n := by
  rw [← exists_linear_probes_iff]
  refine exists_congr fun Q => ?_
  have key (x : B) := isPointIdentified_linear_iff (M.prod Q) P _ ⟨x, rfl⟩
  constructor
  · exact fun hQ x hm hq => (key 0).mp (hQ 0) (Prod.ext hm hq)
  · exact fun hQ x => (key x).mpr fun k hk =>
      hQ k (congrArg Prod.fst hk) (congrArg Prod.snd hk)

end Linear

section FiniteLaw

open Probability

variable {α Y V : Type*} [Fintype α] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup V] [Module ℝ V]

/-- One step size keeps a direction within the probability of every cell with positive mass. -/
private theorem exists_pos_abs_mul_le (p : FinDist α) (d : α → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < p.pmf i → |ε * d i| ≤ p.pmf i := by
  classical
  obtain ⟨i, _⟩ := p.exists_pmf_pos
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => if 0 < p.pmf i then p.pmf i / (|d i| + 1) else 1) ⟨i, Finset.mem_univ i⟩
  have hε : 0 < if 0 < p.pmf j then p.pmf j / (|d j| + 1) else 1 := by
    split_ifs with h <;> positivity
  refine ⟨_, hε, fun i hi => ?_⟩
  have h := hj i (Finset.mem_univ i)
  simp only [ite_eq_left hi] at h
  rw [abs_mul, abs_of_pos hε]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le).trans
    ((le_div_iff₀ (by positivity)).mp h)

/-- At a strictly positive finite law, a signed mass-zero direction that changes the
target but not the observation gives two actual compatible laws with distinct targets. -/
theorem exists_opposite_finDist_of_kernel_direction
    (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i)
    (d : α → ℝ) (hd : ∑ i, d i = 0) (hM : M d = 0) (hP : P d ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ pPlus pMinus : FinDist α,
      pPlus.pmf = p.pmf + ε • d ∧ pMinus.pmf = p.pmf - ε • d ∧
      M pPlus.pmf = M p.pmf ∧ M pMinus.pmf = M p.pmf ∧ P pPlus.pmf ≠ P pMinus.pmf := by
  obtain ⟨ε, hε, hstep⟩ := exists_pos_abs_mul_le p d
  have habs (i : α) : |ε * d i| ≤ p.pmf i := hstep i (hp i)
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
    rw [map_add, map_sub, map_smul, sub_eq_add_neg, add_right_inj, eq_neg_iff_add_eq_zero,
      ← two_smul ℝ, smul_smul] at h
    exact smul_ne_zero (mul_ne_zero two_ne_zero hε.ne') hP h

/-- A mass-zero direction that is nonnegative on the null cells is feasible for a small step. -/
theorem exists_finDist_add_smul (p : FinDist α) (d : α → ℝ) (hd : ∑ i, d i = 0)
    (h0 : ∀ i, p.pmf i = 0 → 0 ≤ d i) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ q : FinDist α, q.pmf = p.pmf + ε • d := by
  obtain ⟨ε, hε, hstep⟩ := exists_pos_abs_mul_le p d
  refine ⟨ε, hε, ⟨p.pmf + ε • d, fun i => ?_, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hd]⟩, rfl⟩
  change 0 ≤ p.pmf i + ε * d i
  rcases (p.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, zero_add]
    exact mul_nonneg hε.le (h0 i hi.symm)
  · linarith [(abs_le.mp (hstep i hi)).1]

/-- Exact criterion at every finite law, including the boundary, for any linear target. -/
theorem isPointIdentified_finDist_iff (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => P q.pmf) (M p.pmf) ↔
      ∀ d : α → ℝ, ∑ i, d i = 0 → (∀ i, p.pmf i = 0 → 0 ≤ d i) → M d = 0 → P d = 0 := by
  constructor
  · intro hid d hd h0 hM
    by_contra hP
    obtain ⟨ε, hε, q, hq⟩ := exists_finDist_add_smul p d hd h0
    refine not_isPointIdentified_of_ne (Set.mem_univ q) (by simp [hq, hM])
      (Set.mem_univ p) rfl ?_ hid
    simp [hq, hε.ne', hP]
  · intro h
    refine isPointIdentified_iff.mpr ⟨p, Set.mem_univ _, rfl, fun q _ hq => ?_⟩
    refine sub_eq_zero.mp ((map_sub P _ _).symm.trans (h (q.pmf - p.pmf) ?_ ?_ ?_))
    · simp
    · intro i hi
      rw [Pi.sub_apply, hi, sub_zero]; exact q.nonneg i
    · rw [map_sub, hq, sub_self]

/-- At a positive law, identification in the probability simplex is equivalent to
vanishing of the target along all mass-zero observational kernel directions. -/
theorem isPointIdentified_finDist_iff_of_pos (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => P q.pmf) (M p.pmf) ↔
      ∀ d : α → ℝ, ∑ i, d i = 0 → M d = 0 → P d = 0 := by
  rw [isPointIdentified_finDist_iff]
  exact forall₂_congr fun d _ => ⟨fun h => h fun i hi => absurd hi (hp i).ne', fun h _ => h⟩

/-- Inside the simplex the total mass is already known, so it counts as an observation. -/
theorem exists_identifying_probes_finDist_iff (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i) (n : ℕ) :
    (∃ Q : (α → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      IsPointIdentified Set.univ (fun q : FinDist α => (M.prod Q) q.pmf)
        (fun q => P q.pmf) ((M.prod Q) p.pmf)) ↔
      Module.finrank ℝ (P.comp (M.prod (∑ i, LinearMap.proj i)).ker.subtype).range ≤ n := by
  rw [← exists_linear_probes_iff]
  refine exists_congr fun Q => ?_
  rw [isPointIdentified_finDist_iff_of_pos _ _ _ hp]
  constructor
  · intro h x hx hq
    have hx' := Prod.ext_iff.mp hx
    exact h x (by simpa using hx'.2) (Prod.ext hx'.1 hq)
  · intro h d hd hM
    have hM' := Prod.ext_iff.mp hM
    exact h d (Prod.ext hM'.1 (by simpa using hd)) hM'.2

end FiniteLaw

end MathEconLib.Identification
