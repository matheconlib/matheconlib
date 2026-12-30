/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Linear measurement completion controls

One scalar probe is necessary and sufficient for a missing coordinate.
An interior probability law permits two opposite perturbations, but a boundary
law with total mass zero on the unobserved pair does not. The EC4 arm table
also identifies the always-taker share without the sign-free kernel criterion.
-/

set_option linter.privateModule false

open MathEconLib.Identification MathEconLib.Probability
open scoped BigOperators

private noncomputable def observed : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ

private noncomputable def target : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

example : Module.finrank ℝ (target.comp observed.ker.subtype).range = 1 := by
  have h₁ : Module.finrank ℝ (target.comp observed.ker.subtype).range ≤ 1 :=
    (exists_linear_probes_iff observed target 1).mp
      ⟨LinearMap.pi (fun _ : Fin 1 => target), fun x _ hx => congrFun hx 0⟩
  have h₀ : ¬ Module.finrank ℝ (target.comp observed.ker.subtype).range ≤ 0 := by
    intro h
    obtain ⟨Q, hQ⟩ := (exists_linear_probes_iff observed target 0).mpr h
    have hz : Q (0, 1) = 0 := Subsingleton.elim _ _
    have hh := hQ (0, 1) (by simp [observed]) hz
    norm_num [target] at hh
  omega

private noncomputable def measured : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) + LinearMap.proj (2 : Fin 3)

private noncomputable def payoff : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (1 : Fin 3)

private noncomputable def direction : Fin 3 → ℝ := ![0, 1, -1]

private theorem direction_sum : (∑ i, direction i) = 0 := by
  norm_num [direction, Fin.sum_univ_succ]

private theorem direction_measured : measured direction = 0 := by
  norm_num [measured, direction]

private theorem direction_payoff : payoff direction ≠ 0 := by
  norm_num [payoff, direction]

example :
    ¬ IsPointIdentified Set.univ (fun q : FinDist (Fin 3) => measured q.pmf)
      (fun q => payoff q.pmf) (measured (FinDist.uniform (α := Fin 3)).pmf) := by
  rw [isPointIdentified_finDist_iff_of_pos measured payoff FinDist.uniform (by
    intro i
    norm_num [FinDist.uniform_pmf])]
  intro h
  exact direction_payoff (h direction direction_sum direction_measured)

-- At the point mass on cell 0, the same kernel direction is not feasible locally.
example :
    IsPointIdentified Set.univ (fun q : FinDist (Fin 3) => measured q.pmf)
      (fun q => payoff q.pmf) 0 ∧
      ∃ d : Fin 3 → ℝ, (∑ i, d i) = 0 ∧ measured d = 0 ∧ payoff d ≠ 0 := by
  constructor
  · refine isPointIdentified_iff.mpr ⟨FinDist.pure 0, Set.mem_univ _, ?_, ?_⟩
    · norm_num [measured, FinDist.pure_pmf]
    · intro q _ hq
      simp only [measured, LinearMap.add_apply, LinearMap.proj_apply] at hq
      have h : q.pmf 1 = 0 := by linarith [q.nonneg 1, q.nonneg 2]
      simpa [payoff, FinDist.pure_pmf] using h
  · exact ⟨direction, direction_sum, direction_measured, direction_payoff⟩

-- The new criterion certifies the same boundary fibre directly, without dropping the
-- nonnegativity requirements at null cells (the restriction stressed in review #2035).
example :
    IsPointIdentified Set.univ (fun q : FinDist (Fin 3) => measured q.pmf)
      (fun q => payoff q.pmf) (measured (FinDist.pure 0).pmf) := by
  apply (isPointIdentified_finDist_iff measured payoff (FinDist.pure 0)).mpr
  intro d _ h0 hM
  have h1 : 0 ≤ d 1 := h0 1 (by norm_num [FinDist.pure_pmf])
  have h2 : 0 ≤ d 2 := h0 2 (by norm_num [FinDist.pure_pmf])
  simp only [measured, LinearMap.add_apply, LinearMap.proj_apply] at hM
  simp only [payoff, LinearMap.proj_apply]
  linarith

/-! ### EC4 control-arm boundary (issue #914)

Encode the 16 response types by the four bits (D₀,D₁,Y₀,Y₁), in that order.
Rows are the observed (D,Y) frequencies in the two assignment arms. The base
law has half never-takers with both outcomes zero (type 0) and half compliers
with Y₀=0,Y₁=1 (type 5). This is the opening arm table in #914. -/

private noncomputable def responseProj (i : Fin 16) : (Fin 16 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj i

private noncomputable def responseRows : Fin 8 → (Fin 16 → ℝ) →ₗ[ℝ] ℝ :=
  ![responseProj 0 + responseProj 1 + responseProj 4 + responseProj 5,
    responseProj 2 + responseProj 3 + responseProj 6 + responseProj 7,
    responseProj 8 + responseProj 10 + responseProj 12 + responseProj 14,
    responseProj 9 + responseProj 11 + responseProj 13 + responseProj 15,
    responseProj 0 + responseProj 1 + responseProj 8 + responseProj 9,
    responseProj 2 + responseProj 3 + responseProj 10 + responseProj 11,
    responseProj 4 + responseProj 6 + responseProj 12 + responseProj 14,
    responseProj 5 + responseProj 7 + responseProj 13 + responseProj 15]

private noncomputable def responseObs : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
  LinearMap.pi responseRows

private noncomputable def alwaysShare : (Fin 16 → ℝ) →ₗ[ℝ] ℝ :=
  responseProj 12 + responseProj 13 + responseProj 14 + responseProj 15

private noncomputable def armLaw : FinDist (Fin 16) :=
  FinDist.mixture ⟨1 / 2, by constructor <;> norm_num⟩ (FinDist.pure 0) (FinDist.pure 5)

private noncomputable def swapDirection : Fin 16 → ℝ :=
  ![1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0]

-- Full arm table: control all (D,Y)=(0,0), encouraged half (0,0), half (1,1).
example : responseObs armLaw.pmf = ![1, 0, 0, 0, 1 / 2, 0, 0, 1 / 2] := by
  funext j
  fin_cases j <;> norm_num [responseObs, responseRows, responseProj, armLaw,
    FinDist.mixture_pmf, FinDist.pure_pmf, LinearMap.pi_apply, LinearMap.add_apply]

-- The always-taker share is identified by the null-cell criterion.
example :
    IsPointIdentified Set.univ (fun q : FinDist (Fin 16) => responseObs q.pmf)
      (fun q => alwaysShare q.pmf) (responseObs armLaw.pmf) := by
  apply (isPointIdentified_finDist_iff responseObs alwaysShare armLaw).mpr
  intro d _ h0 hM
  have h8 : 0 ≤ d 8 := h0 8 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have h9 : 0 ≤ d 9 := h0 9 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have h10 : 0 ≤ d 10 := h0 10 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have h11 : 0 ≤ d 11 := h0 11 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have h12 : 0 ≤ d 12 := h0 12 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have h13 : 0 ≤ d 13 := h0 13 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have h14 : 0 ≤ d 14 := h0 14 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have h15 : 0 ≤ d 15 := h0 15 (by norm_num [armLaw, FinDist.mixture_pmf, FinDist.pure_pmf])
  have ha := congrFun hM (2 : Fin 8)
  have hb := congrFun hM (3 : Fin 8)
  norm_num [responseObs, responseRows, responseProj, LinearMap.pi_apply,
    LinearMap.add_apply] at ha hb
  simp [alwaysShare, responseProj, LinearMap.add_apply]
  linarith

-- The sign-free kernel criterion fails for the same data: swap never/always for
-- complier/defier with outcomes zero. This direction is not feasible at armLaw.
example : (∑ i, swapDirection i) = 0 ∧ responseObs swapDirection = 0 ∧
    alwaysShare swapDirection ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [swapDirection, Fin.sum_univ_succ]
  · funext j
    fin_cases j <;> norm_num [responseObs, responseRows, responseProj, swapDirection,
      LinearMap.pi_apply, LinearMap.add_apply]
  · norm_num [alwaysShare, responseProj, swapDirection, LinearMap.add_apply]

-- All eight public endpoints are pinned through the MathEconLib umbrella.
section PublicPins

variable {K B Y V : Type*} [Field K] [AddCommGroup B] [Module K B]
  [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]

example (M : B →ₗ[K] Y) (P : B →ₗ[K] V)
    [Module.Finite K (P.comp M.ker.subtype).range] {n : ℕ}
    (h : Module.finrank K (P.comp M.ker.subtype).range ≤ n) :
    ∃ J : V →ₗ[K] (Fin n → K), ∀ x, M x = 0 → J (P x) = 0 → P x = 0 :=
  exists_target_probes M P h

example (M : B →ₗ[K] Y) (P : B →ₗ[K] V)
    [Module.Finite K (P.comp M.ker.subtype).range] (n : ℕ) :
    (∃ Q : B →ₗ[K] (Fin n → K), ∀ x, M x = 0 → Q x = 0 → P x = 0) ↔
      Module.finrank K (P.comp M.ker.subtype).range ≤ n :=
  exists_linear_probes_iff M P n

example (M : B →ₗ[K] Y) (P : B →ₗ[K] V)
    [Module.Finite K (P.comp M.ker.subtype).range] (n : ℕ) :
    (∃ Q : B →ₗ[K] (Fin n → K),
      ∀ x, IsPointIdentified Set.univ (M.prod Q) P ((M.prod Q) x)) ↔
      Module.finrank K (P.comp M.ker.subtype).range ≤ n :=
  exists_identifying_probes_iff M P n

end PublicPins

section FinitePins

variable {α Y V : Type*} [Fintype α] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup V] [Module ℝ V]

example (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i)
    (d : α → ℝ) (hd : ∑ i, d i = 0) (hM : M d = 0) (hP : P d ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ pPlus pMinus : FinDist α,
      pPlus.pmf = p.pmf + ε • d ∧ pMinus.pmf = p.pmf - ε • d ∧
      M pPlus.pmf = M p.pmf ∧ M pMinus.pmf = M p.pmf ∧ P pPlus.pmf ≠ P pMinus.pmf :=
  exists_opposite_finDist_of_kernel_direction M P p hp d hd hM hP

example (p : FinDist α) (d : α → ℝ) (hd : ∑ i, d i = 0)
    (h0 : ∀ i, p.pmf i = 0 → 0 ≤ d i) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ q : FinDist α, q.pmf = p.pmf + ε • d :=
  exists_finDist_add_smul p d hd h0

example (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => P q.pmf) (M p.pmf) ↔
      ∀ d : α → ℝ, ∑ i, d i = 0 → (∀ i, p.pmf i = 0 → 0 ≤ d i) → M d = 0 → P d = 0 :=
  isPointIdentified_finDist_iff M P p

example (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i) :
    IsPointIdentified Set.univ (fun q : FinDist α => M q.pmf)
      (fun q => P q.pmf) (M p.pmf) ↔
      ∀ d : α → ℝ, (∑ i, d i) = 0 → M d = 0 → P d = 0 :=
  isPointIdentified_finDist_iff_of_pos M P p hp

example (M : (α → ℝ) →ₗ[ℝ] Y) (P : (α → ℝ) →ₗ[ℝ] V)
    (p : FinDist α) (hp : ∀ i, 0 < p.pmf i) (n : ℕ) :
    (∃ Q : (α → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      IsPointIdentified Set.univ (fun q : FinDist α => (M.prod Q) q.pmf)
        (fun q => P q.pmf) ((M.prod Q) p.pmf)) ↔
      Module.finrank ℝ (P.comp (M.prod (∑ i, LinearMap.proj i)).ker.subtype).range ≤ n :=
  exists_identifying_probes_finDist_iff M P p hp n

end FinitePins
