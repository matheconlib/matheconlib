/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Matrix

/-!
# The Perron–Frobenius theorem for irreducible nonnegative matrices

Let `A` be a real square matrix that is irreducible in the sense of `Matrix.IsIrreducible`: its
entries are nonnegative and the directed graph of its positive entries is strongly connected.
The **Perron–Frobenius theorem** says that the spectral radius `ρ(A)` of `A` (as a complex
matrix) is positive, is an eigenvalue of `A`, and has right and left eigenvectors with positive
entries (the *Perron vectors*), and that these are unique up to scalar multiplication.

Mathlib defines irreducible and primitive matrices (`Mathlib.LinearAlgebra.Matrix.Irreducible`)
but does not have the theorem itself.

## Main statements

* `Matrix.IsIrreducible.exists_pos_vecMul_eq_smul`: an irreducible matrix has a positive left
  eigenvector (Collatz–Wielandt argument).
* `Matrix.norm_le_of_abs_le_of_pos_vecMul_eq_smul`: if `|A| ≤ B` entrywise and `y ᵀ B = r y ᵀ`
  with `y` positive, every complex eigenvalue `μ` of `A` has `‖μ‖ ≤ r`.
* `Matrix.IsIrreducible.eq_smul_of_mulVec_eq_smul`: geometric simplicity: if `A x = s x` with `x`
  positive, every complex solution of `A v = s v` is a multiple of `x`.
* `Matrix.IsIrreducible.perron_frobenius`: the Perron–Frobenius theorem.
* `Matrix.perron`: Perron's theorem for positive matrices.
* `Matrix.IsIrreducible.spectralRadius_le_of_abs_le`: monotonicity, `ρ(A) ≤ ρ(B)` when `|A| ≤ B`
  and `B` is irreducible.

## Implementation notes

Matrices are real, and spectral statements are about the complexification `A.map Complex.ofReal`, as
`spectrum ℂ (A.map Complex.ofReal)` and `spectralRadius ℂ (A.map Complex.ofReal)`.

`Matrix.IsIrreducible` asks for paths of positive length between all pairs of indices, as in
Seneta (2006). For `1 × 1` matrices this differs from the convention of Toda (2025), which only
asks for paths between distinct indices, so that `[0]` is irreducible there but not here. For
larger matrices the two agree.

The existence proof maximizes `r` over the pairs `(y, r)` with `r yᵀ ≤ yᵀ A` and `y` in the
compact image of the simplex under the positive matrix `C = ∑_{k ≤ m} Aᵏ` (Collatz–Wielandt),
and does not use the continuity of eigenvalues or the Gelfand formula.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 9.
* E. Seneta (2006), *Non-negative Matrices and Markov Chains*, Springer, Chapter 1.
* Brendan K. Beare and Alexis Akira Toda (2026), "Reducible Markov modulation, pole order, and
  tail behavior in random growth models", *Journal of Applied Probability*,
  [DOI: 10.1017/jpr.2026.10105](https://doi.org/10.1017/jpr.2026.10105); the Lean proofs at
  <https://github.com/alexisakira/reducible-lean> are the source of the existence argument.

## Tags

Perron–Frobenius, Perron root, Perron vector, nonnegative matrix, irreducible matrix,
spectral radius, Collatz–Wielandt
-/

@[expose] public section

open Set Finset

namespace Matrix

variable {n : Type*} [Fintype n]

/-! ### Nonnegative vectors and matrices -/

section Nonneg

private lemma vecMul_apply_nonneg {x : n → ℝ} {M : Matrix n n ℝ} (hx : ∀ i, 0 ≤ x i)
    (hM : ∀ i j, 0 ≤ M i j) (j : n) : 0 ≤ (x ᵥ* M) j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hM i j)

/-- A nonnegative nonzero vector times a positive matrix is positive. -/
private lemma vecMul_apply_pos {x : n → ℝ} {M : Matrix n n ℝ} (hx : ∀ i, 0 ≤ x i) (i₀ : n)
    (hi₀ : 0 < x i₀) (hM : ∀ i j, 0 < M i j) (j : n) : 0 < (x ᵥ* M) j :=
  Finset.sum_pos' (fun i _ => mul_nonneg (hx i) (hM i j).le)
    ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (hM i₀ j)⟩

private lemma continuous_vecMul (M : Matrix n n ℝ) : Continuous fun x : n → ℝ => x ᵥ* M :=
  continuous_pi fun j => by simp only [vecMul, dotProduct]; fun_prop

/-- The standard simplex `{x ≥ 0 : ∑ x = 1}`. -/
private def simplex (n : Type*) [Fintype n] : Set (n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private lemma isCompact_simplex : IsCompact (simplex n) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · have : simplex n = (⋂ i, {x : n → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
      ext x; simp [simplex]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro x hx i _
    exact ⟨hx.1 i, hx.2 ▸ Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)⟩

private lemma exists_pos_of_mem_simplex {x : n → ℝ} (hx : x ∈ simplex n) : ∃ i, 0 < x i := by
  by_contra h
  push Not at h
  have : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hx.1 i)
  rw [hx.2] at this
  exact one_ne_zero this

/-- Collatz–Wielandt bound: `r yᵀ ≤ yᵀ B` with `y` positive forces `r ≤ ∑ᵢⱼ Bᵢⱼ`. -/
private lemma le_sum_of_le_vecMul {B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j) {y : n → ℝ}
    (hy : ∀ i, 0 < y i) [Nonempty n] {r : ℝ} (h : ∀ j, r * y j ≤ (y ᵥ* B) j) :
    r ≤ ∑ i, ∑ j, B i j := by
  set s := ∑ i, y i with hs
  have hspos : 0 < s := Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
  have h1 : r * s ≤ ∑ j, (y ᵥ* B) j := by
    rw [hs, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => h j
  have h2 : ∑ j, (y ᵥ* B) j ≤ s * ∑ i, ∑ j, B i j := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ => (hy k).le) (Finset.mem_univ i))
      (Finset.sum_nonneg fun j _ => hB i j)
  nlinarith

end Nonneg

variable [DecidableEq n]

/-! ### Eigenvalues through eigenvectors -/

/-- `μ` is an eigenvalue of a complex matrix iff it has a nonzero right eigenvector. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul (M : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ v ≠ 0, M *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- `μ` is an eigenvalue of a complex matrix iff it has a nonzero left eigenvector. -/
theorem mem_spectrum_iff_exists_vecMul_eq_smul (M : Matrix n n ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ ∃ v ≠ 0, v ᵥ* M = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_vecMul_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]

/-- A real right eigenvalue of a real matrix is an eigenvalue of its complexification. -/
theorem ofReal_mem_spectrum_of_mulVec_eq_smul {A : Matrix n n ℝ} {x : n → ℝ} (hx : x ≠ 0)
    {r : ℝ} (h : A *ᵥ x = r • x) : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun i => (x i : ℂ), fun h0 => hx (funext fun i => by
    simpa using congrFun h0 i), funext fun i => ?_⟩
  have := congrFun h i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_apply] at this ⊢
  rw [← Complex.ofReal_mul, ← this, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- A real left eigenvalue of a real matrix is an eigenvalue of its complexification. -/
theorem ofReal_mem_spectrum_of_vecMul_eq_smul {A : Matrix n n ℝ} {y : n → ℝ} (hy : y ≠ 0)
    {r : ℝ} (h : y ᵥ* A = r • y) : (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [mem_spectrum_iff_exists_vecMul_eq_smul]
  refine ⟨fun i => (y i : ℂ), fun h0 => hy (funext fun i => by
    simpa using congrFun h0 i), funext fun j => ?_⟩
  have := congrFun h j
  simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, map_apply] at this ⊢
  rw [← Complex.ofReal_mul, ← this, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-! ### Irreducible matrices -/

namespace IsIrreducible

variable {A : Matrix n n ℝ}

/-- For an irreducible matrix, `∑_{k ≤ m} Aᵏ` is a positive matrix for some `m`. -/
theorem exists_sum_pow_pos (hA : A.IsIrreducible) :
    ∃ m : ℕ, ∀ i j, 0 < (∑ k ∈ Finset.range (m + 1), A ^ k) i j := by
  have h := (isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA
  choose k _ hk using h
  refine ⟨Finset.univ.sup fun p : n × n => k p.1 p.2, fun i j => ?_⟩
  rw [Matrix.sum_apply]
  have hmem : k i j ∈ Finset.range (Finset.univ.sup (fun p : n × n => k p.1 p.2) + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Finset.le_sup (f := fun p : n × n => k p.1 p.2) (Finset.mem_univ (i, j))
  exact (hk i j).trans_le
    (Finset.single_le_sum (fun l _ => pow_apply_nonneg hA.nonneg l i j) hmem)

omit [DecidableEq n] in
/-- **Collatz–Wielandt.** An irreducible matrix has a positive left eigenvector. -/
theorem exists_pos_vecMul_eq_smul [Nonempty n] (hA : A.IsIrreducible) :
    ∃ r : ℝ, ∃ y : n → ℝ, (∀ i, 0 < y i) ∧ y ᵥ* A = r • y := by
  classical
  have hB0 := hA.nonneg
  obtain ⟨m, hC⟩ := hA.exists_sum_pow_pos
  set C := ∑ k ∈ Finset.range (m + 1), A ^ k with hCdef
  have hCB : C * A = A * C := by
    rw [hCdef, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← pow_succ, pow_succ']
  set K := (fun x => x ᵥ* C) '' simplex n with hKdef
  have hK : IsCompact K := isCompact_simplex.image (continuous_vecMul C)
  have hKpos : ∀ y ∈ K, ∀ j, 0 < y j := by
    rintro y ⟨x, hx, rfl⟩ j
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_mem_simplex hx
    exact vecMul_apply_pos hx.1 i₀ hi₀ hC j
  set Mb := ∑ i, ∑ j, A i j + 1 with hMb
  have hMb0 : 0 ≤ Mb := by
    have : 0 ≤ ∑ i, ∑ j, A i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0 i j
    linarith
  set T : Set ((n → ℝ) × ℝ) := (Prod.fst ⁻¹' K) ∩ (Prod.snd ⁻¹' Icc 0 Mb) ∩
    ⋂ j, {p | p.2 * p.1 j ≤ (p.1 ᵥ* A) j} with hTdef
  have hTc : IsClosed T :=
    ((hK.isClosed.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)).inter
      (isClosed_iInter fun j => isClosed_le (by fun_prop)
        ((continuous_apply j).comp ((continuous_vecMul A).comp continuous_fst)))
  have hT : IsCompact T :=
    (hK.prod isCompact_Icc).of_isClosed_subset hTc fun p hp => ⟨hp.1.1, hp.1.2⟩
  obtain ⟨i₀⟩ := ‹Nonempty n›
  set x₀ : n → ℝ := fun _ => 1 / Fintype.card n with hx₀
  have hx₀s : x₀ ∈ simplex n := ⟨fun _ => by positivity, by
    simp only [hx₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp⟩
  have hne : T.Nonempty := ⟨(x₀ ᵥ* C, 0), ⟨⟨mem_image_of_mem _ hx₀s, ⟨le_rfl, hMb0⟩⟩,
    mem_iInter.2 fun j => by
      simp only [Set.mem_ofPred_eq, zero_mul]
      exact vecMul_apply_nonneg (fun i => (hKpos _ (mem_image_of_mem _ hx₀s) i).le) hB0 j⟩⟩
  obtain ⟨⟨y, r⟩, hpT, hmax⟩ := hT.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨⟨hyK, hr0, hrM⟩, hyr⟩ := hpT
  have hyr' : ∀ j, r * y j ≤ (y ᵥ* A) j := fun j => mem_iInter.1 hyr j
  have hypos := hKpos y hyK
  refine ⟨r, y, hypos, ?_⟩
  by_contra hne'
  set w := y ᵥ* A - r • y with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hyr' j]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < w j₀ := by
    by_contra h
    push Not at h
    exact hne' (funext fun j => by
      have := le_antisymm (h j) (hw0 j)
      simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at this
      simpa using this)
  obtain ⟨x, hx, rfl⟩ := hyK
  set z := (x ᵥ* C) ᵥ* C with hz
  have hzB : ∀ j, (z ᵥ* A) j - r * z j = (w ᵥ* C) j := fun j => by
    have : z ᵥ* A - r • z = w ᵥ* C := by
      rw [hz, hw, vecMul_vecMul, hCB, ← vecMul_vecMul, sub_vecMul, smul_vecMul]
    have := congrFun this j
    simpa using this
  have hzpos : ∀ j, 0 < z j := fun j =>
    vecMul_apply_pos (fun i => (hypos i).le) i₀ (hypos i₀) hC j
  have hgain : ∀ j, 0 < (z ᵥ* A) j - r * z j := fun j => by
    rw [hzB]; exact vecMul_apply_pos hw0 j₀ hj₀ hC j
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_min_image Finset.univ
    (fun j => ((z ᵥ* A) j - r * z j) / z j) Finset.univ_nonempty
  set δ := min 1 (((z ᵥ* A) j₁ - r * z j₁) / z j₁) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos (hgain j₁) (hzpos j₁))
  have hδz : ∀ j, (r + δ) * z j ≤ (z ᵥ* A) j := fun j => by
    have h1 : δ ≤ ((z ᵥ* A) j - r * z j) / z j :=
      (min_le_right _ _).trans (hj₁ j (Finset.mem_univ _))
    rw [le_div_iff₀ (hzpos j)] at h1
    linarith
  set s := ∑ i, (x ᵥ* C) i with hs
  have hspos : 0 < s := Finset.sum_pos (fun i _ => hypos i) Finset.univ_nonempty
  have hx' : s⁻¹ • (x ᵥ* C) ∈ simplex n := ⟨fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hspos.le) (hypos i).le,
    by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hspos.ne']⟩
  have hz'K : s⁻¹ • z ∈ K :=
    ⟨_, hx', by change (s⁻¹ • (x ᵥ* C)) ᵥ* C = s⁻¹ • z; rw [hz, smul_vecMul]⟩
  have hrle : r ≤ ∑ i, ∑ j, A i j := le_sum_of_le_vecMul hB0 hypos hyr'
  have hmem : (s⁻¹ • z, r + δ) ∈ T := by
    refine ⟨⟨hz'K, ⟨by linarith, ?_⟩⟩, mem_iInter.2 fun j => ?_⟩
    · rw [hMb]; linarith [min_le_left 1 (((z ᵥ* A) j₁ - r * z j₁) / z j₁)]
    · simp only [Set.mem_ofPred_eq, smul_vecMul, Pi.smul_apply, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (hδz j) (inv_nonneg.2 hspos.le)
      linarith
  have := isMaxOn_iff.1 hmax _ hmem
  simp only at this
  linarith

omit [DecidableEq n] in
/-- An irreducible matrix has a positive right eigenvector. -/
theorem exists_pos_mulVec_eq_smul [Nonempty n] (hA : A.IsIrreducible) :
    ∃ r : ℝ, ∃ x : n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = r • x := by
  classical
  obtain ⟨r, x, hx, h⟩ := hA.transpose.exists_pos_vecMul_eq_smul
  exact ⟨r, x, hx, by rwa [vecMul_transpose] at h⟩

end IsIrreducible

/-! ### Bounds on eigenvalues -/

/-- If `|A| ≤ B` entrywise and `B` has a positive left eigenvector `y` for `r`, every complex
eigenvalue `μ` of `A` has `‖μ‖ ≤ r`. -/
theorem norm_le_of_abs_le_of_pos_vecMul_eq_smul {A B : Matrix n n ℝ}
    (hAB : ∀ i j, |A i j| ≤ B i j) {y : n → ℝ} (hy : ∀ i, 0 < y i) {r : ℝ}
    (hr : y ᵥ* B = r • y) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) : ‖μ‖ ≤ r := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul _ μ).1 hμ
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have hrow : ∀ i, ‖μ‖ * ‖v i‖ ≤ ∑ k, B i k * ‖v k‖ := fun i => by
    have := congrFun hv i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← norm_mul, ← this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hAB i k) (norm_nonneg _)
  set S := ∑ i, y i * ‖v i‖ with hS
  have hSpos : 0 < S := Finset.sum_pos' (fun i _ => mul_nonneg (hy i).le (norm_nonneg _))
    ⟨i₀, Finset.mem_univ _, mul_pos (hy i₀) (norm_pos_iff.2 hi₀)⟩
  have h1 : ‖μ‖ * S ≤ r * S := by
    calc ‖μ‖ * S = ∑ i, y i * (‖μ‖ * ‖v i‖) := by rw [hS, Finset.mul_sum]; ring_nf
      _ ≤ ∑ i, y i * ∑ k, B i k * ‖v k‖ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hy i).le
      _ = ∑ k, (y ᵥ* B) k * ‖v k‖ := by
        simp only [vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ = r * S := by
        rw [hr, hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  exact le_of_mul_le_mul_right h1 hSpos

omit [DecidableEq n] in
/-- If `|A| ≤ B` entrywise and `B` has a positive left eigenvector for `r`, then
`ρ(A) ≤ r`. -/
theorem spectralRadius_le_of_abs_le_of_pos_vecMul_eq_smul {A B : Matrix n n ℝ}
    (hAB : ∀ i j, |A i j| ≤ B i j) {y : n → ℝ} (hy : ∀ i, 0 < y i) {r : ℝ}
    (hr : y ᵥ* B = r • y) : spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal r := by
  classical
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  have h := norm_le_of_abs_le_of_pos_vecMul_eq_smul hAB hy hr hμ
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal h

omit [DecidableEq n] in
/-- If a nonnegative matrix has a positive left eigenvector for `r`, then the eigenvalue of any
nonnegative nonzero right eigenvector is `r`. -/
theorem eq_of_pos_vecMul_eq_smul_of_nonneg_mulVec_eq_smul {A : Matrix n n ℝ}
    {y : n → ℝ} (hy : ∀ i, 0 < y i) {r : ℝ} (hr : y ᵥ* A = r • y)
    {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) {s : ℝ} (hs : A *ᵥ v = s • v) : s = r := by
  have hyv : 0 < y ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hy i).le (hv i))
      ⟨i₀, Finset.mem_univ _, mul_pos (hy i₀) (lt_of_le_of_ne (hv i₀) (Ne.symm hi₀))⟩
  have h : r * (y ⬝ᵥ v) = s * (y ⬝ᵥ v) := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hr, ← dotProduct_mulVec, hs, dotProduct_smul,
      smul_eq_mul]
  exact (mul_right_cancel₀ hyv.ne' h).symm

namespace IsIrreducible

variable {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- **Geometric simplicity (real vectors).** If `A` is irreducible and `A x = s x` with `x`
positive, every real solution of `A u = s u` is a multiple of `x`. -/
theorem eq_smul_of_mulVec_eq_smul_real [Nonempty n] (hA : A.IsIrreducible) {x : n → ℝ}
    (hx : ∀ i, 0 < x i) {s : ℝ} (hAx : A *ᵥ x = s • x) {u : n → ℝ} (hAu : A *ᵥ u = s • u) :
    ∃ t : ℝ, u = t • x := by
  classical
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => u i / x i)
    Finset.univ_nonempty
  set t := u k / x k with ht
  refine ⟨t, ?_⟩
  set w := u - t • x with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    have h1 : t ≤ u i / x i := hk i (Finset.mem_univ _)
    rw [le_div_iff₀ (hx i)] at h1
    simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hwk : w k = 0 := by
    simp only [hw, ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hx k).ne']
    ring
  have hAw : A *ᵥ w = s • w := by
    rw [hw, mulVec_sub, mulVec_smul, hAu, hAx, smul_sub, smul_comm]
  obtain ⟨m, hC⟩ := hA.exists_sum_pow_pos
  set C := ∑ j ∈ Finset.range (m + 1), A ^ j
  have hCw : C *ᵥ w = (∑ j ∈ Finset.range (m + 1), s ^ j) • w := by
    have hpow : ∀ j : ℕ, (A ^ j) *ᵥ w = s ^ j • w := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mulVec_mulVec, hAw, mulVec_smul, ih, smul_smul, ← pow_succ']
    simp only [C, sum_mulVec, hpow, Finset.sum_smul]
  have h0 : (C *ᵥ w) k = 0 := by rw [hCw, Pi.smul_apply, hwk, smul_zero]
  have hzero : ∀ i, w i = 0 := fun i => by
    by_contra hi
    have hpos : 0 < (C *ᵥ w) k := Finset.sum_pos' (fun j _ => mul_nonneg (hC k j).le (hw0 j))
      ⟨i, Finset.mem_univ _, mul_pos (hC k i) (lt_of_le_of_ne (hw0 i) (Ne.symm hi))⟩
    exact hpos.ne' h0
  funext i
  have := hzero i
  simp only [hw, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at this
  simpa using this

omit [DecidableEq n] in
/-- **Geometric simplicity.** If `A` is irreducible and `A x = s x` with `x` positive, every
complex solution of `A v = s v` is a multiple of `x`. -/
theorem eq_smul_of_mulVec_eq_smul [Nonempty n] (hA : A.IsIrreducible) {x : n → ℝ}
    (hx : ∀ i, 0 < x i) {s : ℝ} (hAx : A *ᵥ x = s • x) {v : n → ℂ}
    (hAv : A.map Complex.ofReal *ᵥ v = (s : ℂ) • v) : ∃ c : ℂ, v = c • fun i => (x i : ℂ) := by
  classical
  have hre : A *ᵥ (fun i => (v i).re) = s • fun i => (v i).re := funext fun i => by
    have := congrArg Complex.re (congrFun hAv i)
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
      Complex.re_ofReal_mul] at this
    simpa [mulVec, dotProduct] using this
  have him : A *ᵥ (fun i => (v i).im) = s • fun i => (v i).im := funext fun i => by
    have := congrArg Complex.im (congrFun hAv i)
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
      Complex.im_ofReal_mul] at this
    simpa [mulVec, dotProduct] using this
  obtain ⟨a, ha⟩ := hA.eq_smul_of_mulVec_eq_smul_real hx hAx hre
  obtain ⟨b, hb⟩ := hA.eq_smul_of_mulVec_eq_smul_real hx hAx him
  refine ⟨⟨a, b⟩, funext fun i => ?_⟩
  have h1 := congrFun ha i
  have h2 := congrFun hb i
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  apply Complex.ext <;> simp [h1, h2]

omit [DecidableEq n] in
/-- An irreducible matrix with a positive right eigenvector for `r` has `r > 0`. -/
theorem pos_of_pos_mulVec_eq_smul [Nonempty n] (hA : A.IsIrreducible) {x : n → ℝ}
    (hx : ∀ i, 0 < x i) {r : ℝ} (hr : A *ᵥ x = r • x) : 0 < r := by
  classical
  by_contra h
  push Not at h
  have hrow : ∀ i j, A i j = 0 := fun i j => by
    have hsum : ∑ l, A i l * x l = r * x i := by simpa [mulVec, dotProduct] using congrFun hr i
    have hle : ∑ l, A i l * x l ≤ 0 := hsum ▸ mul_nonpos_of_nonpos_of_nonneg h (hx i).le
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_nonneg (hA.nonneg i l)
      (hx l).le)).1 (le_antisymm hle (Finset.sum_nonneg fun l _ => mul_nonneg (hA.nonneg i l)
      (hx l).le)) j (Finset.mem_univ _)
    exact (mul_eq_zero.1 hterm).resolve_right (hx j).ne'
  obtain ⟨i⟩ := ‹Nonempty n›
  obtain ⟨k, hk, hki⟩ := (isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA i i
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, pow_succ', Matrix.mul_apply] at hki
  simp [hrow] at hki

omit [DecidableEq n] in
/-- **Geometric simplicity, left eigenvectors.** If `A` is irreducible and `yᵀ A = s yᵀ` with `y`
positive, every complex solution of `vᵀ A = s vᵀ` is a multiple of `y`. -/
theorem eq_smul_of_vecMul_eq_smul [Nonempty n] (hA : A.IsIrreducible) {y : n → ℝ}
    (hy : ∀ i, 0 < y i) {s : ℝ} (hyA : y ᵥ* A = s • y) {v : n → ℂ}
    (hvA : v ᵥ* A.map Complex.ofReal = (s : ℂ) • v) : ∃ c : ℂ, v = c • fun i => (y i : ℂ) := by
  classical
  refine hA.transpose.eq_smul_of_mulVec_eq_smul hy (by rwa [mulVec_transpose]) ?_
  rwa [transpose_map, mulVec_transpose]

/-- **Perron–Frobenius theorem** (Toda 2025, Chapter 9). If `A` is irreducible, its spectral
radius `r = ρ(A)` is positive and is an eigenvalue of `A`, with right and left eigenvectors `x`
and `y` whose entries are positive; every complex right (left) eigenvector for `r` is a multiple
of `x` (of `y`). -/
theorem perron_frobenius [Nonempty n] (hA : A.IsIrreducible) :
    ∃ r : ℝ, ∃ x y : n → ℝ, 0 < r ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      A *ᵥ x = r • x ∧ y ᵥ* A = r • y ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r ∧
      (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      (∀ v : n → ℂ, A.map Complex.ofReal *ᵥ v = (r : ℂ) • v →
        ∃ c : ℂ, v = c • fun i => (x i : ℂ)) ∧
      (∀ v : n → ℂ, v ᵥ* A.map Complex.ofReal = (r : ℂ) • v →
        ∃ c : ℂ, v = c • fun i => (y i : ℂ)) := by
  obtain ⟨r, y, hy, hyA⟩ := hA.exists_pos_vecMul_eq_smul
  obtain ⟨r', x, hx, hAx⟩ := hA.exists_pos_mulVec_eq_smul
  have hx0 : x ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty n›; exact (hx i).ne' (congrFun h i)
  have hrr : r' = r :=
    eq_of_pos_vecMul_eq_smul_of_nonneg_mulVec_eq_smul hy hyA (fun i => (hx i).le) hx0 hAx
  subst hrr
  have hmem := ofReal_mem_spectrum_of_mulVec_eq_smul hx0 hAx
  refine ⟨r', x, y, hA.pos_of_pos_mulVec_eq_smul hx hAx, hx, hy, hAx, hyA, ?_, hmem,
    fun v hv => hA.eq_smul_of_mulVec_eq_smul hx hAx hv,
    fun v hv => hA.eq_smul_of_vecMul_eq_smul hy hyA hv⟩
  refine le_antisymm (spectralRadius_le_of_abs_le_of_pos_vecMul_eq_smul
    (fun i j => (abs_of_nonneg (hA.nonneg i j)).le) hy hyA) ?_
  rw [spectralRadius_eq_of_unital]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) (r' : ℂ) hmem)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hA.pos_of_pos_mulVec_eq_smul hx hAx)]

omit [DecidableEq n] in
/-- If `A` is irreducible, the eigenvalue of any nonnegative nonzero eigenvector of `A` is the
spectral radius (Toda 2025, Chapter 9). -/
theorem ofReal_eq_spectralRadius_of_nonneg_mulVec_eq_smul [Nonempty n] (hA : A.IsIrreducible)
    {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) {s : ℝ} (hs : A *ᵥ v = s • v) :
    ENNReal.ofReal s = spectralRadius ℂ (A.map Complex.ofReal) := by
  classical
  obtain ⟨r, -, y, -, -, hy, -, hyA, hρ, -⟩ := hA.perron_frobenius
  rw [hρ, eq_of_pos_vecMul_eq_smul_of_nonneg_mulVec_eq_smul hy hyA hv hv0 hs]

omit [DecidableEq n] in
/-- **Monotonicity of the spectral radius.** If `|A| ≤ B` entrywise and `B` is irreducible, then
`ρ(A) ≤ ρ(B)` (Toda 2025, Chapter 9). -/
theorem spectralRadius_le_of_abs_le [Nonempty n] {B : Matrix n n ℝ} (hB : B.IsIrreducible)
    (hAB : ∀ i j, |A i j| ≤ B i j) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
  classical
  obtain ⟨r, -, y, -, -, hy, -, hyB, hρ, -⟩ := hB.perron_frobenius
  rw [hρ]
  exact spectralRadius_le_of_abs_le_of_pos_vecMul_eq_smul hAB hy hyB

end IsIrreducible

omit [Fintype n] [DecidableEq n] in
/-- A matrix with positive entries is irreducible. -/
theorem isIrreducible_of_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) : A.IsIrreducible :=
  letI := toQuiver A
  ⟨fun i j => (hA i j).le, fun i j => ⟨Quiver.Hom.toPath (PLift.up (hA i j)), by simp⟩⟩

/-- For at least two indices, a nonnegative matrix is irreducible iff every index reaches every
*other* index, the definition used by Toda (2025, Chapter 9). -/
theorem isIrreducible_iff_forall_ne_exists_pow_pos [Nontrivial n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    A.IsIrreducible ↔ ∀ i j, i ≠ j → ∃ k > 0, 0 < (A ^ k) i j := by
  rw [isIrreducible_iff_exists_pow_pos hA]
  refine ⟨fun h i j _ => h i j, fun h i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨l, hl⟩ := exists_ne i
    obtain ⟨a, ha, ha'⟩ := h i l hl.symm
    obtain ⟨b, hb, hb'⟩ := h l i hl
    refine ⟨a + b, by omega, ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact (mul_pos ha' hb').trans_le (Finset.single_le_sum (f := fun m => (A ^ a) i m *
      (A ^ b) m i) (fun m _ => mul_nonneg (pow_apply_nonneg hA a i m)
      (pow_apply_nonneg hA b m i)) (Finset.mem_univ l))
  · exact h i j hij

/-- **Perron's theorem** (Toda 2025, Chapter 9). A matrix with positive entries has
the conclusions of `Matrix.IsIrreducible.perron_frobenius`. -/
theorem perron [Nonempty n] {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, ∃ x y : n → ℝ, 0 < r ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      A *ᵥ x = r • x ∧ y ᵥ* A = r • y ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r ∧
      (r : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) ∧
      (∀ v : n → ℂ, A.map Complex.ofReal *ᵥ v = (r : ℂ) • v →
        ∃ c : ℂ, v = c • fun i => (x i : ℂ)) ∧
      (∀ v : n → ℂ, v ᵥ* A.map Complex.ofReal = (r : ℂ) • v →
        ∃ c : ℂ, v = c • fun i => (y i : ℂ)) :=
  (isIrreducible_of_pos hA).perron_frobenius

end Matrix
