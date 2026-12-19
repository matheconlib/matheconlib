/-
Copyright (c) 2026 Alexis Akira Toda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexis Akira Toda
-/
module

public import MathEconLib.Optimization.LinearConstraints
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Function

/-!
# Nonlinear programming: KKT theorem and constraint qualifications

KKT conditions are necessary at a local solution of a program with differentiable constraints
once a constraint qualification holds. This file follows EME Chapter 12.

The tangent cone of the feasible set at `x` is Mathlib's positive tangent cone
`posTangentConeAt P.feasible x`, the set of limits of `cₙ (xₙ - x)` with `cₙ ≥ 0` and feasible
`xₙ → x`. The linearizing cone `P.linearizingCone x` replaces each binding constraint by its
derivative. The tangent cone always lies in the linearizing cone. A constraint qualification is an
assumption that makes the two close enough for Farkas' lemma to apply.

We use the sign convention of `ConstrainedProgram`: maximize `f` subject to `0 ≤ gᵢ` and `hⱼ = 0`.
EME minimizes subject to `gᵢ ≤ 0`; the two are the same after changing the signs of `f` and `gᵢ`.

## Main definitions

* `ConstrainedProgram.linearizingCone`: directions `y` with `0 ≤ gᵢ'(x) y` for binding `i` and
  `hⱼ'(x) y = 0`.
* `ConstrainedProgram.GuignardCQ`: the linearizing cone lies in the closed convex hull of the
  tangent cone.
* `ConstrainedProgram.AbadieCQ`: the linearizing cone lies in the tangent cone.
* `ConstrainedProgram.MangasarianFromovitzCQ`: the `hⱼ'(x)` are linearly independent and some
  direction keeps `h` at zero to first order while strictly increasing every binding `gᵢ`.
* `ConstrainedProgram.LinearIndependenceCQ`: the derivatives of the binding constraints are
  linearly independent.
* `ConstrainedProgram.SlaterCQ`: concave `gᵢ`, affine `hⱼ` with independent linear parts, and a
  feasible point where every `gᵢ` is strictly positive.

## Main statements

* `ConstrainedProgram.IsLocalSolution.fderiv_nonpos_of_mem_posTangentConeAt`: first-order condition
  (EME Theorem 12.2).
* `ConstrainedProgram.posTangentConeAt_subset_linearizingCone`: EME Proposition 12.3.
* `ConstrainedProgram.IsLocalSolution.exists_isKKTPoint_of_guignardCQ`: **KKT theorem**
  (EME Theorem 12.4).
* `ConstrainedProgram.abadieCQ_of_mangasarianFromovitzCQ`: MFCQ implies Abadie, by the implicit
  function theorem (EME Theorem 12.5).
* `ConstrainedProgram.mangasarianFromovitzCQ_of_linearIndependenceCQ` and
  `ConstrainedProgram.mangasarianFromovitzCQ_of_slaterCQ`: LICQ and Slater imply MFCQ
  (EME Theorem 12.5).
* `ConstrainedProgram.abadieCQ_of_hasAffineConstraints`: affine constraints satisfy Abadie
  (EME Proposition 12.6).
* `ConstrainedProgram.IsLocalSolution.exists_isKKTPoint_of_mangasarianFromovitzCQ`,
  `…_of_linearIndependenceCQ`, `…_of_slaterCQ`: KKT under each qualification.

## Implementation notes

EME proves MFCQ ⇒ Abadie by splitting the variables as `x = (x₁, x₂)` so that `∂h/∂x₂` is
invertible and solving `h(x₁, x₂) = 0` for `x₂`. Mathlib's implicit function theorem
`HasStrictFDerivAt.implicitFunction` is coordinate-free: it parametrizes the zero set of `h` near
`x` by the kernel of `h'(x)`. The feasible curve with velocity `y` is the image of the segment
`t ↦ t • y` in that kernel. The rest of the argument is EME's.

EME proves LICQ ⇒ MFCQ by separating `{z | z_g ≪ 0, z_h = 0}` from the range of the Jacobian, which
forces a nonzero `a` with `aᵀ M = 0`. Here the same nonzero `a` comes from separating the range of
the Jacobian, a proper subspace, from the whole space (`Submodule.exists_le_ker_of_lt_top`). This
shows that independent derivatives can take any values (`exists_apply_eq_of_linearIndependent`),
which gives MFCQ directly and also gives the surjectivity that the implicit function theorem needs.

## References

* Alexis Akira Toda (2025), *Essential Mathematics for Economics*, CRC Press,
  [DOI: 10.1201/9781032698953](https://doi.org/10.1201/9781032698953), Chapter 12.
* Roadmap item MM3 of [MathEconLib #869](https://github.com/matheconlib/matheconlib/issues/869).
-/

@[expose] public section

namespace MathEconLib.Optimization

open Filter Topology Set

section Independence

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite ι]

/-- **Linearly independent functionals take any values.** If finitely many continuous linear
functionals `φ k` are linearly independent, then for every target `v` some `y` has `φ k y = v k`
for all `k`. Otherwise a nonzero functional on `ι → ℝ` vanishes on the range of `y ↦ (φ k y)ₖ`,
and its coordinates give a nontrivial vanishing combination of the `φ k`. -/
theorem exists_apply_eq_of_linearIndependent {φ : ι → StrongDual ℝ X}
    (hφ : LinearIndependent ℝ φ) (v : ι → ℝ) : ∃ y, ∀ k, φ k y = v k := by
  classical
  cases nonempty_fintype ι
  let M : X →ₗ[ℝ] ι → ℝ := LinearMap.pi fun k ↦ (φ k : X →ₗ[ℝ] ℝ)
  suffices hM : LinearMap.range M = ⊤ by
    obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 hM v
    exact ⟨y, fun k ↦ congr_fun hy k⟩
  by_contra hne
  obtain ⟨Λ, hΛ0, hΛ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  -- Coordinates of `Λ`: `Λ v = ∑ k, c k * v k`.
  set c : ι → ℝ := fun k ↦ Λ (Pi.single k 1)
  have hΛv : ∀ w : ι → ℝ, Λ w = ∑ k, c k * w k := fun w ↦ by
    conv_lhs => rw [← Finset.univ_sum_single w]
    simp only [map_sum, c]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : Pi.single k (w k) = w k • (Pi.single k (1 : ℝ) : ι → ℝ) := by
      ext m
      by_cases hm : m = k
      · subst hm; simp
      · simp [hm]
    rw [hk, map_smul, smul_eq_mul, mul_comm]
  have hsum : ∑ k, c k • φ k = 0 := by
    ext y
    have := LinearMap.range_le_ker_iff.1 hΛ
    have hy := LinearMap.congr_fun this y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hΛv, M, LinearMap.pi_apply,
      ContinuousLinearMap.coe_coe] at hy
    simpa using hy
  have hc : c = 0 := funext fun k ↦ Fintype.linearIndependent_iff.1 hφ c hsum k
  exact hΛ0 (LinearMap.ext fun w ↦ by simp [hΛv, hc])

end Independence

section TangentCone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The tangent cone is closed (EME Lemma 12.1). -/
theorem isClosed_posTangentConeAt (s : Set X) (x : X) : IsClosed (posTangentConeAt s x) := by
  change IsClosed (tangentConeAt NNReal s x)
  rw [tangentConeAt_eq_biInter_closure]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

/-- The velocity of a curve that starts at `x` and stays in `s` for small positive times lies in
the tangent cone of `s` at `x`. -/
theorem mem_posTangentConeAt_of_hasDerivAt {s : Set X} {c : ℝ → X} {y : X}
    (hc : HasDerivAt c y 0) (hs : ∀ᶠ t in 𝓝[>] 0, c t ∈ s) : y ∈ posTangentConeAt s (c 0) := by
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t ↦ t⁻¹.toNNReal) (fun t ↦ c t - c 0)
    ?_ ?_ ?_
  · have h := (hc.continuousAt.tendsto.sub_const (c 0)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  · exact hs.mono fun t ht ↦ by simpa using ht
  · refine hc.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 ht.le), zero_add]

end TangentCone

section Concave

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A concave function lies below its tangent line: `g z - g x ≤ g'(x) (z - x)`. -/
theorem sub_le_fderiv_of_concaveOn {g : X → ℝ} (hg : ConcaveOn ℝ univ g) {x : X}
    (hd : DifferentiableAt ℝ g x) (z : X) : g z - g x ≤ fderiv ℝ g x (z - x) := by
  -- The slope of `t ↦ g (x + t • (z - x))` on `(0, 1]` is at least `g z - g x`.
  have hline : HasDerivAt (fun t : ℝ ↦ g (x + t • (z - x))) (fderiv ℝ g x (z - x)) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
      simpa using (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (z - x)).const_add x
    have hd' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (z - x)) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 hl
  refine ge_of_tendsto hline.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht0, ht1⟩
  have hconc := hg.2 (mem_univ x) (mem_univ z) (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
  have hpt : (1 - t) • x + t • z = x + t • (z - x) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconc
  simp only [zero_add, smul_eq_mul]
  rw [le_inv_mul_iff₀ ht0]
  have : g x = g (x + (0 : ℝ) • (z - x)) := by simp
  rw [← this]
  nlinarith

end Concave

namespace ConstrainedProgram

variable {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : ConstrainedProgram X I J}

/-- **First-order necessary condition** (EME Theorem 12.2, for maximization). At a local solution,
the derivative of the objective is nonpositive on the tangent cone of the feasible set. -/
theorem IsLocalSolution.fderiv_nonpos_of_mem_posTangentConeAt {x : X} (hx : P.IsLocalSolution x)
    {f' : StrongDual ℝ X} (hf : HasFDerivAt P.objective f' x) {y : X}
    (hy : y ∈ posTangentConeAt P.feasible x) : f' y ≤ 0 :=
  hx.2.hasFDerivWithinAt_nonpos hf.hasFDerivWithinAt hy

variable (P) in
/-- The linearizing cone (EME (12.4)): directions that keep every binding inequality constraint
nonnegative and every equality constraint at zero to first order. -/
def linearizingCone (x : X) : Set X :=
  {y | (∀ i ∈ P.active x, 0 ≤ fderiv ℝ (P.ineq i) x y) ∧ ∀ j, fderiv ℝ (P.eq j) x y = 0}

theorem convex_linearizingCone (x : X) : Convex ℝ (P.linearizingCone x) := by
  intro y hy z hz a b ha hb _
  refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hy.1 i hi)) (mul_nonneg hb (hz.1 i hi))
  · simp [hy.2 j, hz.2 j]

theorem isClosed_linearizingCone (x : X) : IsClosed (P.linearizingCone x) := by
  have : P.linearizingCone x = (⋂ i ∈ P.active x, {y | 0 ≤ fderiv ℝ (P.ineq i) x y}) ∩
      ⋂ j, {y | fderiv ℝ (P.eq j) x y = 0} := by
    ext y
    simp [linearizingCone]
  rw [this]
  exact (isClosed_biInter fun i _ ↦ isClosed_le continuous_const
    (fderiv ℝ (P.ineq i) x).continuous).inter
    (isClosed_iInter fun j ↦ isClosed_eq (fderiv ℝ (P.eq j) x).continuous continuous_const)

/-- **The tangent cone lies in the linearizing cone** (EME Proposition 12.3). A binding
inequality constraint `gᵢ` is minimized over the feasible set at `x` (it is `0` there and `≥ 0`
everywhere), and an equality constraint is both minimized and maximized; Fermat's theorem on the
tangent cone gives the sign of the derivatives. -/
theorem posTangentConeAt_subset_linearizingCone {x : X} (hx : x ∈ P.feasible)
    (hg : ∀ i ∈ P.active x, DifferentiableAt ℝ (P.ineq i) x)
    (hh : ∀ j, DifferentiableAt ℝ (P.eq j) x) :
    posTangentConeAt P.feasible x ⊆ P.linearizingCone x := by
  intro y hy
  refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
  · have hmin : IsLocalMinOn (P.ineq i) P.feasible x :=
      IsMinOn.isLocalMinOn fun z hz ↦ by
        change P.ineq i x ≤ P.ineq i z
        rw [show P.ineq i x = 0 from hi]
        exact hz.1 i
    exact hmin.hasFDerivWithinAt_nonneg (hg i hi).hasFDerivAt.hasFDerivWithinAt hy
  · have hconst : ∀ z ∈ P.feasible, P.eq j z = P.eq j x := fun z hz ↦ by rw [hz.2 j, hx.2 j]
    have hmin : IsLocalMinOn (P.eq j) P.feasible x :=
      IsMinOn.isLocalMinOn fun z hz ↦ (hconst z hz).ge
    have hmax : IsLocalMaxOn (P.eq j) P.feasible x :=
      IsMaxOn.isLocalMaxOn fun z hz ↦ (hconst z hz).le
    exact le_antisymm (hmax.hasFDerivWithinAt_nonpos (hh j).hasFDerivAt.hasFDerivWithinAt hy)
      (hmin.hasFDerivWithinAt_nonneg (hh j).hasFDerivAt.hasFDerivWithinAt hy)

/-! ### Constraint qualifications -/

variable (P) in
/-- **Guignard constraint qualification**: the linearizing cone lies in the closed convex hull of
the tangent cone. -/
def GuignardCQ (x : X) : Prop :=
  P.linearizingCone x ⊆ closure (convexHull ℝ (posTangentConeAt P.feasible x))

variable (P) in
/-- **Abadie constraint qualification**: the linearizing cone lies in the tangent cone. -/
def AbadieCQ (x : X) : Prop :=
  P.linearizingCone x ⊆ posTangentConeAt P.feasible x

variable (P) in
/-- **Mangasarian–Fromovitz constraint qualification**: the derivatives of the equality
constraints are linearly independent, and some direction keeps the equality constraints at zero to
first order while strictly increasing every binding inequality constraint. -/
def MangasarianFromovitzCQ (x : X) : Prop :=
  LinearIndependent ℝ (fun j ↦ fderiv ℝ (P.eq j) x) ∧
    ∃ y, (∀ i ∈ P.active x, 0 < fderiv ℝ (P.ineq i) x y) ∧ ∀ j, fderiv ℝ (P.eq j) x y = 0

variable (P) in
/-- **Linear independence constraint qualification**: the derivatives of the binding inequality
constraints and of the equality constraints are linearly independent. -/
def LinearIndependenceCQ (x : X) : Prop :=
  LinearIndependent ℝ
    (Sum.elim (fun i : P.active x ↦ fderiv ℝ (P.ineq i) x) fun j ↦ fderiv ℝ (P.eq j) x)

variable (P) in
/-- **Slater constraint qualification** (for maximization): the inequality constraints are concave,
the equality constraints are affine with linearly independent linear parts, and some point
satisfies every inequality constraint strictly and every equality constraint. -/
def SlaterCQ : Prop :=
  (∀ i, ConcaveOn ℝ univ (P.ineq i)) ∧
    (∃ (a : J → StrongDual ℝ X) (b : J → ℝ), (∀ j x, P.eq j x = a j x + b j) ∧
      LinearIndependent ℝ a) ∧
    ∃ x₀, (∀ i, 0 < P.ineq i x₀) ∧ ∀ j, P.eq j x₀ = 0

/-! ### KKT theorem -/

section KKT

variable [Fintype I] [Fintype J]

/-- If the derivative of the objective is nonpositive on the linearizing cone, Farkas' lemma gives
KKT multipliers. -/
theorem exists_isKKTPoint_of_forall_linearizingCone {x : X} (hx : x ∈ P.feasible)
    (hf : DifferentiableAt ℝ P.objective x) (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x)
    (hh : ∀ j, DifferentiableAt ℝ (P.eq j) x)
    (hL : ∀ y ∈ P.linearizingCone x, fderiv ℝ P.objective x y ≤ 0) :
    ∃ lam mu, P.IsKKTPoint lam mu x := by
  classical
  set f' := fderiv ℝ P.objective x
  set g' := fun i ↦ fderiv ℝ (P.ineq i) x
  set h' := fun j ↦ fderiv ℝ (P.eq j) x
  let s : Finset I := Finset.univ.filter (P.ineq · x = 0)
  obtain ⟨lam, mu, hlam, hsum⟩ := Module.Dual.exists_nonneg_sum_add_sum_eq_of_forall_nonneg s
    (fun i ↦ (g' i : X →ₗ[ℝ] ℝ)) (fun j ↦ (h' j : X →ₗ[ℝ] ℝ)) (-f' : X →ₗ[ℝ] ℝ)
    fun d hda hdc ↦ by
      have := hL d ⟨fun i hi ↦ hda i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩), hdc⟩
      simpa using this
  let lam' : I → ℝ := fun i ↦ if P.ineq i x = 0 then lam i else 0
  have hL' : HasFDerivAt (P.lagrangian lam' mu) (f' + ∑ i, lam' i • g' i + ∑ j, mu j • h' j) x :=
    by
    have heq : P.lagrangian lam' mu =
        fun y ↦ P.objective y + ∑ i, lam' i * P.ineq i y + ∑ j, mu j * P.eq j y := rfl
    rw [heq]
    exact (hf.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ ↦
      (hg i).hasFDerivAt.const_mul (lam' i))).add
      (HasFDerivAt.fun_sum fun j _ ↦ (hh j).hasFDerivAt.const_mul (mu j))
  refine ⟨lam', mu, ⟨hx, ?_, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · convert hL' using 1
    ext d
    have hd := LinearMap.congr_fun hsum d
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, smul_eq_mul, LinearMap.neg_apply] at hd
    simp only [zero_apply, add_apply,
      sum_apply, smul_apply, smul_eq_mul]
    have hs : ∑ i, lam' i * g' i d = ∑ i ∈ s, lam i * g' i d := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : P.ineq i x = 0 <;> simp [lam', h]
    rw [hs]
    linarith
  · dsimp only [lam']
    split_ifs
    · exact hlam i
    · exact le_rfl
  · dsimp only [lam']
    split_ifs with h
    · rw [h, mul_zero]
    · rw [zero_mul]

/-- **Karush–Kuhn–Tucker theorem** (EME Theorem 12.4). At a local solution where the objective and
constraints are differentiable and the Guignard constraint qualification holds, there are KKT
multipliers. -/
theorem IsLocalSolution.exists_isKKTPoint_of_guignardCQ {x : X} (hx : P.IsLocalSolution x)
    (hf : DifferentiableAt ℝ P.objective x) (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x)
    (hh : ∀ j, DifferentiableAt ℝ (P.eq j) x) (hCQ : P.GuignardCQ x) :
    ∃ lam mu, P.IsKKTPoint lam mu x := by
  refine exists_isKKTPoint_of_forall_linearizingCone hx.1 hf hg hh fun y hy ↦ ?_
  -- `f' ≤ 0` on the tangent cone, hence on its closed convex hull, which contains `L`.
  have hT : posTangentConeAt P.feasible x ⊆ {z | fderiv ℝ P.objective x z ≤ 0} :=
    fun z hz ↦ hx.fderiv_nonpos_of_mem_posTangentConeAt hf.hasFDerivAt hz
  have hconv : Convex ℝ {z | fderiv ℝ P.objective x z ≤ 0} :=
    convex_halfSpace_le (fderiv ℝ P.objective x).isLinear 0
  have hclosed : IsClosed {z | fderiv ℝ P.objective x z ≤ 0} :=
    isClosed_le (fderiv ℝ P.objective x).continuous continuous_const
  exact closure_minimal (convexHull_min hT hconv) hclosed (hCQ hy)

end KKT

/-! ### Relations between constraint qualifications (EME Theorem 12.5) -/

/-- Abadie implies Guignard. -/
theorem AbadieCQ.guignardCQ {x : X} (h : P.AbadieCQ x) : P.GuignardCQ x :=
  h.trans (subset_convexHull ℝ _ |>.trans subset_closure)

/-- Under MFCQ, the linearizing cone is the closure of its strict version. -/
theorem linearizingCone_subset_closure_of_mangasarianFromovitzCQ {x : X}
    (hCQ : P.MangasarianFromovitzCQ x) :
    P.linearizingCone x ⊆ closure {y | (∀ i ∈ P.active x, 0 < fderiv ℝ (P.ineq i) x y) ∧
      ∀ j, fderiv ℝ (P.eq j) x y = 0} := by
  obtain ⟨-, y₀, hy₀g, hy₀h⟩ := hCQ
  intro y hy
  have hlim : Tendsto (fun ε : ℝ ↦ y + ε • y₀) (𝓝[>] 0) (𝓝 y) := by
    have : Tendsto (fun ε : ℝ ↦ y + ε • y₀) (𝓝 0) (𝓝 (y + (0 : ℝ) • y₀)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hy.1 i hi) (mul_pos hε (hy₀g i hi))
  · simp [hy.2 j, hy₀h j]

/-- **MFCQ implies Abadie** (EME Theorem 12.5). Let `y` increase every binding `gᵢ` strictly and
keep `h` at zero to first order, so `y` lies in the kernel of `h'(x)`. The implicit function
theorem parametrizes the zero set of `h` near `x` by that kernel; the image of `t ↦ t • y` is a
curve through `x` with velocity `y` on which `h = 0`. Along it the binding `gᵢ` start at `0` with
positive slope and the slack `gᵢ` stay positive by continuity, so the curve is feasible for small
`t > 0` and `y` is tangent. Every direction of the linearizing cone is a limit of such `y`, and the
tangent cone is closed. -/
theorem abadieCQ_of_mangasarianFromovitzCQ [CompleteSpace X] [Finite I] [Finite J] {x : X}
    (hx : x ∈ P.feasible) (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x)
    (hh : ∀ j, ContDiffAt ℝ 1 (P.eq j) x) (hCQ : P.MangasarianFromovitzCQ x) : P.AbadieCQ x := by
  cases nonempty_fintype J
  refine (linearizingCone_subset_closure_of_mangasarianFromovitzCQ hCQ).trans <|
    closure_minimal (fun y hy ↦ ?_) (isClosed_posTangentConeAt _ _)
  -- The equality constraints as one map `H : X → (J → ℝ)` with surjective strict derivative.
  set H : X → J → ℝ := fun z j ↦ P.eq j z
  set H' : X →L[ℝ] J → ℝ := ContinuousLinearMap.pi fun j ↦ fderiv ℝ (P.eq j) x
  have hH : HasStrictFDerivAt H H' x :=
    hasStrictFDerivAt_pi.2 fun j ↦ ContDiffAt.hasStrictFDerivAt_fderiv (hh j) one_ne_zero
  have hsurj : H'.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v ↦ ?_
    obtain ⟨z, hz⟩ := exists_apply_eq_of_linearIndependent hCQ.1 v
    exact ⟨z, funext hz⟩
  have hyker : y ∈ H'.ker := by
    ext j
    exact hy.2 j
  -- The feasible curve `c t = ψ (t • y)`.
  set ψ := hH.implicitFunction H H' hsurj (H x)
  set k : H'.ker := ⟨y, hyker⟩
  set c : ℝ → X := fun t ↦ ψ (t • k)
  have hc0 : c 0 = x := by simp [c, ψ]
  have hc : HasDerivAt c y 0 := by
    have hψ : HasFDerivAt ψ H'.ker.subtypeL ((0 : ℝ) • k) := by
      rw [zero_smul]
      exact (hH.to_implicitFunction hsurj).hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ t • k) k 0 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) k
    exact hψ.comp_hasDerivAt (0 : ℝ) hlin
  have hHc : ∀ᶠ t in 𝓝 (0 : ℝ), H (c t) = H x := by
    have hlim : Tendsto (fun t : ℝ ↦ (H x, t • k)) (𝓝 0) (𝓝 (H x, (0 : H'.ker))) := by
      have : Tendsto (fun t : ℝ ↦ t • k) (𝓝 0) (𝓝 ((0 : ℝ) • k)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact tendsto_const_nhds.prodMk_nhds this
    exact hlim.eventually (hH.map_implicitFunction_eq hsurj)
  rw [← hc0]
  refine mem_posTangentConeAt_of_hasDerivAt hc ?_
  have hineq : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ P.ineq i (c t) := by
    intro i
    have hgc : HasDerivAt (fun t ↦ P.ineq i (c t)) (fderiv ℝ (P.ineq i) x y) 0 := by
      have hgi := (hg i).hasFDerivAt
      rw [← hc0] at hgi
      have h2 := hgi.comp_hasDerivAt 0 hc
      rwa [hc0] at h2
    by_cases hi : i ∈ P.active x
    · -- A binding constraint starts at `0` with positive slope.
      have hslope := hgc.tendsto_slope_zero_right
      filter_upwards [hslope.eventually (lt_mem_nhds (hy.1 i hi)), self_mem_nhdsWithin]
        with t ht (htpos : 0 < t)
      have h0 : P.ineq i (c 0) = 0 := by rw [hc0]; exact hi
      simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
      exact (pos_of_mul_pos_right ht (inv_nonneg.2 htpos.le)).le
    · -- A slack constraint stays positive by continuity.
      have hpos : 0 < P.ineq i (c 0) := by
        rw [hc0]
        exact lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
      exact ((hgc.continuousAt.eventually (lt_mem_nhds hpos)).mono fun _ h ↦ h.le).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [eventually_all.2 hineq, hHc.filter_mono nhdsWithin_le_nhds] with t ht hHt
  refine ⟨ht, fun j ↦ ?_⟩
  have := congr_fun hHt j
  simp only [H] at this
  rw [this, hx.2 j]

/-- **LICQ implies MFCQ** (EME Theorem 12.5). Independent derivatives can take any values, so
some direction raises every binding `gᵢ` by `1` and leaves every `hⱼ` unchanged to first order. -/
theorem mangasarianFromovitzCQ_of_linearIndependenceCQ [Finite I] [Finite J] {x : X}
    (hCQ : P.LinearIndependenceCQ x) : P.MangasarianFromovitzCQ x := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  classical
  refine ⟨hCQ.comp Sum.inr Sum.inr_injective, ?_⟩
  obtain ⟨y, hy⟩ := exists_apply_eq_of_linearIndependent hCQ (Sum.elim (fun _ ↦ 1) fun _ ↦ 0)
  refine ⟨y, fun i hi ↦ ?_, fun j ↦ by simpa using hy (.inr j)⟩
  have h1 : fderiv ℝ (P.ineq i) x y = 1 := by simpa using hy (.inl ⟨i, hi⟩)
  rw [h1]
  exact one_pos

/-- **Slater implies MFCQ** (EME Theorem 12.5). The direction toward the Slater point raises
every binding concave `gᵢ` strictly and keeps the affine `hⱼ` at zero. -/
theorem mangasarianFromovitzCQ_of_slaterCQ {x : X} (hx : x ∈ P.feasible)
    (hg : ∀ i ∈ P.active x, DifferentiableAt ℝ (P.ineq i) x) (hCQ : P.SlaterCQ) :
    P.MangasarianFromovitzCQ x := by
  obtain ⟨hconc, ⟨a, b, hab, ha⟩, x₀, hx₀g, hx₀h⟩ := hCQ
  have hfd : ∀ j, fderiv ℝ (P.eq j) x = a j := fun j ↦ by
    have : P.eq j = fun z ↦ a j z + b j := funext (hab j)
    rw [this]
    exact ((a j).hasFDerivAt.add_const (b j)).fderiv
  refine ⟨by simpa [hfd] using ha, x₀ - x, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · have := sub_le_fderiv_of_concaveOn (hconc i) (hg i hi) x₀
    rw [show P.ineq i x = 0 from hi, sub_zero] at this
    exact (hx₀g i).trans_le this
  · rw [hfd j, map_sub]
    have h1 := hab j x₀
    have h2 := hab j x
    rw [hx₀h j] at h1
    rw [hx.2 j] at h2
    linarith

/-- **Affine constraints satisfy Abadie** (EME Proposition 12.6): moving from `x` in any
direction of the linearizing cone stays feasible for a while. -/
theorem abadieCQ_of_hasAffineConstraints [Finite I] (hP : P.HasAffineConstraints) {x : X}
    (hx : x ∈ P.feasible) : P.AbadieCQ x := by
  choose a b hab using hP.1
  choose c e hce using hP.2
  have hga : ∀ i, fderiv ℝ (P.ineq i) x = a i := fun i ↦ by
    have : P.ineq i = fun z ↦ a i z + b i := funext (hab i)
    rw [this]
    exact ((a i).hasFDerivAt.add_const (b i)).fderiv
  have hhc : ∀ j, fderiv ℝ (P.eq j) x = c j := fun j ↦ by
    have : P.eq j = fun z ↦ c j z + e j := funext (hce j)
    rw [this]
    exact ((c j).hasFDerivAt.add_const (e j)).fderiv
  intro y hy
  refine mem_posTangentConeAt_of_frequently_mem
    (eventually_add_smul_mem_feasible_of_affine hab hce hx (fun i hi ↦ ?_) fun j ↦ ?_).frequently
  · simpa [hga i] using hy.1 i hi
  · simpa [hhc j] using hy.2 j

/-! ### KKT under each qualification -/

section KKT

variable [Fintype I] [Fintype J]

/-- KKT theorem under the Abadie constraint qualification. -/
theorem IsLocalSolution.exists_isKKTPoint_of_abadieCQ {x : X} (hx : P.IsLocalSolution x)
    (hf : DifferentiableAt ℝ P.objective x) (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x)
    (hh : ∀ j, DifferentiableAt ℝ (P.eq j) x) (hCQ : P.AbadieCQ x) :
    ∃ lam mu, P.IsKKTPoint lam mu x :=
  hx.exists_isKKTPoint_of_guignardCQ hf hg hh hCQ.guignardCQ

/-- KKT theorem under the Mangasarian–Fromovitz constraint qualification, with continuously
differentiable equality constraints. -/
theorem IsLocalSolution.exists_isKKTPoint_of_mangasarianFromovitzCQ [CompleteSpace X] {x : X}
    (hx : P.IsLocalSolution x) (hf : DifferentiableAt ℝ P.objective x)
    (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x) (hh : ∀ j, ContDiffAt ℝ 1 (P.eq j) x)
    (hCQ : P.MangasarianFromovitzCQ x) : ∃ lam mu, P.IsKKTPoint lam mu x :=
  hx.exists_isKKTPoint_of_abadieCQ hf hg (fun j ↦ ContDiffAt.differentiableAt (hh j) one_ne_zero)
    (abadieCQ_of_mangasarianFromovitzCQ hx.1 hg hh hCQ)

/-- KKT theorem under the linear independence constraint qualification, with continuously
differentiable equality constraints. -/
theorem IsLocalSolution.exists_isKKTPoint_of_linearIndependenceCQ [CompleteSpace X] {x : X}
    (hx : P.IsLocalSolution x) (hf : DifferentiableAt ℝ P.objective x)
    (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x) (hh : ∀ j, ContDiffAt ℝ 1 (P.eq j) x)
    (hCQ : P.LinearIndependenceCQ x) : ∃ lam mu, P.IsKKTPoint lam mu x :=
  hx.exists_isKKTPoint_of_mangasarianFromovitzCQ hf hg hh
    (mangasarianFromovitzCQ_of_linearIndependenceCQ hCQ)

/-- KKT theorem under the Slater constraint qualification. -/
theorem IsLocalSolution.exists_isKKTPoint_of_slaterCQ [CompleteSpace X] {x : X}
    (hx : P.IsLocalSolution x) (hf : DifferentiableAt ℝ P.objective x)
    (hg : ∀ i, DifferentiableAt ℝ (P.ineq i) x) (hCQ : P.SlaterCQ) :
    ∃ lam mu, P.IsKKTPoint lam mu x := by
  obtain ⟨a, b, hab, -⟩ := hCQ.2.1
  have hh : ∀ j, ContDiffAt ℝ 1 (P.eq j) x := fun j ↦ by
    have : P.eq j = fun z ↦ a j z + b j := funext (hab j)
    rw [this]
    exact (ContDiff.add (ContinuousLinearMap.contDiff (a j)) contDiff_const).contDiffAt
  exact hx.exists_isKKTPoint_of_mangasarianFromovitzCQ hf hg hh
    (mangasarianFromovitzCQ_of_slaterCQ hx.1 (fun i _ ↦ hg i) hCQ)

end KKT

end ConstrainedProgram

end MathEconLib.Optimization
