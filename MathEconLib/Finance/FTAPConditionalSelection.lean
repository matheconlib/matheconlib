/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Conditional one-period FTAP: finite information partitions

Definition-match note (2026-12-22). MathEconLib has no finance / FTAP definitions yet
(neither this fork nor upstream `main` contains a finance module), so this file is the
greenfield definition for Bo Cowgill's finance lane, shaped to match the general theorem
of Raphael Coelho, `formal-applied-math/formal-mathfin` (Apache-2.0, donor credit):
`exists_onePeriodWeight` / `noArbitrage_iff_exists_isEMM` prove the conditional
one-period theorem and Dalang–Morton–Willinger on a general probability space by
measurable selection of fibre-potential minimisers. The selection step is therefore
*not* open in the donor library; what is proved here, from first principles and with no
donor code, is the finite-information-partition core that the general selection
generalises:

* `exists_pos_weight_of_noArbitrage`: on a finite state space, no arbitrage for a
  one-period increment `X : Ω → F` gives a strictly positive weight `q` with
  `∑ ω, q ω • X ω = 0`, by strict separation of the probability simplex from the
  gain subspace.
* `exists_conditional_weight_of_noArbitrage`: the selection step for a finite
  information partition `cell : Ω → ι`. Positions are constant on cells; the weight
  is selected fibre by fibre and glued, normalised so each fibre sums to `1`
  (hence values in `(0, 1]`, matching the donor's unnormalised-weight convention).
* `noArbitrage_of_conditional_weight`: the converse, so the conditional statement
  is an equivalence (`conditional_noArbitrage_iff`).

The general measurable-selection step (arbitrary sub-σ-algebras, no integrability)
remains the donor's theorem, not reproved here; porting it is a dependency decision,
not a mathematical gap.

## Tags

fundamental theorem of asset pricing, no arbitrage, conditional selection,
Dalang–Morton–Willinger, JEL G13, MSC 91G20
-/

@[expose] public section

namespace MathEconLib.Finance

open Finset

variable {Ω ι F : Type*} [Fintype Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- No arbitrage for a one-period increment `X` on a finite state space: every
position with everywhere nonnegative gain has everywhere zero gain. This is the
finite, full-support specialisation of the donor's conditional no-arbitrage
hypothesis (almost-sure statements become pointwise). -/
def NoArbitrage (X : Ω → F) : Prop :=
  ∀ θ : F, (∀ ω, 0 ≤ inner ℝ θ (X ω)) → ∀ ω, inner ℝ θ (X ω) = 0

/-- No arbitrage conditional on a finite information partition `cell : Ω → ι`:
positions `θ : ι → F` are constant on cells. -/
def ConditionalNoArbitrage (cell : Ω → ι) (X : Ω → F) : Prop :=
  ∀ θ : ι → F, (∀ ω, 0 ≤ inner ℝ (θ (cell ω)) (X ω)) →
    ∀ ω, inner ℝ (θ (cell ω)) (X ω) = 0

/-- The probability simplex in `Ω → ℝ`, defined directly to avoid the deprecated
`stdSimplex`. -/
private def simplex (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) :=
  {y | (∀ ω, 0 ≤ y ω) ∧ ∑ ω, y ω = 1}

private lemma convex_simplex : Convex ℝ (simplex Ω) := by
  rintro y ⟨hy0, hy1⟩ z ⟨hz0, hz1⟩ a b ha hb hab
  refine ⟨fun ω ↦ add_nonneg (mul_nonneg ha (hy0 ω)) (mul_nonneg hb (hz0 ω)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy1, hz1, mul_one, mul_one,
    hab]

private lemma isCompact_simplex : IsCompact (simplex Ω) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Ω → ℝ)) (b := 1)) ?_ ?_
  · change IsClosed ({y : Ω → ℝ | ∀ ω, 0 ≤ y ω} ∩ {y : Ω → ℝ | ∑ ω, y ω = 1})
    apply IsClosed.inter
    · have hset : {y : Ω → ℝ | ∀ ω, 0 ≤ y ω} = ⋂ ω, {y : Ω → ℝ | 0 ≤ y ω} := by
        ext y; simp
      rw [hset]
      exact isClosed_iInter fun ω ↦ isClosed_le continuous_const
        ((continuous_apply ω) : Continuous fun y : Ω → ℝ ↦ y ω)
    · exact isClosed_eq (continuous_finsetSum _ fun ω _ ↦
        ((continuous_apply ω) : Continuous fun y : Ω → ℝ ↦ y ω)) continuous_const
  · intro y hy
    refine ⟨fun ω ↦ hy.1 ω, fun ω ↦ ?_⟩
    calc y ω ≤ ∑ ω', y ω' :=
          Finset.single_le_sum (fun ω' _ ↦ hy.1 ω') (Finset.mem_univ ω)
      _ = 1 := hy.2

/-- **Finite one-period FTAP, weight existence.** No arbitrage gives a strictly
positive weight making the increment fair. Strict separation of the simplex from
the gain subspace: the separator is positive on every `Pi.single ω 1` (hence
coordinatewise positive) and vanishes on every gain (by scaling), which is
exactly `∑ ω, q ω • X ω = 0`. -/
theorem exists_pos_weight_of_noArbitrage [Nonempty Ω] {X : Ω → F}
    (hNA : NoArbitrage X) :
    ∃ q : Ω → ℝ, (∀ ω, 0 < q ω) ∧ ∑ ω, q ω • X ω = 0 := by
  classical
  -- The gain subspace.
  let gain : F →ₗ[ℝ] (Ω → ℝ) :=
    { toFun := fun θ ω ↦ inner ℝ θ (X ω)
      map_add' := fun θ θ' ↦ funext fun ω ↦ inner_add_left θ θ' (X ω)
      map_smul' := fun c θ ↦ funext fun ω ↦ real_inner_smul_left θ (X ω) c }
  let G : Submodule ℝ (Ω → ℝ) := LinearMap.range gain
  have hGclosed : IsClosed (G : Set (Ω → ℝ)) :=
    G.isClosed_of_finiteDimensional
  have hdisj : Disjoint (simplex Ω) (G : Set (Ω → ℝ)) := by
    rw [Set.disjoint_left]
    rintro y ⟨hy0, hy1⟩ ⟨θ, rfl⟩
    have hzero := hNA θ (fun ω ↦ hy0 ω)
    have hy1' : ∑ ω, inner ℝ θ (X ω) = 1 := hy1
    simp [hzero] at hy1'
  obtain ⟨f, u, v, hfK, huv, hfG⟩ :=
    geometric_hahn_banach_compact_closed convex_simplex isCompact_simplex
      G.convex hGclosed hdisj
  -- `0 ∈ G` forces `v < 0`, hence `-u > 0`.
  have hv : v < 0 := by
    have h := hfG 0 (Submodule.zero_mem G)
    simpa using h
  -- The separator, sign-flipped, is the weight functional.
  set q : Ω → ℝ := fun ω ↦ -f (Pi.single ω 1) with hq
  have hqpos : ∀ ω, 0 < q ω := by
    intro ω
    have hmem : Pi.single ω (1 : ℝ) ∈ simplex Ω := by
      refine ⟨fun ω' ↦ ?_, by simp⟩
      by_cases h : ω' = ω <;> simp [h]
    have h := hfK _ hmem
    simp only [hq]
    linarith
  -- `f` vanishes on gains: otherwise scaling a gain breaks the bound `v`.
  have hfvanish : ∀ θ : F, f (fun ω ↦ inner ℝ θ (X ω)) = 0 := by
    intro θ
    by_contra hne
    set y : Ω → ℝ := fun ω ↦ inner ℝ θ (X ω) with hy
    have hyG : ∀ c : ℝ, c • y ∈ G := fun c ↦ G.smul_mem c ⟨θ, rfl⟩
    have hbound : ∀ c : ℝ, v < c * f y := by
      intro c
      have h := hfG (c • y) (hyG c)
      rwa [map_smul, smul_eq_mul] at h
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h := hbound ((v - 1) / f y)
      rw [div_mul_cancel₀ _ hne] at h
      linarith
    · have h := hbound ((v - 1) / f y)
      rw [div_mul_cancel₀ _ hne] at h
      linarith
  refine ⟨q, hqpos, ?_⟩
  -- Fairness: every position has zero inner product with `∑ q • X`.
  have key : ∀ θ : F, inner ℝ θ (∑ ω, q ω • X ω) = 0 := by
    intro θ
    have hdecomp : (fun ω ↦ inner ℝ θ (X ω)) =
        ∑ ω, (inner ℝ θ (X ω)) • Pi.single ω (1 : ℝ) := by
      funext ω'
      simp [Finset.sum_apply, Pi.single_apply]
    have h := hfvanish θ
    rw [hdecomp, map_sum] at h
    simp only [map_smul, smul_eq_mul] at h
    rw [inner_sum]
    simp only [inner_smul_right]
    have hneg : (∑ ω, q ω * inner ℝ θ (X ω)) =
        -∑ ω, inner ℝ θ (X ω) * f (Pi.single ω 1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      simp [hq, mul_comm]
    rw [hneg, h, neg_zero]
  have hself := key (∑ ω, q ω • X ω)
  exact inner_self_eq_zero.1 hself

/-- **Conditional selection for a finite information partition.** Under
conditional no arbitrage there is a weight `Z` with values in `(0, 1]`, normalised
to sum to `1` on every nonempty fibre, making the increment fair cell by cell:
`∑ ω ∈ cell ⁻¹' {i}, Z ω • X ω = 0`. This is the finite-partition case of the
donor's `exists_onePeriodWeight`; the selection is fibre-by-fibre choice. -/
theorem exists_conditional_weight_of_noArbitrage [DecidableEq ι]
    {cell : Ω → ι} {X : Ω → F}
    (hNA : ConditionalNoArbitrage cell X) :
    ∃ Z : Ω → ℝ, (∀ ω, 0 < Z ω) ∧ (∀ ω, Z ω ≤ 1) ∧
      ∀ i : ι, ∑ ω ∈ Finset.univ.filter (fun ω ↦ cell ω = i), Z ω • X ω = 0 := by
  classical
  -- Fibrewise no arbitrage: a constant position on one fibre, zero elsewhere.
  have hfibre : ∀ i : ι, ∃ q : {ω // cell ω = i} → ℝ,
      (∀ ω, 0 < q ω) ∧ ∑ ω, q ω • X ω.1 = 0 := by
    intro i
    by_cases hi : Nonempty {ω // cell ω = i}
    · apply exists_pos_weight_of_noArbitrage
      intro θ hθ ω
      have h := hNA (fun j ↦ if j = i then θ else 0) (fun ω' ↦ ?_) ω.1
      · simpa [ω.2] using h
      · by_cases hcell : cell ω' = i
        · simpa [hcell] using hθ ⟨ω', hcell⟩
        · simp [hcell]
    · exact ⟨fun ω ↦ (hi ⟨ω⟩).elim, fun ω ↦ (hi ⟨ω⟩).elim,
        Finset.sum_eq_zero fun ω _ ↦ (hi ⟨ω⟩).elim⟩
  choose q hqpos hqfair using hfibre
  -- Normalise each fibre to total mass `1`.
  set s : ι → ℝ := fun i ↦ ∑ ω : {ω // cell ω = i}, q i ω with hs
  have hspos : ∀ ω : Ω, 0 < s (cell ω) := by
    intro ω
    apply Finset.sum_pos (fun ω' _ ↦ hqpos _ ω')
    exact ⟨⟨ω, rfl⟩, Finset.mem_univ _⟩
  refine ⟨fun ω ↦ q (cell ω) ⟨ω, rfl⟩ / s (cell ω),
    fun ω ↦ div_pos (hqpos _ _) (hspos ω), fun ω ↦ ?_, fun i ↦ ?_⟩
  · rw [div_le_one (hspos ω)]
    exact Finset.single_le_sum (fun ω' _ ↦ (hqpos _ ω').le) (Finset.mem_univ _)
  · -- Fairness on the fibre, transported from the subtype sum. On the fibre
    -- every term carries the same normalising scalar `(s i)⁻¹` (also correct
    -- for an empty fibre, where both sums vanish).
    rw [← Finset.sum_subtype_eq_sum_filter]
    have hterm : ∀ ω : {ω // cell ω = i},
        (q (cell ω.1) ⟨ω.1, rfl⟩ / s (cell ω.1)) • X ω.1 =
          (s i)⁻¹ • (q i ω • X ω.1) := by
      rintro ⟨ω, hω⟩
      subst hω
      rw [div_eq_inv_mul, smul_smul, mul_comm]
    rw [Finset.sum_congr rfl (fun ω _ ↦ hterm ω), ← Finset.smul_sum,
      Finset.subtype_univ, hqfair i,
      smul_zero]

/-- **Converse.** A strictly positive fibrewise-fair weight excludes conditional
arbitrage: a nonnegative gain has positive weighted sum unless it vanishes. -/
theorem noArbitrage_of_conditional_weight [Finite ι] [DecidableEq ι]
    {cell : Ω → ι} {X : Ω → F} {Z : Ω → ℝ}
    (hZ : ∀ ω, 0 < Z ω)
    (hfair : ∀ i : ι, ∑ ω ∈ Finset.univ.filter (fun ω ↦ cell ω = i), Z ω • X ω = 0) :
    ConditionalNoArbitrage cell X := by
  classical
  cases nonempty_fintype ι
  intro θ hθ ω₀
  -- Weighted total gain is zero, by fibrewise fairness.
  have htotal : ∑ ω, Z ω * inner ℝ (θ (cell ω)) (X ω) = 0 := by
    have hdecomp : ∑ ω, Z ω * inner ℝ (θ (cell ω)) (X ω) =
        ∑ i : ι, inner ℝ (θ i)
          (∑ ω ∈ Finset.univ.filter (fun ω ↦ cell ω = i), Z ω • X ω) := by
      conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := cell)
        (fun ω _ ↦ Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro ω hω
      have hcell : cell ω = i := (Finset.mem_filter.1 hω).2
      rw [hcell, inner_smul_right]
    rw [hdecomp]
    simp [hfair]
  -- Each term is nonnegative, so each term vanishes; `Z ω₀ > 0` finishes.
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ω _ ↦ mul_nonneg (hZ ω).le (hθ ω))).1 htotal ω₀ (Finset.mem_univ ω₀)
  exact (mul_eq_zero.1 hterm).resolve_left (hZ ω₀).ne'

/-- **Conditional one-period FTAP for finite information partitions**:
conditional no arbitrage iff a strictly positive fibrewise-fair weight exists.
The forward weight can moreover be taken with values in `(0, 1]`
(`exists_conditional_weight_of_noArbitrage`). -/
theorem conditional_noArbitrage_iff [Finite ι] [DecidableEq ι] {cell : Ω → ι} {X : Ω → F} :
    ConditionalNoArbitrage cell X ↔
      ∃ Z : Ω → ℝ, (∀ ω, 0 < Z ω) ∧
        ∀ i : ι, ∑ ω ∈ Finset.univ.filter (fun ω ↦ cell ω = i), Z ω • X ω = 0 := by
  constructor
  · intro hNA
    obtain ⟨Z, hZpos, -, hfair⟩ := exists_conditional_weight_of_noArbitrage hNA
    exact ⟨Z, hZpos, hfair⟩
  · rintro ⟨Z, hZpos, hfair⟩
    exact noArbitrage_of_conditional_weight hZpos hfair

/-- Falsifier / boundary control: a constant positive increment on a one-point
space is an arbitrage, and no positive fair weight exists. The positivity of
the weight and the no-arbitrage hypothesis are both load-bearing. -/
example : ¬ NoArbitrage (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
    ¬ ∃ q : Fin 1 → ℝ, (∀ ω, 0 < q ω) ∧ ∑ ω, q ω • (1 : ℝ) = 0 := by
  constructor
  · intro hNA
    have h := hNA 1 (fun _ ↦ by simp)
    simp at h
  · rintro ⟨q, hqpos, hfair⟩
    simp only [Fin.sum_univ_one, smul_eq_mul, mul_one] at hfair
    exact (hqpos 0).ne' hfair

end MathEconLib.Finance
