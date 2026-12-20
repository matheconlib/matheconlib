/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.Stiemke
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic

/-!
# Which vectors have a unique value?

Fix a linear valuation on a subspace and a strictly positive extension `p`. Each vector
outside that subspace admits a whole neighbourhood of values around its value under `p`.
In particular, the vectors with a unique value are precisely the vectors of the subspace.

## References

* Hans Föllmer and Alexander Schied (2004), [Stochastic Finance](https://doi.org/10.1515/9783110212075),
  2nd ed., Corollary 1.34(a) on a single claim and Theorem 1.40 on market completeness.
  Here uniqueness refers to strictly positive state prices, with no choice of numéraire.
* For the price interpretation see Stephen F. LeRoy and Jan Werner (2014),
  [Principles of Financial Economics](https://www.cambridge.org/core/books/principles-of-financial-economics/A69A74BDDD43DC8F4ABD031F7A3848D2),
  2nd ed. The state space is finite and the portfolio space may have arbitrary dimension.

## Provenance

The perturbation step follows the finite-coordinate argument in Raphael Coelho's
[`MathFin.exists_pos_add_mul_pos`](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/Duality/ConvexSeparation.lean#L80).
We prescribe the functional's value on the specific vector by `LinearMap.exists_extend_of_notMem`.
-/

public section

open Filter Topology

namespace Submodule

variable {ι : Type*} [Fintype ι] (W : Submodule ℝ (ι → ℝ))

/-- Outside a subspace, assigning any new value is possible if weights have no sign
restriction. -/
theorem exists_dotProduct_eq_of_notMem {y : ι → ℝ} (hy : y ∉ W) (p : ι → ℝ) (r : ℝ) :
    ∃ q : ι → ℝ, (∀ x ∈ W, q ⬝ᵥ x = p ⬝ᵥ x) ∧ q ⬝ᵥ y = r := by
  classical
  obtain ⟨f, hf, hfy⟩ := LinearMap.exists_extend_of_notMem ((dotProductEquiv ℝ ι p).comp W.subtype)
    hy r
  obtain ⟨q, rfl⟩ := (dotProductEquiv ℝ ι).surjective f
  exact ⟨q, fun x hx ↦ DFunLike.congr_fun hf ⟨x, hx⟩, hfy⟩

/-- Every value sufficiently close to the current one can be attained while preserving
strict positivity and all the values on `W`. -/
theorem eventually_exists_pos_dotProduct_eq_of_notMem {y p : ι → ℝ} (hy : y ∉ W)
    (hp : ∀ i, 0 < p i) :
    ∀ᶠ r in 𝓝 (p ⬝ᵥ y), ∃ q : ι → ℝ,
      (∀ i, 0 < q i) ∧ (∀ x ∈ W, q ⬝ᵥ x = p ⬝ᵥ x) ∧ q ⬝ᵥ y = r := by
  obtain ⟨v, hv, hvy⟩ := W.exists_dotProduct_eq_of_notMem hy 0 1
  have hpos : ∀ᶠ r in 𝓝 (p ⬝ᵥ y), ∀ i, 0 < p i + (r - p ⬝ᵥ y) * v i :=
    eventually_all.mpr fun i ↦ by
      have hc := ((continuous_id.sub (continuous_const (y := p ⬝ᵥ y))).mul_const
        (v i)).const_add (p i)
      exact (hc.tendsto _).eventually_const_lt (by simpa using hp i)
  refine hpos.mono fun r hr ↦ ⟨p + (r - p ⬝ᵥ y) • v, hr, ?_, ?_⟩
  · intro x hx
    rw [add_dotProduct, smul_dotProduct, hv x hx, zero_dotProduct, smul_zero, add_zero]
  · rw [add_dotProduct, smul_dotProduct, hvy, smul_eq_mul, mul_one, add_sub_cancel]

/-- A vector belongs to `W` iff its value is fixed by the values on `W`, even when
only strictly positive extensions are considered. -/
theorem mem_iff_forall_pos_dotProduct_eq {p : ι → ℝ} (hp : ∀ i, 0 < p i) (y : ι → ℝ) :
    y ∈ W ↔ ∀ q : ι → ℝ, (∀ i, 0 < q i) → (∀ x ∈ W, q ⬝ᵥ x = p ⬝ᵥ x) →
      q ⬝ᵥ y = p ⬝ᵥ y := by
  refine ⟨fun hy q _ hq ↦ hq y hy, fun h ↦ ?_⟩
  by_contra hy
  have he := eventually_nhdsWithin_of_eventually_nhds (s := Set.Ioi (p ⬝ᵥ y))
    (W.eventually_exists_pos_dotProduct_eq_of_notMem hy hp)
  obtain ⟨r, ⟨q, hq, hx, rfl⟩, hr⟩ := (he.and self_mem_nhdsWithin).exists
  exact (show p ⬝ᵥ y < q ⬝ᵥ y from hr).ne (h q hq hx).symm

end Submodule

namespace LinearMap

/-- A linear map factors uniquely through the range of a second map iff it is constant
on the fibres of that map. In a market this gives the price functional on attainable payoffs. -/
theorem existsUnique_comp_rangeRestrict_iff {K E F G : Type*} [Ring K]
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [Module K E] [Module K F] [Module K G]
    (c : E →ₗ[K] G) (D : E →ₗ[K] F) :
    (∃! f : range D →ₗ[K] G, ∀ x, c x = f (D.rangeRestrict x)) ↔
      ∀ x y, D x = D y → c x = c y := by
  constructor
  · rintro ⟨f, hf, _⟩ x y h
    rw [hf, hf, show D.rangeRestrict x = D.rangeRestrict y from Subtype.ext h]
  intro h
  have hs : Function.Surjective D.rangeRestrict := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hk : ker D.rangeRestrict ≤ ker c := by
    rw [ker_rangeRestrict]
    intro x hx
    exact mem_ker.mpr ((h x 0 ((mem_ker.mp hx).trans (map_zero D).symm)).trans (map_zero c))
  let f := liftOfSurjective hs ⟨c, hk⟩
  have hf (x : E) : c x = f (D.rangeRestrict x) := (equivOfSurjective_apply hs hk).symm
  refine ⟨f, hf, fun g hg ↦ LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  exact (hg x).symm.trans (hf x)

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))

/-- The law of one price is equivalent to representation by signed weights. -/
theorem exists_dotProduct_comp_iff :
    (∃ q : ι → ℝ, ∀ x, c x = q ⬝ᵥ D x) ↔ ∀ x y, D x = D y → c x = c y := by
  classical
  constructor
  · rintro ⟨q, hq⟩ x y h
    rw [hq, hq, h]
  intro h
  obtain ⟨f, hf, _⟩ := (c.existsUnique_comp_rangeRestrict_iff D).mpr h
  obtain ⟨g, hg⟩ := f.exists_extend
  obtain ⟨q, rfl⟩ := (dotProductEquiv ℝ ι).surjective g
  exact ⟨q, fun x ↦ (hf x).trans (DFunLike.congr_fun hg.symm (D.rangeRestrict x))⟩

/-- Given one signed valuation, the deliverable claims are exactly those on which
all signed valuations agree. -/
theorem mem_range_iff_forall_dotProduct_eq
    (h : ∃ p : ι → ℝ, ∀ x, c x = p ⬝ᵥ D x) (y : ι → ℝ) :
    y ∈ range D ↔ ∀ p q : ι → ℝ, (∀ x, c x = p ⬝ᵥ D x) →
      (∀ x, c x = q ⬝ᵥ D x) → p ⬝ᵥ y = q ⬝ᵥ y := by
  constructor
  · rintro ⟨x, rfl⟩ p q hp hq
    exact (hp x).symm.trans (hq x)
  · intro hagree
    obtain ⟨p, hp⟩ := h
    by_contra hy
    obtain ⟨q, hq, hqy⟩ := (range D).exists_dotProduct_eq_of_notMem hy p (p ⬝ᵥ y + 1)
    have hqc (x : E) : c x = q ⬝ᵥ D x := (hp x).trans (hq _ ⟨x, rfl⟩).symm
    exact (lt_add_one _).ne ((hagree p q hp hqc).trans hqy)

/-- **Claim-level completeness.** With at least one strictly positive valuation, exactly
the deliverable claims have the same value under all strictly positive valuations. -/
theorem mem_range_iff_forall_pos_dotProduct_eq
    (h : ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x) (y : ι → ℝ) :
    y ∈ range D ↔ ∀ p q : ι → ℝ,
      (∀ i, 0 < p i) → (∀ x, c x = p ⬝ᵥ D x) →
      (∀ i, 0 < q i) → (∀ x, c x = q ⬝ᵥ D x) → p ⬝ᵥ y = q ⬝ᵥ y := by
  constructor
  · rintro ⟨x, rfl⟩ p q _ hp _ hq
    exact (hp x).symm.trans (hq x)
  obtain ⟨p, hp, hpD⟩ := h
  intro he
  apply ((range D).mem_iff_forall_pos_dotProduct_eq hp y).mpr
  exact fun q hq hqD ↦ he q p hq (fun x ↦ (hpD x).trans (hqD _ ⟨x, rfl⟩).symm) hp hpD

private theorem eq_of_dotProduct_comp (hs : Function.Surjective D) {p q : ι → ℝ}
    (hp : ∀ x, c x = p ⬝ᵥ D x) (hq : ∀ x, c x = q ⬝ᵥ D x) : p = q := by
  classical
  funext i
  obtain ⟨x, hx⟩ := hs (Pi.single i 1)
  rw [← dotProduct_single_one p i, ← dotProduct_single_one q i, ← hx, ← hp, ← hq]

/-- **Second fundamental theorem of asset pricing** for a finite set of states.
Under no arbitrage the positive state-price vector is unique iff every claim is attainable. -/
theorem existsUnique_pos_dotProduct_comp_iff
    (hna : ∀ x, c x ≤ 0 → 0 ≤ D x → c x = 0 ∧ D x = 0) :
    (∃! p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ x, c x = p ⬝ᵥ D x) ↔ Function.Surjective D := by
  have h := (c.exists_pos_dotProduct_comp_iff D).mpr hna
  constructor
  · intro hu y
    apply (c.mem_range_iff_forall_pos_dotProduct_eq D h y).mpr
    intro p q hp hpD hq hqD
    rw [hu.unique ⟨hp, hpD⟩ ⟨hq, hqD⟩]
  · obtain ⟨p, hp, hpD⟩ := h
    exact fun hs ↦ ⟨p, ⟨hp, hpD⟩, fun _ hq ↦ eq_of_dotProduct_comp c D hs hq.2 hpD⟩

/-- Under the law of one price, uniqueness of signed weights also characterizes surjectivity. -/
theorem existsUnique_dotProduct_comp_iff (h : ∀ x y, D x = D y → c x = c y) :
    (∃! p : ι → ℝ, ∀ x, c x = p ⬝ᵥ D x) ↔ Function.Surjective D := by
  obtain ⟨p, hp⟩ := (c.exists_dotProduct_comp_iff D).mpr h
  constructor
  · intro hu y
    apply (c.mem_range_iff_forall_dotProduct_eq D ⟨p, hp⟩ y).mpr
    intro q q' hq hq'
    rw [hu.unique hq hq']
  · exact fun hs ↦ ⟨p, hp, fun _ hq ↦ eq_of_dotProduct_comp c D hs hq hp⟩

end LinearMap
