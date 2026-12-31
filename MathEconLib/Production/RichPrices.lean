/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Production.Recovery
public import MathEconLib.Production.Recession
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! # Identification under rich price directions

At a fixed productivity type, a nonempty closed convex production set with free disposal
and the recession property is identified when the observed rays are dense throughout the
strictly positive orthant and every reported profit is attained. Observations can include
prices with zero coordinates. The recession condition supplies attainment at strictly
positive prices.

See Theorem 3(iii) of Victor H. Aguiar, Nail Kashaev and Roy Allen (2023),
*Prices, Profits, Proxies, and Production*, Journal of Econometrics 235, 666–693.
[Journal article](https://doi.org/10.1016/j.jeconom.2022.06.007).
-/

@[expose] public section

namespace MathEconLib.Production.RichPrices

open Set
open scoped BigOperators

variable {n : ℕ}

/-- Strict positivity is imposed coordinate by coordinate. -/
def positivePrices (n : ℕ) : Set (Fin n → ℝ) := {p | ∀ i, 0 < p i}

/-- All positive rescalings of observed prices. -/
def priceRays (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {q | ∃ p ∈ P, ∃ t : ℝ, 0 < t ∧ q = t • p}

/-- Profit is the finite least upper bound of feasible revenues at strictly positive prices. -/
def IsProfit (Y : Set (Fin n → ℝ)) (π : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ p ∈ positivePrices n, IsLUB ((fun y => p ⬝ᵥ y) '' Y) (π p)

open Filter
open scoped Topology

private theorem continuous_revenue (p : Fin n → ℝ) :
    Continuous (fun z => p ⬝ᵥ z) := by unfold dotProduct; fun_prop

/-- Under the recession condition, feasible netputs yielding at least any fixed
revenue at a strictly positive price form a bounded set. -/
theorem bounded_revenue_superlevel {Y : Set (Fin n → ℝ)} (hr : RecessionCondition Y)
    {p : Fin n → ℝ} (hp : p ∈ positivePrices n) (a : ℝ) :
    Bornology.IsBounded {z ∈ Y | a ≤ p ⬝ᵥ z} := by
  classical
  by_contra hb
  rw [isBounded_iff_forall_norm_le] at hb
  push Not at hb
  choose z hz hnorm using fun k : ℕ => hb ((k : ℝ) + 1)
  have hn (k : ℕ) : 0 < ‖z k‖ := by linarith [hnorm k, Nat.cast_nonneg (α := ℝ) k]
  have ht : Tendsto (fun k => ‖z k‖) atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith [hnorm k]) tendsto_natCast_atTop_atTop
  let d (k : ℕ) := ‖z k‖⁻¹ • z k
  have hs (k : ℕ) : d k ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [d, norm_smul, (hn k).ne']
  obtain ⟨v, hv, φ, hφ, hvlim⟩ := (isCompact_sphere 0 1).tendsto_subseq hs
  have htφ := ht.comp hφ.tendsto_atTop
  have hvle : v ≤ 0 := hr (z ∘ φ) (fun k => (hz (φ k)).1) htφ v hvlim
  have hvnz : v ≠ 0 := Metric.ne_of_mem_sphere hv one_ne_zero
  have hcoord : ∃ i, v i < 0 := by
    by_contra! h
    exact hvnz (le_antisymm hvle h)
  obtain ⟨i, hi⟩ := hcoord
  have hneg : p ⬝ᵥ v < 0 := by
    change ∑ j, p j * v j < 0
    exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hp j).le (hvle j))
      ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (hp i) hi⟩
  have hleft : Tendsto (fun k => ‖z (φ k)‖⁻¹ * a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp htφ).mul_const a
  have hright := (continuous_revenue p).continuousAt.tendsto.comp hvlim
  have hge : 0 ≤ p ⬝ᵥ v := le_of_tendsto_of_tendsto' hleft hright (fun k => by
    change ‖z (φ k)‖⁻¹ * a ≤ p ⬝ᵥ (‖z (φ k)‖⁻¹ • z (φ k))
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hz (φ k)).2 (inv_nonneg.mpr (norm_nonneg _)))
  exact hneg.not_ge hge

/-- A nonempty closed technology satisfying the recession condition attains
maximum profit at every strictly positive price. -/
theorem exists_maximizer {Y : Set (Fin n → ℝ)} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hr : RecessionCondition Y) {p : Fin n → ℝ} (hp : p ∈ positivePrices n) :
    ∃ z ∈ Y, ∀ y ∈ Y, p ⬝ᵥ y ≤ p ⬝ᵥ z := by
  obtain ⟨y₀, hy₀⟩ := hne
  let S := {z ∈ Y | p ⬝ᵥ y₀ ≤ p ⬝ᵥ z}
  have hcompact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hc.inter (isClosed_le continuous_const (continuous_revenue p)),
     bounded_revenue_superlevel hr hp _⟩
  have hyS : y₀ ∈ S := ⟨hy₀, le_rfl⟩
  obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn ⟨_, hyS⟩ (continuous_revenue p).continuousOn
  refine ⟨z, hz.1, fun y hy => ?_⟩
  rcases le_total (p ⬝ᵥ y₀) (p ⬝ᵥ y) with h | h
  · exact hmax ⟨hy, h⟩
  · exact h.trans hz.2

/-- Totalized real supremum of feasible revenues. Empty or unbounded revenue sets
can return zero; that value is not an economic profit. At strictly positive prices, `IsProfit`
specifies a finite least upper bound, and the nonempty, closed, recession hypotheses below ensure
attainment. A zero price coordinate can leave an escaping direction unpriced. -/
noncomputable def profit (Y : Set (Fin n → ℝ)) (p : Fin n → ℝ) : ℝ :=
  sSup ((fun z => p ⬝ᵥ z) '' Y)

/-- An attained profit equals the support value, without topological or recession assumptions. -/
theorem profit_eq_of_attainsProfit {Y : Set (Fin n → ℝ)} {p : Fin n → ℝ} {v : ℝ}
    (h : Firm.AttainsProfit (dotProductBilin ℝ ℝ p) Y v) : profit Y p = v := by
  obtain ⟨z, hz, he⟩ := h
  obtain ⟨hzY, hm⟩ := Firm.mem_profitMaximizers_iff.mp hz
  exact ((IsMaxOn.isLUB hzY hm).csSup_eq ⟨_, z, hzY, rfl⟩).trans he

/-- A nonempty closed technology satisfying the recession condition attains its support value
at every strictly positive price. -/
theorem attainsProfit_of_recession {Y : Set (Fin n → ℝ)} (hne : Y.Nonempty)
    (hc : IsClosed Y) (hr : RecessionCondition Y) {p : Fin n → ℝ}
    (hp : p ∈ positivePrices n) :
    Firm.AttainsProfit (dotProductBilin ℝ ℝ p) Y (profit Y p) := by
  obtain ⟨z, hz, hm⟩ := exists_maximizer hne hc hr hp
  exact ⟨z, Firm.mem_profitMaximizers_iff.mpr ⟨hz, hm⟩,
    ((IsMaxOn.isLUB (f := fun y => p ⬝ᵥ y) hz (fun y hy => hm y hy)).csSup_eq
      ⟨_, z, hz, rfl⟩).symm⟩

/-- For strictly positive observed prices, richness is precisely density of their rays
throughout the strictly positive orthant. -/
theorem rich_iff {P : Set (Fin n → ℝ)} (hP : P ⊆ positivePrices n) :
    interior (closure (priceRays P)) = positivePrices n ↔
      positivePrices n ⊆ closure (priceRays P) := by
  let N : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Ici (0 : ℝ))
  have hi : interior N = positivePrices n := by
    change interior (Set.univ.pi (fun _ : Fin n => Ici (0 : ℝ))) = _
    rw [interior_pi_set Set.finite_univ]
    simp only [interior_Ici]
    ext p
    simp [Set.pi, positivePrices]
  have hc : IsClosed N := by
    simpa [N] using (isClosed_Ici : IsClosed (Ici (fun _ : Fin n => (0 : ℝ))))
  have hs : closure (priceRays P) ⊆ N := by
    apply closure_minimal _ hc
    rintro _ ⟨p, hp, t, ht, rfl⟩ i _
    exact (mul_pos ht (hP hp i)).le
  constructor
  · intro h
    exact h ▸ interior_subset
  · intro h
    apply Set.Subset.antisymm
    · simpa only [hi] using interior_mono hs
    · exact interior_maximal h (hi ▸ isOpen_interior)

/-- The paper's recession condition yields finite support values on strictly positive prices. -/
theorem isProfit_of_recession {Y : Set (Fin n → ℝ)} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hr : RecessionCondition Y) : IsProfit Y (profit Y) := by
  intro p hp
  obtain ⟨z, hz, hmax⟩ := exists_maximizer hne hc hr hp
  exact isLUB_csSup (hne.image _) ⟨p ⬝ᵥ z, by rintro _ ⟨y, hy, rfl⟩; exact hmax y hy⟩

private theorem scale_pos {p : Fin n → ℝ} (hp : p ∈ positivePrices n)
    {t : ℝ} (ht : 0 < t) : t • p ∈ positivePrices n :=
  fun i => mul_pos ht (hp i)

/-- The profit function is continuous throughout the strictly positive orthant. -/
theorem IsProfit.continuousOn {Y : Set (Fin n → ℝ)} {π : (Fin n → ℝ) → ℝ}
    (hπ : IsProfit Y π) : ContinuousOn π (positivePrices n) := by
  have hopen : IsOpen (positivePrices n) := by
    change IsOpen {p : Fin n → ℝ | ∀ i, p i ∈ Ioi 0}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  have hconv : Convex ℝ (positivePrices n) := by
    intro p hp q hq a b ha hb hab i
    change 0 < a * p i + b * q i
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      simpa [← h, this] using hq i
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hp i)) (mul_nonneg hb (hq i).le)
  apply ConvexOn.continuousOn hopen
  refine ⟨hconv, ?_⟩
  intro p hp q hq a b ha hb hab
  apply (hπ _ (hconv hp hq ha hb hab)).2
  rintro _ ⟨y, hy, rfl⟩
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hπ _ hp).1 ⟨y, hy, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left ((hπ _ hq).1 ⟨y, hy, rfl⟩) hb)

/-- A supporting price that separates an outside point can be chosen strictly positive
when revenue is bounded in the all-ones direction. -/
theorem exists_positive_separator {Y : Set (Fin n → ℝ)} (hne : Y.Nonempty)
    (hclosed : IsClosed Y) (hconv : Convex ℝ Y) (hfree : IsLowerSet Y)
    {M : ℝ} (hM : ∀ z ∈ Y, (1 : Fin n → ℝ) ⬝ᵥ z ≤ M)
    {x : Fin n → ℝ} (hx : x ∉ Y) :
    ∃ p ∈ positivePrices n, ∃ u : ℝ, (∀ z ∈ Y, p ⬝ᵥ z ≤ u) ∧ u < p ⬝ᵥ x := by
  classical
  obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point hconv hclosed hx
  let p : Fin n → ℝ := fun i => f (Pi.single i 1)
  have repr (z : Fin n → ℝ) : p ⬝ᵥ z = f z := by
    have hz : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, apply_ite]
    conv_rhs => rw [hz, map_sum]
    simp [dotProduct, p, mul_comm]
  obtain ⟨z, hz⟩ := hne
  have hp (i : Fin n) : 0 ≤ p i := by
    by_contra! hneg
    let t := (u - f z) / (-p i)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hu z hz).le) (by linarith)
    have hle : z - t • Pi.single i (1 : ℝ) ≤ z := by
      intro j
      change z j - t * (Pi.single i (1 : ℝ) : Fin n → ℝ) j ≤ z j
      simp only [tsub_le_iff_right, le_add_iff_nonneg_right]
      apply mul_nonneg ht
      by_cases hij : j = i <;> simp [hij]
    have hh := hu _ (hfree hle hz)
    rw [map_sub, map_smul] at hh
    change f z - t * p i < u at hh
    have heq : t * (-p i) = u - f z := div_mul_cancel₀ _ (by linarith)
    linarith
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr hux) (M - (1 : Fin n → ℝ) ⬝ᵥ x)
  refine ⟨p + t • 1, fun i => ?_, u + t * M, ?_, ?_⟩
  · simpa using add_pos_of_nonneg_of_pos (hp i) ht
  · intro y hy
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, repr]
    exact add_le_add (hu y hy).le (mul_le_mul_of_nonneg_left (hM y hy) ht.le)
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, repr]
    linarith

/-- A rich set of strictly positive observed price rays recovers the technology as the
intersection of the observed profit halfspaces, specializing Aguiar, Kashaev and Allen,
Theorem 3(iii), to strictly positive observed prices. -/
theorem eq_observed_envelope {Y P : Set (Fin n → ℝ)} {π : (Fin n → ℝ) → ℝ}
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (hfree : IsLowerSet Y) (hπ : IsProfit Y π) (hP : P ⊆ positivePrices n)
    (hrich : interior (closure (priceRays P)) = positivePrices n) :
    Y = {x | ∀ p ∈ P, p ⬝ᵥ x ≤ π p} := by
  classical
  suffices Y = observedHull (fun p : P ↦ dotProductBilin ℝ ℝ p.val) (fun p ↦ π p.val) by
    simpa [observedHull, Subtype.forall] using this
  apply (eq_observedHull_iff_of_upper_bounds _ _ (fun x hx p ↦
    (hπ p.val (hP p.property)).1 ⟨x, hx, rfl⟩)).2
  intro x hout
  by_contra! hx
  have hones : (1 : Fin n → ℝ) ∈ positivePrices n := fun _ => zero_lt_one
  obtain ⟨q, hq, u, hu, hux⟩ := exists_positive_separator hne hclosed hconv hfree
    (fun z hz => (hπ 1 hones).1 ⟨z, hz, rfl⟩) hout
  have hub : π q ≤ u := (hπ q hq).2 (by rintro _ ⟨y, hy, rfl⟩; exact hu y hy)
  have hrays : priceRays P ⊆ positivePrices n := by
    rintro _ ⟨p, hp, t, ht, rfl⟩
    exact scale_pos (hP hp) ht
  have hcl : q ∈ closure (priceRays P) := interior_subset (hrich.symm ▸ hq)
  have hcont : Continuous (fun p : Fin n → ℝ => p ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  have hext : q ⬝ᵥ x ≤ π q := ContinuousWithinAt.closure_le hcl hcont.continuousWithinAt
    ((hπ.continuousOn q hq).mono hrays) (by
      rintro _ ⟨p, hp, t, ht, rfl⟩
      rw [smul_dotProduct, smul_eq_mul]
      apply (le_div_iff₀' ht).mp
      apply (hx ⟨p, hp⟩).trans
      apply (hπ p (hP hp)).2
      rintro _ ⟨y, hy, rfl⟩
      apply (le_div_iff₀' ht).mpr
      simpa only [smul_dotProduct, smul_eq_mul] using
        (hπ (t • p) (scale_pos (hP hp) ht)).1 ⟨y, hy, rfl⟩)
  linarith

/-- Aguiar, Kashaev and Allen's Theorem 3(iii), specialized at a fixed type to strictly
positive observed prices. Every admissible technology generating the observed profits
equals their common hull. -/
theorem eq_observedHull_of_recession {Y P : Set (Fin n → ℝ)} {v : P → ℝ}
    (hne : Y.Nonempty) (hc : IsClosed Y) (hconv : Convex ℝ Y) (hfree : IsLowerSet Y)
    (hr : RecessionCondition Y) (hP : P ⊆ positivePrices n)
    (hrich : interior (closure (priceRays P)) = positivePrices n)
    (hdata : AttainsReports (fun t : P => dotProductBilin ℝ ℝ t.val) v Y) :
    Y = observedHull (fun t : P => dotProductBilin ℝ ℝ t.val) v := by
  have hs := isProfit_of_recession hne hc hr
  have he (p : P) : profit Y p = v p := profit_eq_of_attainsProfit (hdata p)
  calc
    Y = _ := eq_observed_envelope hne hc hconv hfree hs hP hrich
    _ = observedHull _ v := by
      ext x
      constructor
      · intro hx p
        exact (hx p.val p.property).trans_eq (he p)
      · intro hx p hp
        exact (hx ⟨p, hp⟩).trans_eq (he ⟨p, hp⟩).symm

/-- Observed price rays dense throughout the strictly positive orthant recover a nonempty
closed convex technology with free disposal and the recession condition from attained reports.
The observed set may include prices on the boundary of the nonnegative orthant. -/
theorem eq_observedHull_of_dense_positive_rays {Y P : Set (Fin n → ℝ)} {v : P → ℝ}
    (hne : Y.Nonempty) (hc : IsClosed Y) (hconv : Convex ℝ Y) (hfree : IsLowerSet Y)
    (hr : RecessionCondition Y) (hrich : positivePrices n ⊆ closure (priceRays P))
    (hdata : AttainsReports (fun t : P ↦ dotProductBilin ℝ ℝ t.val) v Y) :
    Y = observedHull (fun t : P ↦ dotProductBilin ℝ ℝ t.val) v := by
  let Q := P ∩ positivePrices n
  have hQ : Q ⊆ positivePrices n := inter_subset_right
  have hopen : IsOpen (positivePrices n) := by
    change IsOpen {p : Fin n → ℝ | ∀ i, p i ∈ Ioi 0}
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have hrays : positivePrices n ∩ priceRays P ⊆ priceRays Q := by
    rintro q ⟨hq, p, hp, t, ht, rfl⟩
    have hpos (i : Fin n) : 0 < p i := by
      by_contra! hi
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le hi)) (hq i)
    exact ⟨p, ⟨hp, hpos⟩, t, ht, rfl⟩
  have hQrich : positivePrices n ⊆ closure (priceRays Q) := by
    intro p hp
    exact closure_mono hrays (hopen.inter_closure ⟨hp, hrich hp⟩)
  let w (p : Q) : ℝ := v ⟨p.val, p.property.1⟩
  have hobs : AttainsReports (fun t : Q ↦ dotProductBilin ℝ ℝ t.val) w Y :=
    fun p ↦ hdata ⟨p.val, p.property.1⟩
  have he := eq_observedHull_of_recession hne hc hconv hfree hr hQ ((rich_iff hQ).2 hQrich) hobs
  apply Subset.antisymm (subset_observedHull_of_attainsReports _ _ hdata)
  intro y hy
  rw [he]
  exact fun q ↦ hy ⟨q.val, q.property.1⟩

end MathEconLib.Production.RichPrices
