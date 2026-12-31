/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.Stiemke
public import MathEconLib.ForMathlib.Analysis.Convex.PositiveValuation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-!
# Two finite state-price criteria with a normalized cash asset

Strictly positive state prices characterize ordinary no arbitrage, already
proved by Raphael Coelho in Stiemke.lean. Nonnegative state prices instead
exclude uniformly positive terminal payoffs at nonpositive initial cost.

A cash asset of price one that delivers one in every state converts a
nonpositive-cost gain into a zero-cost gain. The weaker state-price
criterion is obtained by applying the existing Stiemke theorem to the
annihilator of the net-delivery subspace, not by reproving separation.

No prior probability or completeness is required. In particular a
zero-price claim in only one state can be an ordinary arbitrage while
the weaker criterion still holds.
-/

@[expose] public noncomputable section

namespace MathEconLib.AssetPricing.CashStatePrices

open Finset

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

private def annihilator (S : Submodule ℝ (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {q | ∀ x ∈ S, q ⬝ᵥ x = 0}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro a b ha hb x hx
    rw [add_dotProduct, ha x hx, hb x hx, add_zero]
  smul_mem' := by
    intro t a ha x hx
    rw [smul_dotProduct, ha x hx, smul_zero]

private theorem exists_nonneg_annihilating (S : Submodule ℝ (ι → ℝ))
    (h : ∀ x ∈ S, ¬ ∀ i, 0 < x i) :
    ∃ q : ι → ℝ, 0 ≤ q ∧ q ≠ 0 ∧ ∀ x ∈ S, q ⬝ᵥ x = 0 := by
  classical
  let W := annihilator S
  have hn : ¬ ∀ q ∈ W, 0 ≤ q → q = 0 := by
    intro hW
    obtain ⟨x, hx, hxW⟩ := W.exists_pos_dotProduct_eq_zero_iff.mpr hW
    have hxS : x ∈ S := by
      by_contra hmem
      obtain ⟨q, hq, hqx⟩ := S.exists_dotProduct_eq_of_notMem hmem 0 1
      have hqW : q ∈ W := by
        change ∀ y ∈ S, q ⬝ᵥ y = 0
        intro y hy
        rw [hq y hy, zero_dotProduct]
      have hz := hxW q hqW
      rw [dotProduct_comm, hqx] at hz
      norm_num at hz
    exact h x hxS hx
  push Not at hn
  obtain ⟨q, hqW, hq, hne⟩ := hn
  exact ⟨q, hq, hne, hqW⟩

private def netDelivery (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ)) :
    E →ₗ[ℝ] (ι → ℝ) :=
  D - (LinearMap.toSpanSingleton ℝ (ι → ℝ) 1).comp c

omit [Fintype ι] in
private theorem netDelivery_apply (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ)) (x : E) :
    netDelivery c D x = D x - c x • (1 : ι → ℝ) := rfl

/-- Under a normalized cash asset, a nonnegative normalized state-price
vector exists exactly when no nonpositive-cost portfolio delivers a
strictly positive amount in every state. -/
theorem nonneg_prices_iff_no_uniform_gain (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (b : E) (hc : c b = 1) (hD : D b = 1) :
    (∃ q : ι → ℝ, 0 ≤ q ∧ (∑ i, q i) = 1 ∧ ∀ x, c x = q ⬝ᵥ D x) ↔
      ∀ x, c x ≤ 0 → ¬ ∀ i, 0 < D x i := by
  classical
  constructor
  · rintro ⟨q, hq, hsum, hprice⟩ x hcx hDx
    have hi : ∃ i, 0 < q i := by
      by_contra! hn
      have hz : ∀ i, q i = 0 := fun i => le_antisymm (hn i) (hq i)
      simp [hz] at hsum
    obtain ⟨i, hi⟩ := hi
    have hp : 0 < q ⬝ᵥ D x := by
      unfold dotProduct
      exact (mul_pos hi (hDx i)).trans_le
        (single_le_sum (fun j _ => mul_nonneg (hq j) (hDx j).le) (mem_univ i))
    rw [← hprice x] at hp
    exact hcx.not_gt hp
  · intro hno
    let G := netDelivery c D
    let S := LinearMap.range G
    have hs : ∀ y ∈ S, ¬ ∀ i, 0 < y i := by
      rintro y ⟨x, rfl⟩ hx
      let z := x - c x • b
      have hcz : c z = 0 := by
        simp [z, hc, smul_eq_mul]
      have hdz : D z = G x := by
        rw [show G x = D x - c x • (1 : ι → ℝ) from netDelivery_apply c D x]
        simp [z, hD]
      exact hno z hcz.le (fun i => by rw [hdz]; exact hx i)
    obtain ⟨q, hq, hqne, hAnn⟩ := exists_nonneg_annihilating S hs
    let s : ℝ := ∑ i, q i
    have hsum_pos : 0 < s := by
      by_contra! hle
      have hzero : ∑ i, q i = 0 :=
        le_antisymm hle (sum_nonneg fun i _ => hq i)
      exact hqne ((Fintype.sum_eq_zero_iff_of_nonneg hq).mp hzero)
    let p := s⁻¹ • q
    have hp : 0 ≤ p := fun i => mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hq i)
    have hps : ∑ i, p i = 1 := by
      change ∑ i, s⁻¹ * q i = 1
      rw [← mul_sum]
      exact inv_mul_cancel₀ hsum_pos.ne'
    refine ⟨p, hp, hps, ?_⟩
    intro x
    have hzero : q ⬝ᵥ G x = 0 := hAnn _ ⟨x, rfl⟩
    have hpzero : p ⬝ᵥ G x = 0 := by
      change (s⁻¹ • q) ⬝ᵥ G x = 0
      rw [smul_dotProduct, hzero, smul_zero]
    have hid : p ⬝ᵥ G x = p ⬝ᵥ D x - (∑ i, p i) * c x := by
      rw [show G x = D x - c x • (1 : ι → ℝ) from netDelivery_apply c D x]
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.one_apply, mul_one, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hid, hps, one_mul] at hpzero
    linarith

/-- Strictly positive state prices characterize the ordinary, stronger
absence of arbitrage. Only the normalization is added to Coelho's existing
linear FTAP; the economic proof is not duplicated. -/
theorem pos_prices_iff_no_arbitrage (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (b : E) (hc : c b = 1) (hD : D b = 1) :
    (∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧ ∀ x, c x = q ⬝ᵥ D x) ↔
      ∀ x, c x ≤ 0 → 0 ≤ D x → c x = 0 ∧ D x = 0 := by
  constructor
  · rintro ⟨q, hq, _, hprice⟩
    exact (c.exists_pos_dotProduct_comp_iff D).mp ⟨q, hq, hprice⟩
  · intro hno
    obtain ⟨q, hq, hprice⟩ := (c.exists_pos_dotProduct_comp_iff D).mpr hno
    refine ⟨q, hq, ?_, hprice⟩
    have hb := hprice b
    rw [hc, hD] at hb
    simpa [dotProduct] using hb.symm

omit [Fintype ι] in
/-- The weaker criterion still excludes a strictly negative initial cost
with nonnegative delivery: invest the receipt in the normalized cash asset. -/
theorem no_negative_cost_nonneg_delivery (c : E →ₗ[ℝ] ℝ) (D : E →ₗ[ℝ] (ι → ℝ))
    (b : E) (hc : c b = 1) (hD : D b = 1)
    (hno : ∀ x, c x ≤ 0 → ¬ ∀ i, 0 < D x i) (x : E)
    (hcx : c x < 0) (hx : 0 ≤ D x) : False := by
  let y := x - c x • b
  have hcy : c y = 0 := by simp [y, hc, smul_eq_mul]
  apply hno y hcy.le
  intro i
  have hpay : D y i = D x i - c x := by
    simp [y, hD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hpay]
  have hi : 0 ≤ D x i := hx i
  exact sub_pos.mpr (lt_of_lt_of_le hcx hi)

end MathEconLib.AssetPricing.CashStatePrices
