/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.AssetMarket.Pricing
public import MathEconLib.Probability.FinDist.Expect

/-!
# Stochastic discount factors in a finite market

For a law `p` the discount factor `m` gives state prices `q ω = p.pmf ω * m ω`.
This identifies the factor exactly on the support of `p`. The vectors so obtained
are precisely the state prices vanishing on null states. Strict positivity of the
factor amounts to positivity of these prices on the support.

A full-support law therefore transfers the signed and positive pricing theorems,
including the single-claim and uniqueness statements. The discount-factor equation
itself imposes no positivity assumption.

## Reference

John H. Cochrane (2005), [Asset Pricing](https://www.johnhcochrane.com/asset-pricing),
revised edition, chapter 1.
-/

@[expose] public section

namespace MathEconLib

namespace Probability.FinDist

variable {Ω : Type*} [Fintype Ω] (p : FinDist Ω)

/-- Discounted expectation as the dot product of a state price vector with a payoff. -/
theorem expect_mul_eq_dotProduct (m y : Ω → ℝ) :
    p.expect (fun ω ↦ m ω * y ω) = (p.pmf * m) ⬝ᵥ y := by
  simp only [expect_eq_sum, smul_eq_mul, dotProduct, Pi.mul_apply, mul_assoc]

/-- Multiplication by the probability mass function identifies two functions precisely
when they agree on the support. -/
theorem pmf_mul_eq_iff_eqOn_support (m n : Ω → ℝ) :
    p.pmf * m = p.pmf * n ↔ Set.EqOn m n p.support := by
  constructor
  · intro h ω hω
    have hp : 0 < p.pmf ω := (Finset.mem_filter.mp hω).2
    exact mul_left_cancel₀ hp.ne' (congrFun h ω)
  · intro he
    ext ω
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases h : p.pmf ω = 0
    · rw [h, zero_mul, zero_mul]
    · rw [he (show ω ∈ (p.support : Set Ω) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (p.nonneg ω).lt_of_ne (Ne.symm h)⟩)]

/-- Recover the density by division on the support. The value `v` can be chosen freely
away from the support. -/
theorem pmf_mul_div_of_null {q : Ω → ℝ} (hq : ∀ ω, p.pmf ω = 0 → q ω = 0) (v : Ω → ℝ) :
    p.pmf * (fun ω ↦ if p.pmf ω = 0 then v ω else q ω / p.pmf ω) = q := by
  ext ω
  rw [Pi.mul_apply]
  split
  next h => rw [h, zero_mul, hq ω h]
  next h => exact mul_div_cancel₀ _ h

/-- With full support, the density and its vector of state weights determine one another. -/
private noncomputable def weightsEquiv (hp : ∀ ω, 0 < p.pmf ω) : (Ω → ℝ) ≃ (Ω → ℝ) where
  toFun m := p.pmf * m
  invFun q ω := q ω / p.pmf ω
  left_inv m := by
    ext ω
    exact mul_div_cancel_left₀ _ (hp ω).ne'
  right_inv q := by
    ext ω
    exact mul_div_cancel₀ _ (hp ω).ne'

end Probability.FinDist

open Probability

namespace AssetMarket.Market

variable {A Ω : Type*} [Fintype A] [Fintype Ω]
    (M : Market A Ω) (p : FinDist Ω)

/-- A stochastic discount factor prices every portfolio by discounted expectation. -/
def IsSDF (m : Ω → ℝ) : Prop :=
  ∀ θ, M.cost θ = p.expect (fun ω ↦ m ω * M.delivery θ ω)

/-- Pricing by `m` is equivalent to pricing with weights `p.pmf * m` on the states. -/
theorem isSDF_iff_isStatePrice (m : Ω → ℝ) :
    M.IsSDF p m ↔ M.IsStatePrice (p.pmf * m) := by
  simp only [IsSDF, IsStatePrice, p.expect_mul_eq_dotProduct]

/-- Any state price vector vanishing on the null states yields a whole family of
discount factors, one for each choice of the off-support values. -/
theorem IsStatePrice.isSDF_of_null {M : Market A Ω} {q : Ω → ℝ} (h : M.IsStatePrice q)
    (hz : ∀ ω, p.pmf ω = 0 → q ω = 0) (v : Ω → ℝ) :
    M.IsSDF p (fun ω ↦ if p.pmf ω = 0 then v ω else q ω / p.pmf ω) := by
  rw [M.isSDF_iff_isStatePrice, p.pmf_mul_div_of_null hz]
  exact h

/-- The image consists exactly of state prices supported by `p`. -/
theorem exists_isSDF_iff :
    (∃ m, M.IsSDF p m) ↔ ∃ q, M.IsStatePrice q ∧ ∀ ω, p.pmf ω = 0 → q ω = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨_, (M.isSDF_iff_isStatePrice p m).mp hm, fun ω h ↦ ?_⟩
    rw [Pi.mul_apply, h, zero_mul]
  · rintro ⟨q, hq, hz⟩
    exact ⟨_, hq.isSDF_of_null p hz 0⟩

/-- A positive discount factor only forces strictly positive state prices on the
support. On null states the corresponding state prices must vanish. -/
theorem exists_pos_isSDF_iff :
    (∃ m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m) ↔
      ∃ q, M.IsStatePrice q ∧ (∀ ω, p.pmf ω = 0 → q ω = 0) ∧
        ∀ ω, 0 < p.pmf ω → 0 < q ω := by
  constructor
  · rintro ⟨m, hm, hp⟩
    refine ⟨_, (M.isSDF_iff_isStatePrice p m).mp hp, fun ω h ↦ ?_, fun ω h ↦ mul_pos h (hm ω)⟩
    rw [Pi.mul_apply, h, zero_mul]
  · rintro ⟨q, hq, hz, hp⟩
    refine ⟨_, fun ω ↦ ?_, hq.isSDF_of_null p hz 1⟩
    split
    · exact one_pos
    next h =>
      have h' := (p.nonneg ω).lt_of_ne (Ne.symm h)
      exact div_pos (hp ω h') h'

/-- A full-support law identifies the signed discount-factor problem with the law of
one price. -/
theorem lawOfOnePrice_iff_exists_isSDF (hp : ∀ ω, 0 < p.pmf ω) :
    M.LawOfOnePrice ↔ ∃ m, M.IsSDF p m := by
  rw [M.lawOfOnePrice_iff_exists_isStatePrice, M.exists_isSDF_iff]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, hq, fun ω h ↦ ((hp ω).ne' h).elim⟩,
    fun ⟨q, hq, _⟩ ↦ ⟨q, hq⟩⟩

/-- First fundamental theorem in discount-factor form for a full-support law. -/
theorem noArbitrage_iff_exists_pos_isSDF (hp : ∀ ω, 0 < p.pmf ω) :
    M.NoArbitrage ↔ ∃ m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m := by
  rw [M.noArbitrage_iff_exists_pos_isStatePrice, M.exists_pos_isSDF_iff]
  exact ⟨fun ⟨q, hq, he⟩ ↦ ⟨q, he, fun ω h ↦ ((hp ω).ne' h).elim, fun ω _ ↦ hq ω⟩,
    fun ⟨q, he, _, hq⟩ ↦ ⟨q, fun ω ↦ hq ω (hp ω), he⟩⟩

/-- Under the law of one price, complete markets are characterized by uniqueness of
the signed discount factor for a full-support law. -/
theorem isComplete_iff_existsUnique_isSDF (hp : ∀ ω, 0 < p.pmf ω) (h : M.LawOfOnePrice) :
    M.IsComplete ↔ ∃! m, M.IsSDF p m :=
  (M.isComplete_iff_existsUnique_isStatePrice h).trans
    ((p.weightsEquiv hp).existsUnique_congr (M.isSDF_iff_isStatePrice p)).symm

/-- Second fundamental theorem in discount-factor form for a full-support law. -/
theorem isComplete_iff_existsUnique_pos_isSDF (hp : ∀ ω, 0 < p.pmf ω) (h : M.NoArbitrage) :
    M.IsComplete ↔ ∃! m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m := by
  rw [M.isComplete_iff_existsUnique_pos_isStatePrice h]
  symm
  refine (p.weightsEquiv hp).existsUnique_congr fun m ↦ ?_
  refine and_congr ?_ (M.isSDF_iff_isStatePrice p m)
  exact forall_congr' fun ω ↦ (mul_pos_iff_of_pos_left (hp ω)).symm

/-- Under no arbitrage and full support, exactly the marketed claims have the same
discounted expectation under every strictly positive discount factor. -/
theorem mem_marketed_iff_forall_pos_isSDF_eq (hp : ∀ ω, 0 < p.pmf ω) (h : M.NoArbitrage)
    (y : Ω → ℝ) :
    y ∈ M.marketed ↔ ∀ m n, (∀ ω, 0 < m ω) → M.IsSDF p m →
      (∀ ω, 0 < n ω) → M.IsSDF p n →
      p.expect (fun ω ↦ m ω * y ω) = p.expect (fun ω ↦ n ω * y ω) := by
  constructor
  · rintro ⟨θ, rfl⟩ m n _ hm _ hn
    exact (hm θ).symm.trans (hn θ)
  · intro he
    refine (M.mem_marketed_iff_forall_pos_isStatePrice_eq
      (M.noArbitrage_iff_exists_pos_isStatePrice.mp h) y).mpr ?_
    intro q r hq hq' hr hr'
    obtain ⟨m, rfl⟩ := (p.weightsEquiv hp).surjective q
    obtain ⟨n, rfl⟩ := (p.weightsEquiv hp).surjective r
    have hm : ∀ ω, 0 < m ω := fun ω ↦ (mul_pos_iff_of_pos_left (hp ω)).mp (hq ω)
    have hn : ∀ ω, 0 < n ω := fun ω ↦ (mul_pos_iff_of_pos_left (hp ω)).mp (hr ω)
    have he' := he m n hm ((M.isSDF_iff_isStatePrice p m).mpr hq') hn
      ((M.isSDF_iff_isStatePrice p n).mpr hr')
    rw [p.expect_mul_eq_dotProduct, p.expect_mul_eq_dotProduct] at he'
    exact he'

/-- If a bond pays one, its price equals the mean discount factor. -/
theorem IsSDF.cost_eq_expect_of_delivery_one {M : Market A Ω} {m : Ω → ℝ}
    (h : M.IsSDF p m) {θ : A → ℝ} (he : M.delivery θ = 1) : M.cost θ = p.expect m := by
  simpa [he] using h θ

/-- On any null state one can increase a factor there, keeping the pricing equation
and all on-support values. This preserves strict positivity when present. -/
theorem IsSDF.exists_ne_of_null {M : Market A Ω} {p : FinDist Ω} {m : Ω → ℝ}
    (hm : M.IsSDF p m) {ω : Ω} (hω : p.pmf ω = 0) :
    ∃ n, M.IsSDF p n ∧ Set.EqOn m n p.support ∧ m ≤ n ∧ m ≠ n := by
  let n := fun i ↦ if p.pmf i = 0 then m i + 1 else m i
  have he : Set.EqOn m n p.support := by
    intro i hi
    have hp : 0 < p.pmf i := (Finset.mem_filter.mp hi).2
    exact (ite_eq_right hp.ne').symm
  refine ⟨n, ?_, he, ?_, ?_⟩
  · rw [M.isSDF_iff_isStatePrice, ← (p.pmf_mul_eq_iff_eqOn_support m n).mpr he]
    exact (M.isSDF_iff_isStatePrice p m).mp hm
  · intro i
    unfold n
    split
    · exact le_add_of_nonneg_right zero_le_one
    · exact le_rfl
  · intro h
    have heq : m ω = m ω + 1 := (congrFun h ω).trans (ite_eq_left hω)
    exact (lt_add_one (m ω)).ne heq

/-- Pointwise uniqueness of a positive discount factor forces full support, no
arbitrage and completeness, and these three conditions suffice. -/
theorem existsUnique_pos_isSDF_iff :
    (∃! m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m) ↔
      (∀ ω, 0 < p.pmf ω) ∧ M.NoArbitrage ∧ M.IsComplete := by
  constructor
  · intro h
    have hp (ω) : 0 < p.pmf ω := by
      by_contra! h'
      obtain ⟨m, ⟨hm, hM⟩⟩ := h.exists
      obtain ⟨n, hn, _, hle, hne⟩ := hM.exists_ne_of_null (le_antisymm h' (p.nonneg ω))
      exact hne (h.unique ⟨hm, hM⟩ ⟨fun i ↦ (hm i).trans_le (hle i), hn⟩)
    have hna := (M.noArbitrage_iff_exists_pos_isSDF p hp).mpr h.exists
    exact ⟨hp, hna, (M.isComplete_iff_existsUnique_pos_isSDF p hp hna).mpr h⟩
  · rintro ⟨hp, hna, hc⟩
    exact (M.isComplete_iff_existsUnique_pos_isSDF p hp hna).mp hc

/-- The signed version of pointwise uniqueness characterizes full support, the law of
one price and completeness. -/
theorem existsUnique_isSDF_iff :
    (∃! m, M.IsSDF p m) ↔ (∀ ω, 0 < p.pmf ω) ∧ M.LawOfOnePrice ∧ M.IsComplete := by
  constructor
  · intro h
    have hp (ω) : 0 < p.pmf ω := by
      by_contra! h'
      obtain ⟨m, hm⟩ := h.exists
      obtain ⟨_, hn, _, _, hne⟩ := hm.exists_ne_of_null (le_antisymm h' (p.nonneg ω))
      exact hne (h.unique hm hn)
    have hl := (M.lawOfOnePrice_iff_exists_isSDF p hp).mpr h.exists
    exact ⟨hp, hl, (M.isComplete_iff_existsUnique_isSDF p hp hl).mpr h⟩
  · rintro ⟨hp, hl, hc⟩
    exact (M.isComplete_iff_existsUnique_isSDF p hp hl).mp hc

end AssetMarket.Market

end MathEconLib
