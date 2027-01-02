/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Optimization.ScenarioTargets

/-!
# Physical scarcity and insufficient funding

The compact set of portfolios can include procurement subject to hard caps.
A distribution over resources can rule out physical feasibility independently
of funding. Once physical feasibility is known, adding a budget row gives
a separator with strictly positive weight on money. Normalization yields
finite prices for every budget below the attained minimum.

No strict feasibility is required. The prices may depend on the rejected
budget and need not have a finite limit as it approaches the optimum.
-/

open MathEconLib.Probability

namespace MathEconLib.Optimization.Scarcity

public section

variable {I X : Type*} {K : Set X} {g : I → X → ℝ} {c : X → ℝ}

/-- With independent purchase caps, physical feasibility reduces to residual
targets. This reduction concerns quantities only, without a budget. -/
theorem capped_iff (K : Set X) (g : I → X → ℝ) (t a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∃ x ∈ K, ∃ z : I → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧
      ∀ i, t i ≤ g i x + z i) ↔ ∃ x ∈ K, ∀ i, t i - a i ≤ g i x := by
  constructor
  · rintro ⟨x, hx, z, hz, ht⟩
    exact ⟨x, hx, fun i ↦ sub_le_iff_le_add.mpr
      ((ht i).trans (add_le_add_right (hz i).2 _))⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, a, fun i ↦ ⟨ha i, le_rfl⟩, fun i ↦ sub_le_iff_le_add.mp (h i)⟩

variable [Fintype I] [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- Once some plan meets all targets, a budget fails precisely when nonnegative
prices certify a strict lower bound against every portfolio, including those
that miss targets. Surpluses enter the bound with a negative sign. -/
theorem insufficient_iff (hc : Convex ℝ K) (hk : IsCompact K)
    (cg : ∀ i, ContinuousOn (g i) K) (ag : ∀ i, ConcaveOn ℝ K (g i))
    (cc : ContinuousOn c K) (vc : ConvexOn ℝ K c) (t : I → ℝ)
    (hf : ∃ x ∈ K, ∀ i, t i ≤ g i x) (B : ℝ) :
    (¬ ∃ x ∈ K, (∀ i, t i ≤ g i x) ∧ c x ≤ B) ↔
      ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ y ∈ K,
        B < c y + ∑ i, p i * (t i - g i y) := by
  constructor
  · intro h
    obtain ⟨x, hx, ht⟩ := hf
    let u : Option I → X → ℝ := fun j ↦ j.elim (-c) g
    let r : Option I → ℝ := fun j ↦ j.elim (-B) t
    have cu : ∀ j, ContinuousOn (u j) K := by
      rintro (_ | i)
      · exact cc.neg
      · exact cg i
    have au : ∀ j, ConcaveOn ℝ K (u j) := by
      rintro (_ | i)
      · exact vc.neg
      · exact ag i
    have hn : ¬ ∃ y ∈ K, ∀ j, r j ≤ u j y := by
      rintro ⟨y, hy, hy'⟩
      exact h ⟨y, hy, fun i ↦ hy' (some i), neg_le_neg_iff.mp (hy' none)⟩
    have bad := mt (ScenarioTargets.feasible_iff_weighted ⟨x, hx⟩ hc hk cu au r).mpr hn
    push Not at bad
    obtain ⟨q, hq⟩ := bad
    have gap (y) (hy : y ∈ K) :
        B * q.pmf none < c y * q.pmf none + ∑ i, q.pmf (some i) * (t i - g i y) := by
      have hh := hq y hy
      simp only [FinDist.expect_eq_sum, smul_eq_mul, Fintype.sum_option, u, r,
        Option.elim, Pi.neg_apply] at hh
      simp only [mul_sub, Finset.sum_sub_distrib]
      linarith only [hh]
    have hpos : 0 < q.pmf none := by
      have hs : (∑ i, q.pmf (some i) * (t i - g i x)) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
          (q.nonneg _) (sub_nonpos.mpr (ht i))
      apply lt_of_le_of_ne (q.nonneg _)
      intro hz
      have hh := gap x hx
      rw [← hz] at hh
      linarith
    refine ⟨fun i ↦ q.pmf (some i) / q.pmf none,
      fun i ↦ div_nonneg (q.nonneg _) hpos.le, fun y hy ↦ ?_⟩
    apply (mul_lt_mul_iff_left₀ hpos).mp
    rw [add_mul, Finset.sum_mul]
    simpa only [mul_right_comm (_ / q.pmf none) _ (q.pmf none),
      div_mul_cancel₀ _ hpos.ne'] using gap y hy
  · rintro ⟨p, hp, hb⟩ ⟨x, hx, ht, hcost⟩
    have hs : (∑ i, p i * (t i - g i x)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (hp i) (sub_nonpos.mpr (ht i))
    linarith only [hs, hb x hx, hcost]

/-- Physical scarcity is equivalent to a uniform positive weighted shortfall.
One vector of weights rules out every plan regardless of its cost. -/
theorem impossible_iff [Nonempty I] (hne : K.Nonempty) (hc : Convex ℝ K) (hk : IsCompact K)
    (cg : ∀ i, ContinuousOn (g i) K) (ag : ∀ i, ConcaveOn ℝ K (g i)) (t : I → ℝ) :
    (¬ ∃ x ∈ K, ∀ i, t i ≤ g i x) ↔
      ∃ (q : FinDist I) (δ : ℝ), 0 < δ ∧
        ∀ y ∈ K, q.expect (fun i ↦ g i y) + δ ≤ q.expect t := by
  constructor
  · intro h
    obtain ⟨x, q, v, hx, hv, hb, _⟩ := ScenarioTargets.exists_margin_price hne hc hk cg ag t
    have hn : v < 0 := lt_of_not_ge fun h0 ↦
      h ⟨x, hx, fun i ↦ (le_add_of_nonneg_right h0).trans (hv i)⟩
    refine ⟨q, -v, neg_pos.mpr hn, fun y hy ↦ ?_⟩
    have he := hb y hy
    rw [FinDist.expect_sub] at he
    linarith
  · rintro ⟨q, δ, hd, hb⟩ ⟨x, hx, ht⟩
    linarith only [q.expect_mono t (fun i ↦ g i x) ht, hd, hb x hx]

/-- If targets are feasible, a cheapest plan exists. Every strictly smaller
budget has a finite price certificate, including at physical boundaries. -/
theorem exists_least_cost (hc : Convex ℝ K) (hk : IsCompact K)
    (cg : ∀ i, ContinuousOn (g i) K) (ag : ∀ i, ConcaveOn ℝ K (g i))
    (cc : ContinuousOn c K) (vc : ConvexOn ℝ K c) (t : I → ℝ)
    (hf : ∃ x ∈ K, ∀ i, t i ≤ g i x) :
    ∃ x ∈ K, (∀ i, t i ≤ g i x) ∧ (∀ y ∈ K, (∀ i, t i ≤ g i y) → c x ≤ c y) ∧
      ∀ B < c x, ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ y ∈ K,
        B < c y + ∑ i, p i * (t i - g i y) := by
  let F := {x : K | ∀ i, t i ≤ g i x.val}
  have closed : IsClosed F := by
    simp only [F, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (cg i).domRestrict
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have ne : F.Nonempty := by
    obtain ⟨x, hx, ht⟩ := hf
    exact ⟨⟨x, hx⟩, ht⟩
  obtain ⟨x, hx, hmin⟩ := closed.isCompact.exists_isMinOn ne cc.domRestrict.continuousOn
  have least (y) (hy : y ∈ K) (ht : ∀ i, t i ≤ g i y) : c x.val ≤ c y :=
    hmin (a := (⟨y, hy⟩ : K)) ht
  refine ⟨x.val, x.property, hx, least, fun B hB ↦
    (insufficient_iff hc hk cg ag cc vc t hf B).mp ?_⟩
  rintro ⟨y, hy, ht, hb⟩
  exact hB.not_ge ((least y hy ht).trans hb)

end

end MathEconLib.Optimization.Scarcity
