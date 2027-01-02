/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Optimization.Scarcity

/-!
# Productivity gains and the price of meeting joint targets

A technology multiplies every output by the same factor `1 + r`. The best
simultaneous coverage ratio determines the minimum gain. A single law on
the target rows rules out every smaller gain, even after the planner changes
the mix of activities.

The fee calculation takes the gross benefit of meeting the targets and the
net payoff of the best fallback as inputs in the same units as cost.
-/

open MathEconLib.Probability

namespace MathEconLib.Optimization.ProductivityGain

public section

variable {I X : Type*} [Fintype I] {K : Set X} {g : I → X → ℝ} {t : I → ℝ}

/-- An attaining portfolio and a matching weighted upper bound on coverage. -/
structure Coverage (K : Set X) (g : I → X → ℝ) (t : I → ℝ)
    (x : X) (q : FinDist I) (m : ℝ) : Prop where
  mem : x ∈ K
  lower : ∀ i, m ≤ g i x / t i
  upper : ∀ y ∈ K, q.expect (fun i ↦ g i y / t i) ≤ m

variable {x : X} {q : FinDist I} {m : ℝ}

/-- The same portfolio works for every sufficient proportional gain. -/
theorem attainable_iff (h : Coverage K g t x q m) (ht : ∀ i, 0 < t i)
    {r : ℝ} (hr : 0 ≤ r) :
    (∃ y ∈ K, ∀ i, t i ≤ (1 + r) * g i y) ↔ 1 ≤ (1 + r) * m := by
  have hp : 0 < 1 + r := by linarith
  have row (i : I) (y : X) :
      t i ≤ (1 + r) * g i y ↔ 1 / (1 + r) ≤ g i y / t i := by
    rw [le_div_iff₀ (ht i), div_mul_eq_mul_div, one_mul, div_le_iff₀ hp, mul_comm (g i y)]
  rw [mul_comm (1 + r) m, ← div_le_iff₀ hp]
  constructor
  · rintro ⟨y, hy, hty⟩
    have he := q.expect_mono (fun _ ↦ 1 / (1 + r)) (fun i ↦ g i y / t i)
      (fun i ↦ (row i y).mp (hty i))
    rw [FinDist.expect_const] at he
    exact he.trans (h.upper y hy)
  · exact fun hm ↦ ⟨x, h.mem, fun i ↦ (row i x).mpr (hm.trans (h.lower i))⟩

/-- Positive coverage gives a sharp threshold, truncated at zero for targets
already met. If coverage is nonpositive, no finite nonnegative gain suffices. -/
theorem threshold (h : Coverage K g t x q m) (ht : ∀ i, 0 < t i)
    {r : ℝ} (hr : 0 ≤ r) :
    (∃ y ∈ K, ∀ i, t i ≤ (1 + r) * g i y) ↔
      0 < m ∧ max 0 (1 / m - 1) ≤ r := by
  rw [attainable_iff h ht hr, max_le_iff, and_iff_right hr]
  by_cases hm : 0 < m
  · rw [and_iff_right hm, sub_le_iff_le_add, div_le_iff₀ hm, add_comm r]
  · have hn := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 + r) (le_of_not_gt hm)
    exact iff_of_false (by linarith) (fun h' ↦ hm h'.1)

variable [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]

/-- The best simultaneous coverage is attained and certified by resource weights. -/
theorem exists_coverage [Nonempty I] (hne : K.Nonempty) (hc : Convex ℝ K)
    (hk : IsCompact K) (cg : ∀ i, ContinuousOn (g i) K)
    (ag : ∀ i, ConcaveOn ℝ K (g i)) (ht : ∀ i, 0 < t i) :
    ∃ x q m, Coverage K g t x q m := by
  let u := fun i y ↦ g i y / t i
  have cu (i) : ContinuousOn (u i) K := (cg i).div_const _
  have au (i) : ConcaveOn ℝ K (u i) := by
    simpa only [u, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      ConcaveOn.smul (inv_nonneg.mpr (ht i).le) (ag i)
  obtain ⟨y, d, v, hy, hv, hd, _⟩ :=
    ScenarioTargets.exists_margin_price hne hc hk cu au (fun _ ↦ 0)
  exact ⟨y, d, v, hy, by simpa using hv, by simpa using hd⟩

/-- At a specified feasible gain the fee ceiling is attained by a least-cost
implementation. A nonnegative fee is justified exactly up to this ceiling.
A negative ceiling excludes even a zero fee. -/
theorem exists_break_even (hc : Convex ℝ K) (hk : IsCompact K)
    (cg : ∀ i, ContinuousOn (g i) K) (ag : ∀ i, ConcaveOn ℝ K (g i))
    {c : X → ℝ} (cc : ContinuousOn c K) (vc : ConvexOn ℝ K c)
    {r : ℝ} (hr : 0 ≤ r) (hf : ∃ y ∈ K, ∀ i, t i ≤ (1 + r) * g i y)
    (value fallback : ℝ) :
    ∃ y ∈ K, (∀ i, t i ≤ (1 + r) * g i y) ∧
      (∀ z ∈ K, (∀ i, t i ≤ (1 + r) * g i z) → c y ≤ c z) ∧
      ∀ fee : ℝ, (∃ z ∈ K, (∀ i, t i ≤ (1 + r) * g i z) ∧
        fallback ≤ value - c z - fee) ↔ fee ≤ value - fallback - c y := by
  let u := fun i z ↦ (1 + r) * g i z
  have cu (i) : ContinuousOn (u i) K := continuousOn_const.mul (cg i)
  have au (i) : ConcaveOn ℝ K (u i) :=
    ConcaveOn.smul (by linarith : 0 ≤ 1 + r) (ag i)
  obtain ⟨y, hy, hty, hmin, _⟩ := Scarcity.exists_least_cost hc hk cu au cc vc t hf
  refine ⟨y, hy, hty, hmin, fun fee ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, htz, hpay⟩
    linarith only [hmin z hz htz, hpay]
  · exact fun hfee ↦ ⟨y, hy, hty, by linarith⟩

omit [Fintype I] [AddCommGroup X] [Module ℝ X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- Choose the gain and portfolio together. The continuous surplus can include
gain-dependent benefits, implementation costs and the technology supplier's
tariff. Its maximum less the fallback is the ceiling on an additional fixed
fee. No convexity of the tariff is required. -/
theorem exists_best_upgrade (hk : IsCompact K) (cg : ∀ i, ContinuousOn (g i) K)
    (R : ℝ) (hf : ∃ y ∈ K, ∀ i, t i ≤ (1 + R) * g i y) (hR : 0 ≤ R)
    (surplus : ℝ × X → ℝ) (hs : ContinuousOn surplus (Set.Icc 0 R ×ˢ K))
    (fallback : ℝ) :
    ∃ a ∈ Set.Icc 0 R ×ˢ K, (∀ i, t i ≤ (1 + a.1) * g i a.2) ∧
      ∀ fee : ℝ, (∃ b ∈ Set.Icc 0 R ×ˢ K, (∀ i, t i ≤ (1 + b.1) * g i b.2) ∧
        fallback ≤ surplus b - fee) ↔ fee ≤ surplus a - fallback := by
  let D := Set.Icc 0 R ×ˢ K
  let F := {a : D | ∀ i, t i ≤ (1 + a.val.1) * g i a.val.2}
  have closed : IsClosed F := by
    simp only [F, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have hg : Continuous (fun a : D ↦ g i a.val.2) :=
      (cg i).comp_continuous (continuous_snd.comp continuous_subtype_val) (fun a ↦ a.2.2)
    exact isClosed_le continuous_const
      ((continuous_const.add (continuous_fst.comp continuous_subtype_val)).mul hg)
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod hk)
  have ne : F.Nonempty := by
    obtain ⟨y, hy, hty⟩ := hf
    exact ⟨⟨(R, y), ⟨hR, le_rfl⟩, hy⟩, hty⟩
  obtain ⟨a, ha, hmax⟩ := closed.isCompact.exists_isMaxOn ne hs.domRestrict.continuousOn
  refine ⟨a.val, a.property, ha, fun fee ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨b, hb, htb, hpay⟩
    have hle : surplus b ≤ surplus a.val := hmax (a := (⟨b, hb⟩ : D)) htb
    linarith
  · exact fun hfee ↦ ⟨a.val, a.property, ha, by linarith⟩

end

end MathEconLib.Optimization.ProductivityGain
