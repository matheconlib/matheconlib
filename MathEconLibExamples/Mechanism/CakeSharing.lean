/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Mechanism.Core.SolutionConcepts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# A welfare limit for truthful public cake sharing

Two agents report approval sets. Both can use the entire selected set and value its
overlap with their true approval set, without transfers. Reports and outcomes are
nonempty finite unions of nondegenerate closed subintervals of the unit interval.

Start with opposite halves. If the first agent also approves the entire old outcome,
reporting the old half still secures that outcome. Dominant-strategy truthfulness thus
limits how much the second agent can receive at the enlarged profile.

This example treats only the weak-budget upper bound on the minimum **raw** utility.
It compares with every feasible public set, constructing comparison sets for the two
profiles rather than assuming the source's formula for the optimum. It does not address
shares normalized by demand, or construct the positive rule for MathOverflow 386375.

## References

Yuanhongde Wang (2026), *Non-Excludable Truthful Cake Sharing Beyond Position-Obliviousness:
Polynomial-Time Realization, Strictness Boundaries, and Welfare Separation*, preprint,
Theorem T4 (egalitarian upper bound), [DOI](https://doi.org/10.5281/zenodo.24920768).
Adapted from the author's existing Lean proof `egalitarian_universal_upper_bound` in
[`lean/CakeSharingTheorems.lean`](https://github.com/zianyan233/truthful-nonexcludable-cake-sharing).
-/

namespace MathEconLib.Examples.Mechanism.CakeSharing

open MathEconLib.Mechanism MeasureTheory Set

-- The same domain serves as the report space and the public outcome space.
private abbrev Piece := {S : Set ℝ // ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧
  (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧ S = ⋃ p ∈ s, Icc p.1 p.2}
local notation "cake" => (volume.restrict (Icc (0 : ℝ) 1))
local notation "len" => Measure.real cake
local notation "L" => Icc (0 : ℝ) (1 / 2)
local notation "R" => Icc (1 / 2 : ℝ) 1

private instance : IsFiniteMeasure cake := ⟨by simp [Real.volume_Icc]⟩

private theorem measurable (A : Piece) : MeasurableSet A.val := by
  obtain ⟨S, s, _, _, rfl⟩ := A
  exact MeasurableSet.biUnion s.finite_toSet.countable fun _ _ ↦ measurableSet_Icc

private theorem interval_length {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    len (Icc a b) = b - a := by
  rw [measureReal_restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc ha hb),
    Real.volume_real_Icc_of_le hab]

private theorem right_length : len R = 1 / 2 := by
  rw [interval_length (by norm_num) (by norm_num) le_rfl]
  norm_num

private theorem midpoint_null : len (L ∩ R) = 0 := by
  rw [Icc_inter_Icc_eq_singleton (by norm_num) (by norm_num)]
  simp [measureReal_def]

-- Attach the right-hand part of A to a crossing interval. A component ending
-- exactly at the midpoint contributes at most a point already in the interval.
private theorem crossing (A : Piece) {a b : ℝ} (ha : 0 ≤ a) (hal : a ≤ 1 / 2)
    (hbr : 1 / 2 < b) (hb : b ≤ 1) :
    ∃ W : Piece, W.val = Icc a b ∪ (A.val ∩ R) := by
  classical
  obtain ⟨S, s, _, hs, rfl⟩ := A
  let t := (s.filter fun p ↦ 1 / 2 < p.2).image fun p ↦ (max (1 / 2) p.1, p.2)
  refine ⟨⟨_, insert (a, b) t, Finset.insert_nonempty .., ?_, ?_⟩, rfl⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨ha, hal.trans_lt hbr, hb⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hs q hm).1.trans (le_max_right ..), max_lt hq (hs q hm).2.1, (hs q hm).2.2⟩
  · ext x
    simp only [mem_union, mem_inter_iff, mem_iUnion, mem_Icc, Finset.mem_insert]
    constructor
    · rintro (h | ⟨⟨p, hp, h⟩, hx⟩)
      · exact ⟨(a, b), Or.inl rfl, h⟩
      by_cases hq : 1 / 2 < p.2
      · exact ⟨_, Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hq⟩)),
          max_le hx.1 h.1, h.2⟩
      · exact ⟨(a, b), Or.inl rfl, hal.trans hx.1, h.2.trans ((not_lt.mp hq).trans hbr.le)⟩
    · rintro ⟨p, rfl | hp, h⟩
      · exact Or.inl h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hm := (Finset.mem_filter.mp hq).1
      exact Or.inr ⟨⟨q, hm, (le_max_right ..).trans h.1, h.2⟩,
        (le_max_left ..).trans h.1, h.2.trans (hs q hm).2.2⟩

-- Fill a prescribed amount of the right half outside the first agent's approval.
private theorem fill_right (A : Piece) {d : ℝ} (hd : 0 < d)
    (hcap : d + len (A.val ∩ R) ≤ 1 / 2) :
    ∃ b ∈ Ioc (1 / 2 : ℝ) 1, len (Icc (1 / 2) b \ A.val) = d := by
  let F := fun b : ℝ ↦ len (Icc (1 / 2) b \ A.val)
  have hc : ContinuousOn F R := by
    have hi : IntegrableOn (fun _ ↦ (1 : ℝ)) R (Measure.restrict cake A.valᶜ) :=
      integrableOn_const (by finiteness)
    simpa only [F, setIntegral_one_eq_measureReal, measureReal_restrict_apply measurableSet_Icc,
      sdiff_eq] using intervalIntegral.continuousOn_primitive_Icc hi
  have hstart : F (1 / 2) = 0 := by
    apply measureReal_mono_null sdiff_subset
    simp [measureReal_def]
  have hend : d ≤ F 1 := by
    have h : F 1 + len (R ∩ A.val) = len R := measureReal_sdiff_add_inter (measurable A)
    rw [right_length, inter_comm] at h
    linarith
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hc
    (show d ∈ Icc (F (1 / 2)) (F 1) from ⟨hstart.le.trans hd.le, hend⟩)
  exact ⟨b, ⟨hb.1.lt_of_ne (fun h ↦ hd.ne (hstart.symm.trans (h ▸ he))), hb.2⟩, he⟩

private noncomputable def leftHalf : Piece :=
  ⟨L, {(0, 1 / 2)}, by simp, by norm_num, by simp⟩

private noncomputable def rightHalf : Piece :=
  ⟨R, {(1 / 2, 1)}, by simp, by norm_num, by simp⟩

private noncomputable def enlarge (Y : Piece) : Piece := by
  classical
  refine ⟨L ∪ Y.val, ?_⟩
  obtain ⟨S, s, _, hs, rfl⟩ := Y
  refine ⟨insert (0, 1 / 2) s, Finset.insert_nonempty .., ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · norm_num
    exact hs p hp
  · simp

-- At (A,R) take the entire overlap, then add equal amounts on the two sides.
-- This is a lower bound by an actual legal outcome, not a postulated optimum.
private theorem comparison (A : Piece) (hL : L ⊆ A.val) {ε : ℝ}
    (hcap : len (A.val ∩ R) < ε) :
    ∃ W : Piece, len W.val ≤ ε ∧
      min (1 / 2) ((ε + len (A.val ∩ R)) / 2) ≤
        min (len (W.val ∩ A.val)) (len (W.val ∩ R)) := by
  let C := A.val ∩ R
  let t := min (1 / 2) ((ε + len C) / 2)
  have ht : t ≤ 1 / 2 := min_le_left ..
  have ht' : t ≤ (ε + len C) / 2 := min_le_right ..
  have hc : len C ≤ 1 / 2 := (measureReal_mono inter_subset_right).trans right_length.le
  change len C < ε at hcap
  rcases hc.eq_or_lt with he | hlt
  · refine ⟨rightHalf, ?_⟩
    change len R ≤ ε ∧ t ≤ min (len (R ∩ A.val)) (len (R ∩ R))
    rw [inter_comm R, inter_self, right_length]
    exact ⟨he ▸ hcap.le, le_min (ht.trans he.ge) ht⟩
  have hlt : len C < t := lt_min hlt (by linarith)
  let d := t - len C
  have hd : 0 < d := sub_pos.mpr hlt
  have hsum : d + len C = t := sub_add_cancel ..
  obtain ⟨b, hb, hv⟩ := fill_right A hd (hsum.le.trans ht)
  let a := 1 / 2 - d
  have ha : 0 ≤ a := by
    have hn : 0 ≤ len C := measureReal_nonneg
    dsimp [a]
    linarith
  have hal : a ≤ 1 / 2 := sub_le_self _ hd.le
  obtain ⟨W, hw⟩ := crossing A ha hal hb.1 hb.2
  let U := Icc a (1 / 2)
  let V := Icc (1 / 2) b \ A.val
  have hu : len U = d := by
    rw [interval_length ha hal (by norm_num)]
    dsimp [a]
    ring
  have hul : U ⊆ L := Icc_subset_Icc ha le_rfl
  have hvr : V ⊆ R := sdiff_subset.trans (Icc_subset_Icc le_rfl hb.2)
  have hsplit : W.val = (U ∪ C) ∪ V := by
    rw [hw, ← Icc_union_Icc_eq_Icc hal hb.1.le]
    dsimp [U, C, V]
    have hsub : Icc (1 / 2) b ⊆ R := Icc_subset_Icc le_rfl hb.2
    grind
  have huc : len (U ∪ C) = t := by
    have hzero : len (U ∩ C) = 0 :=
      measureReal_mono_null (inter_subset_inter hul inter_subset_right) midpoint_null
    have heq : len (U ∪ C) + len (U ∩ C) = len U + len C :=
      measureReal_union_add_inter ((measurable A).inter measurableSet_Icc)
    rwa [hzero, add_zero, hu, hsum] at heq
  have hcv : len (C ∪ V) = t := by
    have hdis : Disjoint C V := disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.1
    rw [measureReal_union hdis (measurableSet_Icc.diff (measurable A)), add_comm, hv, hsum]
  refine ⟨W, ?_, le_min ?_ ?_⟩
  · rw [hsplit]
    apply (measureReal_union_le _ _).trans
    change len (U ∪ C) + len V ≤ ε
    rw [huc, hv]
    linarith
  · rw [hsplit]
    exact huc.ge.trans (measureReal_mono (subset_inter subset_union_left
      (union_subset (hul.trans hL) inter_subset_left)))
  · rw [hsplit]
    exact hcv.ge.trans (measureReal_mono (subset_inter
      (union_subset_union subset_union_right Subset.rfl) (union_subset inter_subset_right hvr)))

-- Only the part in the intersection can be counted twice.
private theorem payoff_sum (A Y : Piece) :
    len (Y.val ∩ A.val) + len (Y.val ∩ R) ≤ len Y.val + len (A.val ∩ R) := by
  rw [← measureReal_union_add_inter ((measurable Y).inter measurableSet_Icc)]
  exact add_le_add (measureReal_mono (union_subset inter_subset_left inter_subset_left))
    (measureReal_mono fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩)

private theorem factor_bound {ε α : ℝ} (hε : 0 < ε) (hα : 0 ≤ α)
    (h : α * min (1 / 2) ((ε + α * (ε / 2)) / 2) ≤ ε - α * (ε / 2)) :
    α ≤ max (2 * (Real.sqrt 2 - 1)) (2 * ε / (1 + ε)) := by
  rcases le_total (1 / 2) ((ε + α * (ε / 2)) / 2) with hmin | hmin
  · rw [min_eq_left hmin] at h
    apply le_trans _ (le_max_right ..)
    rw [le_div_iff₀ (by linarith : 0 < 1 + ε)]
    linarith
  · rw [min_eq_right hmin] at h
    apply le_trans _ (le_max_left ..)
    have hsq : (α + 2) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      have hp : ε * (α ^ 2 + 4 * α - 4) ≤ 0 := by linarith only [h]
      have := nonpos_of_mul_nonpos_right hp hε
      nlinarith only [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.sqrt_nonneg 2]

/-- T4 (egalitarian upper bound). If a truthful, transfer-free two-agent mechanism
spends at most `ε` and guarantees a nonnegative factor `α` against every feasible
alternative at every profile, then `α` is bounded strictly below one. The two
entries in each minimum are the agents' values for the same public outcome. -/
public theorem egalitarian_bound_of_isDSIC {ε α : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hα : 0 ≤ α) :
    let D := {S : Set ℝ // ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧
      (∀ p ∈ s, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧ S = ⋃ p ∈ s, Icc p.1 p.2}
    let E : QuasilinearEnvironment Bool (fun _ ↦ D) D :=
      QuasilinearEnvironment.ofPrivate fun _ A Y ↦ len (Y.val ∩ A.val)
    ∀ M : DirectMechanism Bool (fun _ ↦ D) D,
      (∀ i r, M.transfer i r = 0) →
      DirectMechanism.IsDSIC E M →
      (∀ r, len (M.outcome r).val ≤ ε) →
      (∀ θ (W : D), len W.val ≤ ε →
        α * min (E.value false θ W) (E.value true θ W) ≤
          min (E.value false θ (M.outcome θ)) (E.value true θ (M.outcome θ))) →
      α ≤ max (2 * (Real.sqrt 2 - 1)) (2 * ε / (1 + ε)) ∧
        max (2 * (Real.sqrt 2 - 1)) (2 * ε / (1 + ε)) < 1 := by
  intro D E M hzero hdsic hbudget happrox
  refine ⟨factor_bound hε hα ?_, max_lt ?_ ?_⟩
  · rcases hα.eq_or_lt with he | hpos
    · rw [← he]
      simpa using hε.le
    -- Evaluate the guarantee with the second agent fixed at the right half.
    have guarantee (r : Bool → Piece) (hr : r true = rightHalf) (hl : L ⊆ (r false).val)
        (hc : len ((r false).val ∩ R) < ε) :
        α * min (1 / 2) ((ε + len ((r false).val ∩ R)) / 2) ≤
          min (len ((M.outcome r).val ∩ (r false).val)) (len ((M.outcome r).val ∩ R)) := by
      obtain ⟨W, hw, hgood⟩ := comparison (r false) hl hc
      have h := happrox r W hw
      change α * min (len (W.val ∩ (r false).val)) (len (W.val ∩ (r true).val)) ≤
        min (len ((M.outcome r).val ∩ (r false).val))
          (len ((M.outcome r).val ∩ (r true).val)) at h
      rw [hr] at h
      exact (mul_le_mul_of_nonneg_left hgood hα).trans h
    -- At opposite halves both agents must get at least αε/2.
    let r : Bool → Piece := fun i ↦ if i then rightHalf else leftHalf
    let Y := M.outcome r
    have hfirst := guarantee r rfl Subset.rfl (midpoint_null.trans_lt hε)
    change α * min (1 / 2) ((ε + len (L ∩ R)) / 2) ≤
      min (len (Y.val ∩ L)) (len (Y.val ∩ R)) at hfirst
    rw [midpoint_null, add_zero, min_eq_right (by linarith : ε / 2 ≤ 1 / 2),
      le_min_iff] at hfirst
    obtain ⟨hx, hy⟩ := hfirst
    have hsum : len (Y.val ∩ L) + len (Y.val ∩ R) ≤ len Y.val := by
      simpa only [midpoint_null, add_zero] using
        (show len (Y.val ∩ L) + len (Y.val ∩ R) ≤ len Y.val + len (L ∩ R) from
          payoff_sum leftHalf Y)
    -- Enlarge only the first report. The extra overlap is the old right payoff.
    let A := enlarge Y
    let θ := Function.update r false A
    let Z := M.outcome θ
    have hcommon : len (A.val ∩ R) = len (Y.val ∩ R) := by
      change len ((L ∪ Y.val) ∩ R) = _
      rw [union_inter_distrib_right]
      exact le_antisymm ((measureReal_union_le _ _).trans (by rw [midpoint_null, zero_add]))
        (measureReal_mono subset_union_right)
    have hcap : len (A.val ∩ R) < ε := by
      rw [hcommon]
      have hY : len Y.val ≤ ε := hbudget r
      linarith [mul_pos hpos (half_pos hε)]
    have hA : θ false = A := Function.update_self ..
    have hsecure : len Y.val ≤ len (Z.val ∩ A.val) := by
      have h := hdsic false θ r
      simp only [QuasilinearEnvironment.utility_eq_value_add_transfer, hzero, add_zero, hA] at h
      change len (Y.val ∩ (θ false).val) ≤ len (Z.val ∩ (θ false).val) at h
      rwa [hA, inter_eq_left.mpr (show Y.val ⊆ A.val from subset_union_right)] at h
    have hright : len (Z.val ∩ R) ≤ ε - α * (ε / 2) := by
      have hz := payoff_sum A Z
      rw [hcommon] at hz
      have hZ : len Z.val ≤ ε := hbudget θ
      linarith
    have hsecond := guarantee θ (by simp [θ, r]) (by rw [hA]; exact subset_union_left)
      (by rw [hA]; exact hcap)
    rw [hA, hcommon] at hsecond
    refine le_trans ?_ ((hsecond.trans (min_le_right ..)).trans hright)
    exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (by linarith only [hy])) hα
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [div_lt_iff₀ (by linarith : 0 < 1 + ε)]
    linarith

end MathEconLib.Examples.Mechanism.CakeSharing
