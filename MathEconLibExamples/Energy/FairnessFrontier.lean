/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.FairnessCost
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Partial fairness in renewable curtailment

At a fixed reduction D the common ceiling t permits cuts up to t times each plant's
available energy. A lower ceiling is more restrictive. The price envelope extends to
all real t for convenience. Only feasible ceilings have the interpretation of least cost.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FairnessFrontier

open Filter Topology

variable {I : Type*} [Fintype I] (a c : I → ℝ) (D : ℝ)

/-- Extra capacity on plants cheaper than plant i, valued at the price difference. -/
def saving (i : I) : ℝ := ∑ j, a j * max (c i - c j) 0

/-- The affine cost lower bound at the price of plant i. -/
def line (i : I) (t : ℝ) : ℝ := c i * D - t * saving a c i

variable [Nonempty I]

/-- Finite maximum of affine functions, one for each possible marginal plant. -/
def cost (t : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ line a c D i t)

theorem lower (i : I) (t : ℝ) : line a c D i t ≤ cost a c D t :=
  Finset.le_sup' (fun j ↦ line a c D j t) (Finset.mem_univ i)

theorem active (t : ℝ) : ∃ i, cost a c D t = line a c D i t := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j ↦ line a c D j t) Finset.univ_nonempty
  exact ⟨i, le_antisymm (Finset.sup'_le _ _ hi) (lower a c D i t)⟩

variable {a c D} {x : I → ℝ} {t r : ℝ}

omit [Nonempty I] in
private theorem identity (c : I → ℝ) (i : I)
    (hx : x ∈ Dispatch.feasible (fun j ↦ t * a j) D) :
    Dispatch.cost c x - line a c D i t =
      ∑ j, ((c j - c i) * x j + t * a j * max (c i - c j) 0) := by
  unfold line saving Dispatch.cost
  rw [← hx.2, Finset.mul_sum, Finset.mul_sum, sub_sub_eq_add_sub]
  simp only [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  ring

/-- Every feasible schedule pays at least the envelope. -/
theorem bound (c : I → ℝ) (hx : x ∈ Dispatch.feasible (fun j ↦ t * a j) D) :
    cost a c D t ≤ Dispatch.cost c x := by
  obtain ⟨i, hi⟩ := active a c D t
  rw [hi, ← sub_nonneg, identity c i hx]
  apply Finset.sum_nonneg
  intro j _
  rcases le_total (c i) (c j) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
    exact mul_nonneg (sub_nonneg.mpr h) (hx.1 j).1
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hx.1 j).2)]

omit [Fintype I] [Nonempty I] in
private theorem observed {J : Type*} [Finite J] [Nonempty J] {a c x : J → ℝ} {p : ℝ}
    (hs : Dispatch.Supports c a p x) :
    ∃ i, Dispatch.Supports c a (c i) x := by
  let := Fintype.ofFinite J
  classical
  let T := Finset.univ.filter fun j ↦ p ≤ c j
  by_cases ht : T.Nonempty
  · obtain ⟨i, hi, hmin⟩ := T.exists_min_image c ht
    refine ⟨i, fun j ↦ ⟨fun h ↦ (hs j).1 ?_, fun h ↦
      (hs j).2 (((Finset.mem_filter.mp hi).2).trans_lt h)⟩⟩
    exact lt_of_not_ge fun he ↦ h.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  · obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image c Finset.univ_nonempty
    exact ⟨i, fun j ↦ ⟨fun _ ↦ (hs j).1 (lt_of_not_ge fun he ↦
      ht ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩),
      fun h ↦ ((hmax j (Finset.mem_univ _)).not_gt h).elim⟩⟩

/-- Scaling the capacities in the merit-order construction attains the envelope. -/
theorem attained (c : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ r) (ht : r ≤ t) :
    ∃ y ∈ Dispatch.feasible (fun i ↦ t * a i) (r * ∑ i, a i),
      Dispatch.cost c y = cost a c (r * ∑ i, a i) t := by
  have hn := hr.trans ht
  have he : r / t * (∑ i, t * a i) = r * ∑ i, a i := by
    rw [← Finset.mul_sum, ← mul_assoc]
    rcases hn.eq_or_lt with h | h
    · rw [← h, le_antisymm (ht.trans_eq h.symm) hr]; simp
    · rw [div_mul_cancel₀ _ h.ne']
  have hf : r / t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hr hn, ?_⟩
    rcases hn.eq_or_lt with h | h
    · simp [← h]
    · exact (div_le_one h).mpr ht
  obtain ⟨p, y, hy, hs⟩ := FairnessCost.exists_benchmark c
    (fun i ↦ mul_nonneg hn (ha i)) hf
  rw [he] at hy
  obtain ⟨i, hi⟩ := observed hs
  refine ⟨y, hy, le_antisymm (le_trans ?_ (lower _ _ _ i _)) (bound c hy)⟩
  rw [← sub_nonpos, identity c i hy]
  apply Finset.sum_nonpos
  intro j _
  rcases lt_trichotomy (c j) (c i) with h | h | h
  · rw [(hi j).1 h, max_eq_left (sub_nonneg.mpr h.le)]
    linarith
  · simp [h]
  · simp [(hi j).2 h, max_eq_right (sub_nonpos.mpr h.le)]

variable (a c D)

theorem continuous_cost : Continuous (cost a c D) := by
  exact Continuous.finset_sup'_apply (f := line a c D) Finset.univ_nonempty
    fun _ _ ↦ continuous_const.sub (continuous_id.mul continuous_const)

theorem decreasing (ha : ∀ i, 0 ≤ a i) : Antitone (cost a c D) := by
  intro u v h
  obtain ⟨i, hi⟩ := active a c D v
  rw [hi]
  apply le_trans _ (lower a c D i u)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (le_max_right _ _))) _

theorem convex_cost : ConvexOn ℝ Set.univ (cost a c D) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ b e hb he h
  simp only [smul_eq_mul]
  obtain ⟨i, hi⟩ := active a c D (b * u + e * v)
  rw [hi]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (lower a c D i u) hb)
    (mul_le_mul_of_nonneg_left (lower a c D i v) he))
  unfold line
  linarith only [congrArg (fun z ↦ z * (c i * D)) h]

/-- Each line is optimal on an interval, possibly empty or a singleton.
Together with active this is a finite cover by affine pieces. -/
theorem piece (i : I) : Convex ℝ {t | cost a c D t = line a c D i t} := by
  intro u hu v hv b e hb he h
  have hh := (convex_cost a c D).2 (Set.mem_univ u) (Set.mem_univ v) hb he h
  change cost a c D u = _ at hu
  change cost a c D v = _ at hv
  rw [hu, hv] at hh
  refine le_antisymm (hh.trans ?_) (lower a c D i _)
  simp only [smul_eq_mul, line]
  linarith only [congrArg (fun z ↦ z * (c i * D)) h]

private theorem local_lines (t : ℝ) :
    ∀ᶠ u in 𝓝 t, ∀ i, cost a c D u = line a c D i u → cost a c D t = line a c D i t := by
  rw [eventually_all]
  intro i
  rcases (lower a c D i t).eq_or_lt with h | h
  · exact Eventually.of_forall fun _ _ ↦ h.symm
  · have hc : Continuous (line a c D i) := continuous_const.sub (continuous_id.mul continuous_const)
    exact (hc.continuousAt.eventually_lt (continuous_cost a c D).continuousAt h).mono
      fun _ hu he ↦ (hu.ne' he).elim

/-- Exact changes near a kink. Among active prices use the lowest savings rate
to the right and the highest to the left. At endpoints use the feasible side only. -/
theorem marginal (t : ℝ) :
    ∃ i j, cost a c D t = line a c D i t ∧ cost a c D t = line a c D j t ∧
      (∀ k, cost a c D t = line a c D k t →
        saving a c i ≤ saving a c k ∧ saving a c k ≤ saving a c j) ∧
      HasDerivWithinAt (cost a c D) (-saving a c i) (Set.Ici t) t ∧
      HasDerivWithinAt (cost a c D) (-saving a c j) (Set.Iic t) t := by
  classical
  let T := Finset.univ.filter fun k ↦ cost a c D t = line a c D k t
  have mem (k : I) : k ∈ T ↔ cost a c D t = line a c D k t := by simp [T]
  obtain ⟨k, hk⟩ := active a c D t
  have hn : T.Nonempty := ⟨k, (mem k).mpr hk⟩
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image (saving a c) hn
  obtain ⟨j, hj, hmax⟩ := T.exists_max_image (saving a c) hn
  have der (m : I) : HasDerivAt (line a c D m) (-saving a c m) t := by
    simpa [line] using! ((hasDerivAt_id' t).mul_const (saving a c m)).const_sub (c m * D)
  refine ⟨i, j, (mem i).mp hi, (mem j).mp hj, fun m hm ↦
    ⟨hmin m ((mem m).mpr hm), hmax m ((mem m).mpr hm)⟩, ?_, ?_⟩
  · apply (der i).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show t ∈ Set.Ici t from le_rfl)
    filter_upwards [(local_lines a c D t).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu ht
    obtain ⟨m, hm⟩ := active a c D u
    refine le_antisymm ?_ (lower a c D i u)
    have h := mul_nonneg (sub_nonneg.mpr (show t ≤ u from ht))
      (sub_nonneg.mpr (hmin m ((mem m).mpr (hu m hm))))
    have he := ((mem i).mp hi).symm.trans (hu m hm)
    rw [hm]
    unfold line at he ⊢
    linarith
  · apply (der j).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show t ∈ Set.Iic t from le_rfl)
    filter_upwards [(local_lines a c D t).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu ht
    obtain ⟨m, hm⟩ := active a c D u
    refine le_antisymm ?_ (lower a c D j u)
    have h := mul_nonneg (sub_nonneg.mpr (show u ≤ t from ht))
      (sub_nonneg.mpr (hmax m ((mem m).mpr (hu m hm))))
    have he := ((mem j).mp hj).symm.trans (hu m hm)
    rw [hm]
    unfold line at he ⊢
    linarith

variable {a c D}

/-- Exact finite sensitivity between two ceilings that share a marginal price. -/
theorem change {u v : ℝ} (i : I) (hu : cost a c D u = line a c D i u)
    (hv : cost a c D v = line a c D i v) :
    cost a c D u - cost a c D v = (v - u) * saving a c i := by
  rw [hu, hv, line, line]
  ring

/-- The price spread bounds the full premium relative to unrestricted dispatch.
For its economic interpretation take D = r times total availability and r ≤ t. -/
theorem spread_bound {L H : ℝ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, c i ∈ Set.Icc L H)
    (hd : 0 ≤ D) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cost a c D t - cost a c D 1 ∈ Set.Icc 0 ((1 - t) * D * (H - L)) := by
  refine ⟨sub_nonneg.mpr (decreasing a c D ha ht.2), ?_⟩
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
  have hz : saving a c j = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [max_eq_right (sub_nonpos.mpr (hj i hi)), mul_zero]
  have hl := lower a c D j 1
  rw [line, hz, mul_zero, sub_zero] at hl
  have hL := (mul_le_mul_of_nonneg_right (hc j).1 hd).trans hl
  obtain ⟨i, hi⟩ := active a c D t
  have h₁ := mul_le_mul_of_nonneg_left (lower a c D i 1) ht.1
  have h₂ := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht.2)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc i).2 hd)
    (sub_nonneg.mpr ht.2)
  rw [hi]
  unfold line at h₁ ⊢
  linarith only [h₁, h₂, h₃]

/-- A single two-plant fleet attains the upper bound simultaneously at every
admissible ceiling. Its cheap capacity equals the required cut. -/
theorem sharp {L H A : ℝ} (hLH : L ≤ H) (hA : 0 ≤ A) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let a : Bool → ℝ := fun i ↦ if i then r * A else (1 - r) * A
    let c : Bool → ℝ := fun i ↦ if i then L else H
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = A ∧
      ∀ u ∈ Set.Icc r (1 : ℝ),
        cost a c (r * A) u - cost a c (r * A) 1 = (1 - u) * (r * A) * (H - L) := by
  intro a c
  have ha (i : Bool) : 0 ≤ a i := by
    cases i
    · exact mul_nonneg (sub_nonneg.mpr hr.2) hA
    · exact mul_nonneg hr.1 hA
  have hc (i : Bool) : c i ∈ Set.Icc L H := by cases i <;> simp [c, hLH]
  have hb : (Finset.univ : Finset Bool) = {true, false} := by decide
  have hs : saving a c false = r * A * (H - L) := by
    simp [saving, hb, a, c, max_eq_left (sub_nonneg.mpr hLH)]
  have he : cost a c (r * A) 1 = L * (r * A) := by
    obtain ⟨i, hi⟩ := active a c (r * A) 1
    have hf := lower a c (r * A) false 1
    rw [line, hs, show c false = H from rfl] at hf
    apply le_antisymm _ (by linarith only [hf])
    rw [hi, line]
    cases i
    · rw [hs, show c false = H from rfl]; exact le_of_eq (by ring)
    · simp [saving, hb, a, c, max_eq_right (sub_nonpos.mpr hLH)]
  refine ⟨ha, by simp [hb, a]; ring, fun u hu ↦ ?_⟩
  apply le_antisymm (spread_bound ha hc (mul_nonneg hr.1 hA) ⟨hr.1.trans hu.1, hu.2⟩).2
  have hf := lower a c (r * A) false u
  rw [line, hs, show c false = H from rfl] at hf
  rw [he]
  linarith only [hf]

/-- Two 50 MWh plants and a 25 MWh target. Savings per unit relaxation drop
from 2000 to zero when the ceiling reaches one half. -/
example (u : ℝ) :
    cost (fun _ : Bool ↦ 50) (fun i ↦ if i then 10 else 50) 25 u =
      max 250 (1250 - u * 2000) := by
  let a := fun _ : Bool ↦ (50 : ℝ)
  let c := fun i : Bool ↦ if i then (10 : ℝ) else 50
  have hh : cost a c 25 u = max (line a c 25 true u) (line a c 25 false u) := by
    refine le_antisymm ?_ (max_le (lower _ _ _ _ _) (lower _ _ _ _ _))
    obtain ⟨i, hi⟩ := active a c 25 u
    rw [hi]
    cases i
    · exact le_max_right _ _
    · exact le_max_left _ _
  change cost a c 25 u = _
  rw [hh]
  norm_num [line, saving, a, c, show (Finset.univ : Finset Bool) = {true, false} by decide]

end MathEconLibExamples.FairnessFrontier
