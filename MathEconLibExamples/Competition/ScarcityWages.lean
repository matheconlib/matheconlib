/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.SparseIndustry
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Scarcity wages and binding labor ceilings

Select an extreme optimal industry. A perturbation preserving its binding
inputs works in both directions for sufficiently small changes in shares.
Hence the active recipes are affinely independent on those inputs alone.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SparseIndustry

open Set Filter
open scoped Topology

variable {I J : Type} [Fintype I] [Fintype J] {S : Set (Profile I)}
  {b : I → ℝ} {x : Profile I} {z : J → Profile I} {w : J → ℝ}

abbrev Binding (x : Profile I) (b : I → ℝ) := {i : I // x (some i) = b i}

omit [Fintype I] in
private theorem extreme_direction
    (hx : Optimal S b x)
    (he : x ∈ ({y ∈ feasible S b | y none = x none}).extremePoints ℝ)
    (d : Profile I) (hd : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ feasible S b) : d = 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • d ∈ feasible S b :=
    (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) by
      simpa [ContinuousAt] using (continuous_neg.continuousAt (x := (0 : ℝ)))).eventually hd
  obtain ⟨t, ht, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and
    ((hd.and hn).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  have h₃ := hx.2 _ h₁
  have h₄ := hx.2 _ h₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at h₃ h₄
  have h₅ : x + t • d = x := he.2
    (x₁ := x + t • d) (x₂ := x + (-t) • d)
    ⟨h₁, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith⟩
    ⟨h₂, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]; linarith⟩
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
  exact (smul_eq_zero.mp (add_eq_left.mp h₅)).resolve_left (ne_of_gt (show 0 < t from ht))

omit [Fintype I] in
private theorem independent_binding [Finite I]
    (hx : Optimal S b x)
    (he : x ∈ ({y ∈ feasible S b | y none = x none}).extremePoints ℝ)
    (hz : range z ⊆ S) (hi : AffineIndependent ℝ z)
    (hp : ∀ j, 0 < w j) (hw : ∑ j, w j = 1) (hm : ∑ j, w j • z j = x) :
    AffineIndependent ℝ (fun j (i : Binding x b) ↦ z j (some i.val)) := by
  rw [affineIndependent_iff_of_fintype]
  intro v hv hd
  rw [Finset.weightedVSub_eq_linear_combination _ hv] at hd
  let d := ∑ j, v j • z j
  have hbind (i : Binding x b) : d (some i.val) = 0 := by
    simpa [d, Finset.sum_apply] using congrFun hd i
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, 0 < w j + t * v j := by
    refine eventually_all.mpr fun j ↦ ?_
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using hp j))
  have hcap : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (x + t • d) (some i) ≤ b i := by
    refine eventually_all.mpr fun i ↦ ?_
    rcases (hx.1.2 i).eq_or_lt with h | h
    · exact Eventually.of_forall fun t ↦ by
        have hz' : d (some i) = 0 := hbind ⟨i, h⟩
        simp [hz', h]
    · have hc : Continuous (fun t : ℝ ↦ x (some i) + t * d (some i)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using h))).mono
        fun _ ht ↦ le_of_lt ht
  have hzero : d = 0 := by
    apply extreme_direction hx he
    filter_upwards [hpos, hcap] with t ht hc
    refine ⟨?_, hc⟩
    have hsum : ∑ j, (w j + t * v j) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hv, mul_zero, add_zero]
    have hy := (convex_convexHull ℝ S).sum_mem (z := z) (fun j _ ↦ (ht j).le)
      hsum fun j _ ↦ subset_convexHull ℝ _ (hz (mem_range_self j))
    simpa only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hm, d] using hy
  exact (affineIndependent_iff_of_fintype ℝ z).mp hi v hv
    (by rw [Finset.weightedVSub_eq_linear_combination _ hv]; exact hzero)

omit [Fintype I] in
/-- There is an optimum using at most one more recipe than the number
of ceilings binding at that same optimum. No strict feasibility is needed. -/
theorem binding_mix [Finite I] (hS : IsCompact S) (hf : (feasible S b).Nonempty) :
    ∃ x, Optimal S b x ∧ ∃ (J : Type) (_ : Fintype J) (z : J → Profile I) (w : J → ℝ),
      Fintype.card J ≤ Nat.card (Binding x b) + 1 ∧ range z ⊆ S ∧ Function.Injective z ∧
      (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • z j = x := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := attain hS hf
  have hc : IsCompact (feasible S b) := by
    have hclosed : IsClosed {y : Profile I | ∀ i, y (some i) ≤ b i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply _) continuous_const
    exact (compact_hull hS).inter_right hclosed
  have hk : IsCompact {y ∈ feasible S b | y none = a none} :=
    hc.inter_right (isClosed_eq (continuous_apply none) continuous_const)
  obtain ⟨x, he⟩ := hk.extremePoints_nonempty ⟨a, ha.1, rfl⟩
  have hcost : x none = a none := he.1.2
  have hx : Optimal S b x := ⟨he.1.1, fun y hy ↦ hcost.trans_le (ha.2 y hy)⟩
  obtain ⟨J, inst, z, w, hz, hi, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hx.1.1
  refine ⟨x, hx, J, inst, z, w, ?_, hz, hi.injective, hp, hw, hm⟩
  have h := independent_binding hx (by rw [hcost]; exact he) hz hi hp hw hm
  have hle := h.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using hle

/-- A feasible mix with spare capacity in every labor type. -/
def Slater (S : Set (Profile I)) (b : I → ℝ) : Prop :=
  ∃ y ∈ convexHull ℝ S, ∀ i, y (some i) < b i

/-- Cost including the wage bill per unit delivered. -/
def priced (p : I → ℝ) : Profile I →ₗ[ℝ] ℝ where
  toFun y := y none + ∑ i, p i * y (some i)
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _)

/-- Nonnegative wages clear slack inputs. Even unrestricted mixtures
cannot undercut the industry's wage-inclusive unit cost. -/
structure Supports (S : Set (Profile I)) (b : I → ℝ) (x : Profile I) (p : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  clears : ∀ i, p i * (b i - x (some i)) = 0
  minimizes : ∀ y ∈ convexHull ℝ S, priced p x ≤ priced p y

/-- A wage certificate suffices for optimality without strict feasibility. -/
theorem Supports.optimal {p : I → ℝ} (h : Supports S b x p) (hx : x ∈ feasible S b) :
    Optimal S b x := by
  refine ⟨hx, fun y hy ↦ ?_⟩
  have hle : ∑ i, p i * y (some i) ≤ ∑ i, p i * x (some i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := h.clears i
    rw [mul_sub, sub_eq_zero] at hi
    exact (mul_le_mul_of_nonneg_left (hy.2 i) (h.nonneg i)).trans_eq hi
  have hm : x none + ∑ i, p i * x (some i) ≤ y none + ∑ i, p i * y (some i) :=
    h.minimizes y hy.1
  linarith

omit [Fintype I] in
private theorem separate [Finite I] (hx : Optimal S b x) (hs : Slater S b)
    [DecidableEq I] (e : Option I → Profile I) (he : ∀ i j, e i j = if j = i then 1 else 0)
    :
    ∃ f : StrongDual ℝ (Profile I), 0 < f (e none) ∧
      (∀ i, 0 ≤ f (e (some i))) ∧ (∀ i, f (e (some i)) * (b i - x (some i)) = 0) ∧
      ∀ y ∈ convexHull ℝ S, f x ≤ f y := by
  let a : Profile I := fun j ↦ j.elim (x none) b
  let U := univ.pi fun j ↦ Iio (a j)
  have hd : Disjoint U (convexHull ℝ S) := by
    refine Set.disjoint_left.mpr fun y hy h ↦ ?_
    have hc : y none < x none := hy none trivial
    exact hc.not_ge (hx.2 y ⟨h, fun i ↦ (show y (some i) < b i from hy (some i) trivial).le⟩)
  have hc : Convex ℝ U := convex_pi fun _ _ ↦ convex_Iio _
  have ho : IsOpen U := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Iio
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_open hc ho (convex_convexHull ℝ S) hd
  have hle (y : Profile I) (hy : y ≤ a) : f y ≤ u := by
    let g (t : ℝ) : Profile I := fun j ↦ y j - t
    have hg : Continuous g := continuous_pi fun _ ↦ continuous_const.sub continuous_id
    have ht : Tendsto (fun t ↦ f (g t)) (𝓝[>] 0) (𝓝 (f (g 0))) :=
      (f.continuous.comp hg).continuousWithinAt
    have hlim : f (g 0) ≤ u := by
      apply le_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact (hu _ (show g t ∈ U from fun j _ ↦
        (sub_lt_self _ (show 0 < t from ht')).trans_le (hy j))).le
    simpa [g] using hlim
  have hxa : x ≤ a := by
    rintro (_ | i)
    · exact le_rfl
    · exact hx.1.2 i
  have hnon (i : I) : 0 ≤ f (e (some i)) := by
    have h := hle (x - e (some i)) (le_trans (sub_le_self _ (show 0 ≤ e (some i) from
      fun j ↦ by simp only [he, Pi.zero_apply]; split <;> norm_num)) hxa)
    have hxle := hf x hx.1.1
    rw [map_sub] at h
    linarith
  refine ⟨f, ?_, hnon, ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy, hsl⟩ := hs
    let c := y none - x none + 1
    have hc' : 0 < c := by
      have hl := hx.2 y ⟨hy, fun i ↦ (hsl i).le⟩
      unfold c
      linarith
    have hm : y - c • e none ∈ U := by
      rintro (_ | i) _
      · change y none - c * e none none < x none
        simp only [he, ↓reduceIte, mul_one, c]
        linarith
      · change y (some i) - c * e none (some i) < b i
        simpa [he] using hsl i
    have hlt := (hu _ hm).trans_le (hf y hy)
    rw [map_sub, map_smul, smul_eq_mul] at hlt
    exact pos_of_mul_pos_right (by linarith : 0 < c * f (e none)) hc'.le
  · intro i
    have h := hle (x + (b i - x (some i)) • e (some i)) (by
      intro j
      by_cases h : j = some i
      · subst j
        change x (some i) + (b i - x (some i)) * e (some i) (some i) ≤ b i
        simp [he]
      · simpa [he, h] using hxa j)
    have hxle := hf x hx.1.1
    rw [map_add, map_smul, smul_eq_mul, mul_comm] at h
    exact le_antisymm (by linarith) (mul_nonneg (hnon i) (sub_nonneg.mpr (hx.1.2 i)))
  · exact (hle x hxa).trans (hf y hy)

/-- Strict feasibility rules out a separating functional that puts zero
weight on cost. Normalize by the cost coefficient to obtain finite wages. -/
theorem supporting_wages (hx : Optimal S b x) (hs : Slater S b) :
    ∃ p, Supports S b x p := by
  classical
  let e : Option I → Profile I := fun i j ↦ if j = i then 1 else 0
  obtain ⟨f, hc, hn, hz, hm⟩ := separate hx hs e (fun _ _ ↦ rfl)
  let p := fun i ↦ f (e (some i)) / f (e none)
  have hrep (y : Profile I) : priced p y = f y / f (e none) := by
    have he : ∑ j, y j • e j = y := by
      ext i
      simp [Finset.sum_apply, e]
    have hf := congrArg f he
    rw [map_sum, Fintype.sum_option] at hf
    change y none + ∑ i, p i * y (some i) = _
    rw [← hf, add_div, Finset.sum_div]
    simp only [map_smul, smul_eq_mul, p, mul_div_cancel_right₀ _ hc.ne']
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by rw [div_mul_eq_mul_div, mul_comm])
  refine ⟨p, fun i ↦ div_nonneg (hn i) hc.le, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [p, div_mul_eq_mul_div, hz, zero_div]
  · rw [hrep, hrep]
    exact div_le_div_of_nonneg_right (hm y hy) hc.le

/-- Every positive-share producer breaks even at the same unit price,
and no available technology offers a lower wage-inclusive cost. -/
theorem Supports.active {p : I → ℝ} (h : Supports S b x p) (hz : range z ⊆ S)
    (hp : ∀ j, 0 < w j) (hw : ∑ j, w j = 1) (hm : ∑ j, w j • z j = x) (j : J) :
    priced p (z j) = priced p x ∧ ∀ y ∈ S, priced p (z j) ≤ priced p y := by
  have hl (i : J) := h.minimizes _ (subset_convexHull ℝ S (hz (mem_range_self i)))
  have he : priced p (z j) = priced p x := by
    refine le_antisymm (le_of_not_gt fun hj ↦ ?_) (hl j)
    have hlt := Finset.sum_lt_sum (s := Finset.univ)
      (fun i _ ↦ mul_le_mul_of_nonneg_left (hl i) (hp i).le)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hp j)⟩
    have hsum := congrArg (priced p) hm
    simp only [map_sum, map_smul, smul_eq_mul] at hsum
    rw [← Finset.sum_mul, hw, one_mul, hsum] at hlt
    exact lt_irrefl _ hlt
  exact ⟨he, fun y hy ↦ he.trans_le (h.minimizes _ (subset_convexHull ℝ _ hy))⟩

/-- One common wage system decentralizes an industry whose support is
bounded by its own binding constraints plus one. -/
theorem decentralized_mix (hS : IsCompact S) (hs : Slater S b) :
    ∃ x p, Optimal S b x ∧ Supports S b x p ∧
      ∃ (J : Type) (_ : Fintype J) (z : J → Profile I) (w : J → ℝ),
        Fintype.card J ≤ Nat.card (Binding x b) + 1 ∧ range z ⊆ S ∧ Function.Injective z ∧
        (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • z j = x ∧
        ∀ j, priced p (z j) = priced p x ∧ ∀ y ∈ S, priced p (z j) ≤ priced p y := by
  have hf : (feasible S b).Nonempty := by
    obtain ⟨y, hy, hl⟩ := hs
    exact ⟨y, hy, fun i ↦ (hl i).le⟩
  obtain ⟨x, hx, J, inst, z, w, hn, hz, hi, hp, hw, hm⟩ := binding_mix hS hf
  obtain ⟨p, h⟩ := supporting_wages hx hs
  exact ⟨x, p, hx, h, J, inst, z, w, hn, hz, hi, hp, hw, hm, h.active hz hp hw hm⟩

/-- At the old wages, the value of extra capacity bounds the cost
saving from reallocating production under new ceilings. -/
theorem Supports.saving_le {p : I → ℝ} {b' : I → ℝ} {y : Profile I}
    (h : Supports S b x p) (hy : y ∈ feasible S b') :
    x none - y none ≤ ∑ i, p i * (b' i - b i) := by
  have he : ∑ i, p i * x (some i) = ∑ i, p i * b i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := h.clears i
    rw [mul_sub, sub_eq_zero] at hi
    exact hi.symm
  have hl : ∑ i, p i * y (some i) ≤ ∑ i, p i * b' i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy.2 i) (h.nonneg i)
  have hm : x none + ∑ i, p i * x (some i) ≤ y none + ∑ i, p i * y (some i) :=
    h.minimizes y hy.1
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- The infinite sharpness family also admits strict feasibility. -/
theorem axes_slater (I : Type) [Fintype I] [DecidableEq I] :
    Slater (axes I) (fun _ ↦ quota I) := by
  refine ⟨axis none 1, subset_convexHull ℝ _ (mem_iUnion.mpr
    ⟨none, 1, ⟨le_rfl, by norm_num⟩, rfl⟩), fun i ↦ ?_⟩
  simp only [axis, reduceCtorEq, ↓reduceIte, quota]
  positivity

/-- Even supported optima on this family require the full binding count
plus one. The lower bound applies to every finite implementation. -/
theorem axes_binding_lower [DecidableEq I] {p : I → ℝ} (hz : range z ⊆ axes I)
    (hx : x ∈ feasible (axes I) (fun _ ↦ quota I))
    (h : Supports (axes I) (fun _ ↦ quota I) x p) (hm : ∑ j, w j • z j = x) :
    Nat.card (Binding x (fun _ ↦ quota I)) + 1 ≤ Fintype.card J := by
  have hl := support_lower (w := w) hz (by rw [hm]; exact h.optimal hx)
  have hc : Nat.card (Binding x (fun _ ↦ quota I)) ≤ Nat.card I :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := I)] at hc
  exact (Nat.add_le_add_right hc 1).trans hl

/-- A technology with an unbounded marginal saving at zero labor. -/
def curve (t : ℝ) : Profile Unit
  | none => 1 - t
  | some _ => t ^ 2

/-- Compactness alone does not guarantee finite supporting wages.
At zero capacity the only feasible output costs one. At any proposed
wage p, the recipe indexed by 1/(p+1) strictly undercuts that price. -/
theorem no_finite_wage :
    IsCompact (curve '' Icc (0 : ℝ) 1) ∧
    Optimal (curve '' Icc (0 : ℝ) 1) (fun _ ↦ 0) (curve 0) ∧
    ¬ ∃ p, Supports (curve '' Icc (0 : ℝ) 1) (fun _ ↦ 0) (curve 0) p := by
  refine ⟨isCompact_Icc.image ?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply continuous_pi
    rintro (_ | i)
    · exact continuous_const.sub continuous_id
    · exact continuous_id.pow 2
  · exact subset_convexHull ℝ _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · intro i
    simp [curve]
  · intro y hy
    obtain ⟨J, inst, z, w, hz, _, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hy.1
    have hcap := hy.2 ()
    rw [← hm, Finset.sum_apply] at hcap
    have hcost (j : J) : z j none = 1 := by
      have hn (i : J) : 0 ≤ (w i • z i) (some ()) := by
        obtain ⟨t, _, he⟩ := hz (mem_range_self i)
        rw [← he]
        exact mul_nonneg (hp i).le (sq_nonneg t)
      have hl := (Finset.single_le_sum (f := fun i ↦ (w i • z i) (some ()))
        (fun i _ ↦ hn i) (Finset.mem_univ j)).trans hcap
      obtain ⟨t, _, he⟩ := hz (mem_range_self j)
      rw [← he] at hl ⊢
      change w j * t ^ 2 ≤ 0 at hl
      have ht : t = 0 := by
        by_contra ht
        exact (mul_pos (hp j) (sq_pos_of_ne_zero ht)).not_ge hl
      simp [curve, ht]
    rw [← hm, Finset.sum_apply]
    simp [curve, hcost, hw]
  · rintro ⟨p, h⟩
    let t := 1 / (p () + 1)
    have hpos : 0 < p () + 1 := by linarith [h.nonneg ()]
    have ht : 0 < t := div_pos zero_lt_one hpos
    have ht' : t ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith [h.nonneg ()])
    have hi := h.minimizes (curve t) (subset_convexHull ℝ _ ⟨t, ⟨ht.le, ht'⟩, rfl⟩)
    have he : t * (p () + 1) = 1 := div_mul_cancel₀ _ hpos.ne'
    have hh : t * (p () + 1) * t = 1 * t := congrArg (· * t) he
    simp [priced, curve] at hi
    nlinarith [sq_pos_of_pos ht]

end MathEconLibExamples.SparseIndustry
