/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefCapital
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-!
# Sharing capital across capped process improvements

Project returns must add. Separate plants can satisfy this hypothesis.
Overlapping changes to one production network generally do not. Each
coordinate is spending, with parameters converted by network_spend.
A transfer of a small amount between two projects identifies supporting
prices even at zero budget, without strict concavity or a uniqueness assumption.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Filter Topology

variable {I : Type*} [Fintype I] {k f u x y : I → ℝ} {b p : ℝ}

/-- Spending plans with individual technical caps and one capital budget. -/
def plans (u : I → ℝ) (b : ℝ) : Set (I → ℝ) :=
  Set.Icc 0 u ∩ {x | ∑ i, x i ≤ b}

/-- Gross savings of independent projects. -/
noncomputable def benefits (k f x : I → ℝ) : ℝ := ∑ i, gain (k i) (f i) (x i)

/-- Feasibility, complementary slackness and the local price test. -/
def Clears (k f u : I → ℝ) (b p : ℝ) (x : I → ℝ) : Prop :=
  x ∈ plans u b ∧ 0 ≤ p ∧ p * (b - ∑ i, x i) = 0 ∧
    ∀ i, Responds (k i) (f i) (u i) p (x i)

theorem exists_best (hf : 0 ≤ f) (hu : 0 ≤ u) (hb : 0 ≤ b) (k : I → ℝ) :
    ∃ x ∈ plans u b, IsMaxOn (benefits k f) (plans u b) x := by
  have hn : (plans u b).Nonempty := ⟨0, ⟨le_rfl, hu⟩, by simp [hb]⟩
  have hc : IsCompact (plans u b) :=
    isCompact_Icc.inter_right (isClosed_le
      (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  apply hc.exists_isMaxOn hn
  apply continuousOn_finsetSum
  intro i _
  exact ((continuous_apply i).mul continuous_const).continuousOn.div
    (continuous_const.add ((continuous_apply i).mul continuous_const)).continuousOn
    (fun z hz ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hz.1.1 i) (hf i))).ne')

private theorem change_one [DecidableEq I] (x : I → ℝ) (i : I) (a : ℝ)
    (v : I → ℝ → ℝ) :
    (∑ j, v j (Function.update x i a j)) =
      (∑ j, v j (x j)) + (v i a - v i (x i)) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun j ↦ v j (x j)) (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, v j (Function.update x i a j)) =
      ∑ j ∈ Finset.univ.erase i, v j (x j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he, Function.update_self]
  ring

omit [Fintype I] in
private theorem in_box [DecidableEq I] (hx : x ∈ Set.Icc 0 u) (i : I)
    {a : ℝ} (ha : a ∈ Set.Icc 0 (u i)) : Function.update x i a ∈ Set.Icc 0 u := by
  constructor <;> intro j <;> by_cases h : j = i
  · subst j; simpa using ha.1
  · rw [Function.update_of_ne h]; exact hx.1 j
  · subst j; simpa using ha.2
  · rw [Function.update_of_ne h]; exact hx.2 j

private theorem transfer (hx : x ∈ plans u b)
    (hm : IsMaxOn (benefits k f) (plans u b) x) {i j : I} (hne : i ≠ j) {t : ℝ}
    (ht : 0 ≤ t) (hi : t ≤ u i - x i) (hj : t ≤ x j) :
    gain (k i) (f i) (x i + t) - gain (k i) (f i) (x i) ≤
      gain (k j) (f j) (x j) - gain (k j) (f j) (x j - t) := by
  classical
  let z := Function.update x i (x i + t)
  let w := Function.update z j (x j - t)
  have hz : z ∈ Set.Icc 0 u := in_box hx.1 i
    ⟨add_nonneg (hx.1.1 i) ht, by linarith⟩
  have he : z j = x j := Function.update_of_ne hne.symm ..
  have hw : w ∈ plans u b := by
    refine ⟨in_box hz j ⟨sub_nonneg.mpr hj, (sub_le_self _ ht).trans (hx.1.2 j)⟩, ?_⟩
    change ∑ l, w l ≤ b
    have h₁ : ∑ l, z l = (∑ l, x l) + (x i + t - x i) :=
      change_one x i _ (fun _ a ↦ a)
    have h₂ : ∑ l, w l = (∑ l, z l) + (x j - t - z j) :=
      change_one z j _ (fun _ a ↦ a)
    rw [h₂, he, h₁]
    linarith [show ∑ l, x l ≤ b from hx.2]
  have h₁ := change_one x i (x i + t) (fun l ↦ gain (k l) (f l))
  have h₂ := change_one z j (x j - t) (fun l ↦ gain (k l) (f l))
  rw [he] at h₂
  have hd : benefits k f w ≤ benefits k f x := hm hw
  unfold benefits w at hd
  rw [h₂] at hd
  unfold z at hd
  rw [h₁] at hd
  linarith

/-- No funded project has a lower marginal return than a project with headroom. -/
theorem marginal_order (hf : 0 ≤ f) (hx : x ∈ plans u b)
    (hm : IsMaxOn (benefits k f) (plans u b) x)
    {i j : I} (hi : x i < u i) (hj : 0 < x j) :
    marginal (k i) (f i) (x i) ≤ marginal (k j) (f j) (x j) := by
  by_cases e : i = j
  · exact e ▸ le_rfl
  let a := fun t : ℝ ↦ k i / ((1 + x i * f i) * (1 + (x i + t) * f i))
  let z := fun t : ℝ ↦ k j / ((1 + (x j - t) * f j) * (1 + x j * f j))
  have h (l : I) : 0 < 1 + x l * f l :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hx.1.1 l) (hf l))
  have ha : ContinuousAt a 0 := by
    unfold a
    apply ContinuousAt.div
    · exact continuousAt_const
    · fun_prop
    · simpa using (mul_pos (h i) (h i)).ne'
  have hz : ContinuousAt z 0 := by
    unfold z
    apply ContinuousAt.div
    · exact continuousAt_const
    · fun_prop
    · simpa using (mul_pos (h j) (h j)).ne'
  have hle : a 0 ≤ z 0 := by
    apply le_of_tendsto_of_tendsto (ha.tendsto.mono_left nhdsWithin_le_nhds)
      (hz.tendsto.mono_left nhdsWithin_le_nhds) (b := 𝓝[>] (0 : ℝ))
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hi), Ioo_mem_nhdsGT hj] with t ht ht'
    have ht₀ := ht.1
    have htr := transfer hx hm e ht₀.le ht.2.le ht'.2.le
    have hd := gain_increment (k j) (hf j) (sub_nonneg.mpr ht'.2.le) ht₀.le
    rw [sub_add_cancel] at hd
    rw [hd, gain_increment _ (hf i) (hx.1.1 i) ht₀.le, mul_div_assoc, mul_div_assoc] at htr
    exact le_of_mul_le_mul_left htr ht₀
  simpa [a, z, marginal, sq] using hle

private theorem unused (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : x ∈ plans u b)
    (hm : IsMaxOn (benefits k f) (plans u b) x)
    (hs : ∑ i, x i < b) {i : I} (hi : x i < u i) : k i = 0 := by
  classical
  by_contra ne
  let t := min (u i - x i) (b - ∑ i, x i)
  have ht : 0 < t := lt_min (sub_pos.mpr hi) (sub_pos.mpr hs)
  have h₁ : t ≤ u i - x i := min_le_left _ _
  have h₂ : t ≤ b - ∑ i, x i := min_le_right _ _
  let z := Function.update x i (x i + t)
  have hz : z ∈ plans u b := by
    refine ⟨in_box hx.1 i ⟨add_nonneg (hx.1.1 i) ht.le, by linarith⟩, ?_⟩
    have he : ∑ l, z l = (∑ l, x l) + (x i + t - x i) :=
      change_one x i _ (fun _ a ↦ a)
    change ∑ l, z l ≤ b
    linarith
  have h : benefits k f z ≤ benefits k f x := hm hz
  unfold benefits z at h
  rw [change_one x i _ (fun l ↦ gain (k l) (f l)), gain_increment _ (hf i) (hx.1.1 i) ht.le] at h
  have h₃ : 0 < k i := lt_of_le_of_ne (hk i) (Ne.symm ne)
  have h₄ : 0 ≤ x i := hx.1.1 i
  have h₅ : 0 ≤ f i := hf i
  exact (not_lt_of_ge h) (lt_add_of_pos_right _ (by positivity))

/-- The least clearing price at an optimum is the largest marginal among
uncapped projects, or zero if none can expand. -/
theorem least_price (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : x ∈ plans u b)
    (hm : IsMaxOn (benefits k f) (plans u b) x) :
    ∃ p, IsLeast {q | Clears k f u b q x} p ∧
      (p = 0 ∨ ∃ i, x i < u i ∧ p = marginal (k i) (f i) (x i)) := by
  classical
  let s := Finset.univ.filter fun i ↦ x i < u i
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s
      (fun i ↦ marginal (k i) (f i) (x i)) h
    have hu := (Finset.mem_filter.mp hi).2
    refine ⟨_, ⟨⟨hx, marginal_nonneg (hk i) _ _, ?_, fun j ↦ ⟨fun hj ↦
      hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
      marginal_order hf hx hm hu⟩⟩, fun q hq ↦ hq.2.2.2 i |>.1 hu⟩, Or.inr ⟨i, hu, rfl⟩⟩
    rcases (show ∑ j, x j ≤ b from hx.2).eq_or_lt with he | hs
    · rw [he, sub_self, mul_zero]
    · simp [marginal, unused hk hf hx hm hs hu]
  · refine ⟨0, ⟨⟨hx, le_rfl, zero_mul _, fun j ↦ ⟨fun hj ↦ ?_,
      fun _ ↦ marginal_nonneg (hk j) _ _⟩⟩, fun _ hq ↦ hq.2.1⟩, Or.inl rfl⟩
    exact (h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim

/-- A clearing price supports the value at every alternative budget. -/
theorem budget_bound (hk : 0 ≤ k) (hf : 0 ≤ f) (h : Clears k f u b p x)
    {a : ℝ} (hy : y ∈ plans u a) :
    benefits k f y - benefits k f x ≤ p * (a - b) := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    priced_best (hk i) (hf i) ⟨h.1.1.1 i, h.1.1.2 i⟩
      ⟨hy.1.1 i, hy.1.2 i⟩ (h.2.2.2 i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hl
  unfold benefits
  linarith [h.2.2.1, mul_le_mul_of_nonneg_left (show ∑ i, y i ≤ a from hy.2) h.2.1]

/-- Exact decentralization including zero budget, zero caps and ties. -/
theorem allocation_iff (hk : 0 ≤ k) (hf : 0 ≤ f) :
    x ∈ plans u b ∧ IsMaxOn (benefits k f) (plans u b) x ↔ ∃ p, Clears k f u b p x := by
  constructor
  · rintro ⟨hx, hm⟩
    obtain ⟨p, hp, _⟩ := least_price hk hf hx hm
    exact ⟨p, hp.1⟩
  · rintro ⟨p, hp⟩
    refine ⟨hp.1, fun y hy ↦ ?_⟩
    have hb := budget_bound hk hf hp hy
    rw [sub_self, mul_zero] at hb
    exact sub_nonpos.mp hb

/-- An optimal plan and its least nonnegative capital price exist. -/
theorem clearing_exists (hk : 0 ≤ k) (hf : 0 ≤ f) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    ∃ x p, IsLeast {q | Clears k f u b q x} p ∧
      IsMaxOn (benefits k f) (plans u b) x := by
  obtain ⟨x, hx, hm⟩ := exists_best hf hu hb k
  obtain ⟨p, hp, _⟩ := least_price hk hf hx hm
  exact ⟨x, p, hp, hm⟩

/-- Exact loss of any alternative plan at the same budget. -/
theorem allocation_gap (hf : 0 ≤ f) (h : Clears k f u b p x) (hy : y ∈ plans u b) :
    benefits k f x - benefits k f y = p * (b - ∑ i, y i) +
      ∑ i, ((marginal (k i) (f i) (x i) - p) * (x i - y i) +
        marginal (k i) (f i) (x i) * f i * (y i - x i) ^ 2 / (1 + y i * f i)) := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦
    priced_gap (k i) p (hf i) (h.1.1.1 i) (hy.1.1 i)
  rw [← hs]
  simp only [benefits, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [h.2.2.1]

/-- The local conditions identify *all* nonnegative supporting prices. -/
theorem shadow_iff (hk : 0 ≤ k) (hf : 0 ≤ f) (hx : x ∈ plans u b) :
    Clears k f u b p x ↔ 0 ≤ p ∧ ∀ a y, y ∈ plans u a →
      benefits k f y - benefits k f x ≤ p * (a - b) := by
  classical
  refine ⟨fun h ↦ ⟨h.2.1, fun _ _ ↦ budget_bound hk hf h⟩, ?_⟩
  rintro ⟨hp, h⟩
  have hs : p * (b - ∑ i, x i) = 0 := by
    have ht := h _ x (show x ∈ plans u (∑ i, x i) from ⟨hx.1, by simp⟩)
    have hb : ∑ i, x i ≤ b := hx.2
    linarith [mul_nonneg hp (sub_nonneg.mpr hb)]
  refine ⟨hx, hp, hs, fun i ↦ ?_⟩
  have hc (z : ℝ) (hz : z ∈ Set.Icc 0 (u i)) :
      gain (k i) (f i) z - gain (k i) (f i) (x i) ≤ p * (z - x i) := by
    have hd := h (∑ j, Function.update x i z j) (Function.update x i z)
      ⟨in_box hx.1 i hz, by simp⟩
    unfold benefits at hd
    have he : ∑ j, Function.update x i z j = (∑ j, x j) + (z - x i) :=
      change_one x i z (fun _ a ↦ a)
    rw [he, change_one x i z (fun j ↦ gain (k j) (f j))] at hd
    linarith
  have h₀ : 0 < 1 + x i * f i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hx.1.1 i) (hf i))
  let r := fun z : ℝ ↦ k i / ((1 + x i * f i) * (1 + z * f i))
  have hr : ContinuousAt r (x i) := by
    unfold r
    exact continuousAt_const.div (by fun_prop) (mul_pos h₀ h₀).ne'
  constructor
  · intro hi
    have ht : r (x i) ≤ p := by
      apply le_of_tendsto_of_tendsto (hr.tendsto.mono_left nhdsWithin_le_nhds)
        tendsto_const_nhds (b := 𝓝[>] (x i))
      filter_upwards [Ioo_mem_nhdsGT hi] with z hz
      have hd := hc z ⟨le_trans (hx.1.1 i) hz.1.le, hz.2.le⟩
      have e := gain_increment (k i) (hf i) (hx.1.1 i) (sub_nonneg.mpr hz.1.le)
      rw [add_sub_cancel, mul_div_assoc] at e
      rw [e, mul_comm p] at hd
      exact le_of_mul_le_mul_left hd (sub_pos.mpr hz.1)
    simpa [r, marginal, sq] using ht
  · intro hi
    have ht : p ≤ r (x i) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (hr.tendsto.mono_left nhdsWithin_le_nhds)
        (b := 𝓝[<] (x i))
      filter_upwards [Ioo_mem_nhdsLT hi] with z hz
      have hd := hc z ⟨hz.1.le, hz.2.le.trans (hx.1.2 i)⟩
      have e := gain_increment (k i) (hf i) hz.1.le (sub_nonneg.mpr hz.2.le)
      rw [add_sub_cancel, mul_div_assoc, mul_comm (1 + z * f i)] at e
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hz.2)
      unfold r
      linarith
    simpa [r, marginal, sq] using ht

-- A curved retrofit and a linear project split three dollars at price three.
example : Clears (fun i : Bool ↦ if i then 12 else 3) (fun i ↦ if i then 1 else 0)
    (fun i ↦ if i then 2 else 4) 3 3 (fun i ↦ if i then 1 else 2) := by
  norm_num [Clears, plans, Set.mem_Icc, Pi.le_def, Responds, marginal, Bool.forall_bool]

end MathEconLibExamples.Leontief
