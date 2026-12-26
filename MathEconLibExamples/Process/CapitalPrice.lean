/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

/-!
# A common capital price for a finite firm

Plants have continuous concave values on nonnegative spending. A positive
budget provides a strictly feasible allocation. Secants from the optimum to
overspending plans determine a supporting price without smoothness assumptions.
-/

@[expose] public section

namespace MathEconLibExamples.CapitalPrice

open MathEconLib MathEconLib.Preferences

variable {I : Type*} [Fintype I]

/-- Total capital committed. -/
noncomputable def spend (x : I → ℝ) : ℝ := ∑ i, x i

/-- Sum of the plant values. -/
noncomputable def value (v : I → ℝ → ℝ) (x : I → ℝ) : ℝ := ∑ i, v i (x i)

/-- The firm may leave funds unused. -/
def menu (B : ℝ) : Set (I → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ spend x ≤ B}

variable {v : I → ℝ → ℝ} {B : ℝ} {x y z : I → ℝ}

theorem exists_plan (hB : 0 ≤ B) (hv : ∀ i, ContinuousOn (v i) (Set.Ici 0)) :
    ∃ x, x ∈ Choice.maximizers (Preference.ofUtility (value v)) (menu B) := by
  have he : menu B = Set.Icc (0 : I → ℝ) (fun _ ↦ B) ∩ {x | spend x ≤ B} := by
    ext y
    exact ⟨fun h ↦ ⟨⟨h.1, fun i ↦ (Finset.single_le_sum
      (f := y) (fun j _ ↦ h.1 j) (Finset.mem_univ i)).trans h.2⟩, h.2⟩,
      fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hc : IsCompact (menu (I := I) B) := by
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_le
      (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hn : (menu (I := I) B).Nonempty := ⟨0, by simp [menu, spend, hB]⟩
  have hf : ContinuousOn (value v) (menu B) :=
    continuousOn_finsetSum _ fun i _ ↦ (hv i).comp (continuous_apply i).continuousOn
      (fun _ h ↦ h.1 i)
  obtain ⟨x, hx, best⟩ := hc.exists_isMaxOn hn hf
  refine ⟨x, ?_⟩
  rw [Choice.mem_maximizers_ofUtility]
  exact ⟨hx, fun _ h ↦ best h⟩

private theorem secants (hv : ∀ i, ConcaveOn ℝ (Set.Ici 0) (v i))
    (best : ∀ w ∈ menu B, value v w ≤ value v x)
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) (h : spend z < B) (k : B < spend y) :
    (value v y - value v x) / (spend y - B) ≤
      (value v x - value v z) / (B - spend z) := by
  let a := (B - spend z) / (spend y - spend z)
  let b := (spend y - B) / (spend y - spend z)
  have hd := sub_pos.mpr (h.trans k)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h.le) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr k.le) hd.le
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, show B - spend z + (spend y - B) = spend y - spend z by ring,
      div_self hd.ne']
  let w := fun i ↦ a * y i + b * z i
  have hw : w ∈ menu B := by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy i)) (mul_nonneg hb (hz i)), ?_⟩
    have he : spend w = a * spend y + b * spend z := by
      simp only [spend, w, Finset.sum_add_distrib, Finset.mul_sum]
    rw [he]
    apply le_of_eq
    unfold a b
    field_simp
    ring
  have hf : a * value v y + b * value v z ≤ value v x := by
    refine le_trans ?_ (best w hw)
    unfold value
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hv i).2 (hy i) (hz i) ha hb hab
  unfold a b at hf
  rw [div_le_div_iff₀ (sub_pos.mpr k) (sub_pos.mpr h)]
  field_simp at hf
  linarith

/-- Every optimal plan has a least nonnegative supporting price for aggregate spending. -/
theorem support (hB : 0 < B) (hv : ∀ i, ConcaveOn ℝ (Set.Ici 0) (v i))
    (hx : x ∈ Choice.maximizers (Preference.ofUtility (value v)) (menu B)) :
    ∃ p : ℝ, IsLeast {a : ℝ | 0 ≤ a ∧ ∀ y, (∀ i, 0 ≤ y i) →
      value v y - value v x ≤ a * (spend y - B)} p := by
  rw [Choice.mem_maximizers_ofUtility] at hx
  have best : ∀ w ∈ menu B, value v w ≤ value v x := fun _ h ↦ hx.2 h
  let S := {t : ℝ | t = 0 ∨ ∃ y, (∀ i, 0 ≤ y i) ∧ B < spend y ∧
    t = (value v y - value v x) / (spend y - B)}
  have hz : (0 : ℝ) ∈ S := Or.inl rfl
  have ub (z : I → ℝ) (hn : ∀ i, 0 ≤ z i) (hl : spend z < B) :
      (value v x - value v z) / (B - spend z) ∈ upperBounds S := by
    rintro t (rfl | ⟨y, hy, hk, rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (best z ⟨hn, hl.le⟩)) (sub_nonneg.mpr hl.le)
    · exact secants hv best hy hn hl hk
  have hbd : BddAbove S := ⟨_, ub 0 (fun _ ↦ le_rfl) (by simpa [spend] using hB)⟩
  refine ⟨sSup S, ⟨le_csSup hbd hz, fun y hy ↦ ?_⟩, ?_⟩
  swap
  · rintro a ⟨ha, h⟩
    apply csSup_le ⟨_, hz⟩
    rintro t (rfl | ⟨y, hy, hk, rfl⟩)
    · exact ha
    · exact (div_le_iff₀ (sub_pos.mpr hk)).mpr (h y hy)
  rcases lt_trichotomy (spend y) B with h | h | h
  · have m := (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le ⟨_, hz⟩ (ub y hy h))
    linarith
  · rw [h, sub_self, mul_zero]
    exact sub_nonpos.mpr (best y ⟨hy, h.le⟩)
  · exact (div_le_iff₀ (sub_pos.mpr h)).mp (le_csSup hbd (Or.inr ⟨y, hy, h, rfl⟩))

/-- A dual plan prices capital and gives a separate affine upper bound for each plant. -/
def dual (v : I → ℝ → ℝ) (p : ℝ) (r : I → ℝ) : Prop :=
  0 ≤ p ∧ ∀ i, ∀ t : ℝ, 0 ≤ t → v i t ≤ p * t + r i

/-- A supporting price decentralizes the optimum. Each plant independently
maximizes its return net of the charge and idle capital has zero value. -/
theorem decentralize (hB : 0 < B) (hv : ∀ i, ConcaveOn ℝ (Set.Ici 0) (v i))
    (hx : x ∈ Choice.maximizers (Preference.ofUtility (value v)) (menu B)) :
    ∃ p : ℝ, p * (B - spend x) = 0 ∧ dual v p (fun i ↦ v i (x i) - p * x i) := by
  classical
  obtain ⟨p, ⟨hp, hs⟩, _⟩ := support hB hv hx
  rw [Choice.mem_maximizers_ofUtility] at hx
  have he : p * (B - spend x) = 0 := by
    have hh := hs x hx.1.1
    linarith [mul_nonneg hp (sub_nonneg.mpr hx.1.2)]
  refine ⟨p, he, hp, fun i t ht ↦ ?_⟩
  let y := Function.update x i t
  have hy : ∀ j, 0 ≤ y j := by
    intro j
    by_cases h : j = i
    · subst j; simpa [y] using ht
    · simpa [y, h] using hx.1.1 j
  have one (f : I → ℝ → ℝ) : value f y - value f x = f i t - f i (x i) := by
    unfold value
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [y]
    · intro j _ h; simp [y, h]
    · simp
  have hw : spend y - spend x = t - x i := one (fun _ z ↦ z)
  have hh := hs y hy
  rw [one v] at hh
  linarith [congrArg (p * ·) hw]

variable {p : ℝ} {r : I → ℝ}

/-- The duality gap splits into priced slack and the individual plant gaps. -/
theorem gap (v : I → ℝ → ℝ) (x r : I → ℝ) (B p : ℝ) :
    p * B + spend r - value v x = p * (B - spend x) +
      ∑ i, (p * x i + r i - v i (x i)) := by
  simp only [value, spend, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Every dual plan bounds every feasible return, with exact equality conditions. -/
theorem bound_and_eq (hd : dual v p r) (hx : x ∈ menu B) :
    value v x ≤ p * B + spend r ∧
    (value v x = p * B + spend r ↔
      p * (B - spend x) = 0 ∧ ∀ i, v i (x i) = p * x i + r i) := by
  have hs := mul_nonneg hd.1 (sub_nonneg.mpr hx.2)
  have hn := fun i (_ : i ∈ Finset.univ) ↦ sub_nonneg.mpr (hd.2 i _ (hx.1 i))
  have ht := Finset.sum_nonneg hn
  rw [← sub_nonneg, eq_comm, ← sub_eq_zero, gap]
  refine ⟨add_nonneg hs ht, ?_⟩
  rw [add_eq_zero_iff_of_nonneg hs ht, Finset.sum_eq_zero_iff_of_nonneg hn]
  simp [sub_eq_zero, eq_comm]

/-- One price and one vector of plant intercepts work for every optimal allocation.
Both the firm's maximum and the dual minimum are attained. -/
theorem strong_duality (hB : 0 < B)
    (hc : ∀ i, ContinuousOn (v i) (Set.Ici 0))
    (hv : ∀ i, ConcaveOn ℝ (Set.Ici 0) (v i)) :
    ∃ x p r, x ∈ menu B ∧ dual v p r ∧ value v x = p * B + spend r ∧
      IsLeast {t | ∃ a b, dual v a b ∧ t = a * B + spend b} (value v x) ∧
      ∀ y, y ∈ Choice.maximizers (Preference.ofUtility (value v)) (menu B) ↔
        y ∈ menu B ∧ p * (B - spend y) = 0 ∧ ∀ i, v i (y i) = p * y i + r i := by
  obtain ⟨x, hx⟩ := exists_plan hB.le hc
  obtain ⟨p, hs, hd⟩ := decentralize hB hv hx
  rw [Choice.mem_maximizers_ofUtility] at hx
  let r := fun i ↦ v i (x i) - p * x i
  have he : value v x = p * B + spend r :=
    (bound_and_eq hd hx.1).2.mpr ⟨hs, fun i ↦ by ring⟩
  refine ⟨x, p, r, hx.1, hd, he, ⟨⟨p, r, hd, he⟩, ?_⟩, fun y ↦ ?_⟩
  · rintro _ ⟨a, b, h, rfl⟩
    exact (bound_and_eq h hx.1).1
  · rw [Choice.mem_maximizers_ofUtility]
    constructor
    · rintro ⟨hy, best⟩
      refine ⟨hy, (bound_and_eq hd hy).2.mp (le_antisymm (bound_and_eq hd hy).1 ?_)⟩
      rw [← he]
      exact best hx.1
    · rintro ⟨hy, ht⟩
      exact ⟨hy, fun _ hz ↦ (bound_and_eq hd hz).1.trans_eq
        ((bound_and_eq hd hy).2.mpr ht).symm⟩

/-- At zero budget a square-root plant has no finite supporting charge.
Testing the square of 1/(p+1) defeats every proposed nonnegative price. -/
example : ¬ ∃ p : ℝ, dual (fun _ : Unit ↦ Real.sqrt) p (fun _ ↦ 0) := by
  rintro ⟨p, hp, h⟩
  have hd : 0 < p + 1 := by linarith
  have ht : 0 < 1 / (p + 1) := one_div_pos.mpr hd
  have hu := h () ((1 / (p + 1)) ^ 2) (sq_nonneg _)
  simp only [Real.sqrt_sq ht.le, add_zero] at hu
  field_simp at hu
  linarith

end MathEconLibExamples.CapitalPrice
