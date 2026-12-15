/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Ring

/-!
# Accumulation and exit from joint low states

Implications of equations (12)–(16) under the stated persistence and viability hypotheses.

On every infinite viable path with persistent innovation at positive scale,
effective land diverges. This does not assume that population diverges. A
finite education trigger then precludes infinitely many joint low states.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

/-- The hypotheses concern the primitives, independently of the initial state. -/
structure LowPhase (P : Model) (b : ℝ) : Prop where
  regular : P.Regular
  cheap : P.q < P.γ
  trigger : 0 < b
  corner : ∀ g, 0 ≤ g → g ≤ b → P.E g = 0
  floor : ∃ k : ℝ, 0 < k ∧ ∀ g, 0 ≤ g → g ≤ b → k ≤ P.h 0 g
  persistent : ∀ l : ℝ, 0 < l → ∃ δ : ℝ, 0 < δ ∧
    ∀ e L, 0 ≤ e → l ≤ L → δ ≤ P.innov e L

variable {P : Model} {b : ℝ} {s : ℕ → State}

theorem low_cap (h : LowPhase P b) :
    ∃ M : ℝ, 0 < M ∧ ∀ a, viable P a → a.e = 0 → a.g ≤ b →
      z P a ≤ frontier P → a.x ≤ M := by
  obtain ⟨k, hk, hfloor⟩ := h.floor
  have hp : 0 < 1 - P.α := sub_pos.mpr h.regular.2.1
  have hK := Real.rpow_pos_of_pos hk P.α
  have hF := div_pos h.regular.2.2.2.2.1 (sub_pos.mpr h.regular.2.2.2.1)
  have hr : 0 < frontier P / k ^ P.α := div_pos hF hK
  refine ⟨(frontier P / k ^ P.α) ^ ((1 - P.α)⁻¹), Real.rpow_pos_of_pos hr _, ?_⟩
  intro a v he hg hz
  apply (Real.rpow_le_rpow_iff v.2.2.1.le (Real.rpow_pos_of_pos hr _).le hp).mp
  rw [Real.rpow_inv_rpow hr.le hp.ne', le_div_iff₀ hK, mul_comm]
  unfold z at hz
  rw [he] at hz
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hk.le (hfloor _ v.2.1 hg) h.regular.1.le)
    (Real.rpow_pos_of_pos v.2.2.1 _).le).trans hz

theorem effective_land_diverges (h : LowPhase P b)
    (hv : ∀ t, viable P (s t)) (hs : ∀ t, s (t + 1) = step P (s t)) :
    Tendsto (fun t => (s t).x * (s t).L) atTop atTop := by
  let A := fun t => (s t).x * (s t).L
  have ha : ∀ t, 0 < A t := fun t => mul_pos (hv t).2.2.1 (hv t).2.2.2.1
  have hg (t : ℕ) : 0 ≤ rate P (s t) :=
    h.regular.2.2.2.2.2.2.2.2.2 _ _ (hv t).1 (hv t).2.2.2.1
  have hd (t : ℕ) : A (t + 1) - A t = rate P (s t) * A t := by
    dsimp [A]
    rw [hs, accumulation h.regular (hv t)]
    ring
  have hm : Monotone A := monotone_nat_of_le_succ fun t =>
    sub_nonneg.mp ((hd t).symm ▸ mul_nonneg (hg t) (ha t).le : 0 ≤ A (t + 1) - A t)
  rcases tendsto_atTop_of_monotone hm with hh|⟨l, hl⟩
  · exact hh
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ t in atTop, rate P (s t) < δ := by
    have hf := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
    filter_upwards [hf.eventually (gt_mem_nhds (show l - l < δ * A 0 by
      rw [sub_self]; exact mul_pos hδ (ha 0)))] with t ht
    change A (t + 1) - A t < δ * A 0 at ht
    rw [hd] at ht
    exact lt_of_not_ge fun hge => ht.not_ge
      (mul_le_mul hge (hm (Nat.zero_le t)) (ha 0).le (hg t))
  have htiny (l' : ℝ) (hl' : 0 < l') : ∀ᶠ t in atTop, (s t).L < l' := by
    obtain ⟨δ, hδ, htech⟩ := h.persistent l' hl'
    filter_upwards [hsmall δ hδ] with t ht
    exact lt_of_not_ge fun hge => ht.not_ge (htech _ _ (hv t).1 hge)
  obtain ⟨M, hM, cap⟩ := low_cap h
  have hlarge : ∀ᶠ t in atTop, M < (s t).x := by
    filter_upwards [htiny (A 0 / M) (div_pos (ha 0) hM)] with t ht
    rw [lt_div_iff₀ hM, mul_comm] at ht
    exact lt_of_mul_lt_mul_right (ht.trans_le (hm (Nat.zero_le t))) (hv t).2.2.2.1.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hsmall b h.trigger).and hlarge)
  have hup (t : ℕ) (ht : N ≤ t) : (s (t + 1)).L ≤ (s (t + 1 + 1)).L := by
    have hn := hN (t + 1) (Nat.le_succ_of_le ht)
    have he : (s (t + 1)).e = 0 := by rw [hs]; exact h.corner _ (hg t) (hN t ht).1.le
    have hb : (s (t + 1)).g ≤ b := by rw [hs]; exact (hN t ht).1.le
    have hz : frontier P < z P (s (t + 1)) :=
      lt_of_not_ge fun hh => hn.2.not_ge (cap _ (hv _) he hb hh)
    have hw := (frontier_iff h.regular
      (h.regular.2.2.2.2.1.trans (hv (t + 1)).2.2.2.2)).mp hz.le
    rw [hs (t + 1)]
    change _ ≤ births P (s (t + 1)) * (s (t + 1)).L
    rw [le_mul_iff_one_le_left (hv (t + 1)).2.2.2.1, births, time, min_eq_left hw,
      cost, school, h.corner _ (hg _) hn.1.le, mul_zero, add_zero]
    exact (one_le_div h.regular.2.2.2.2.2.1).mpr h.cheap.le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (htiny _ (hv (N + 1)).2.2.2.1)
  have lower (t : ℕ) (ht : N ≤ t) : (s (N + 1)).L ≤ (s (t + 1)).L := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (hup t ht)
  exact ((hn (N + n + 1) (by omega)).not_ge (lower (N + n) (by omega))).elim

/-- A finite population trigger excludes infinitely many simultaneous returns to
zero education and a binding consumption floor. Either condition alone is weaker. -/
theorem eventual_exit (h : LowPhase P b)
    (hv : ∀ t, viable P (s t)) (hs : ∀ t, s (t + 1) = step P (s t))
    (active : ∀ g, b < g → 0 < P.E g)
    {B : ℝ}
    (trigger : ∀ e L, 0 ≤ e → B ≤ L → b < P.innov e L) :
    ∀ᶠ t in atTop, 0 < (s t).e ∨ frontier P < z P (s t) := by
  obtain ⟨M, hM, cap⟩ := low_cap h
  have hγ := h.regular.2.2.1
  have hq := h.regular.2.2.2.2.2.1
  filter_upwards [(effective_land_diverges h hv hs).eventually
    (eventually_gt_atTop (M * (P.γ / P.q * B))), eventually_ge_atTop 1] with t ht ht1
  by_cases he : 0 < (s t).e
  · exact Or.inl he
  right
  have he0 := le_antisymm (not_lt.mp he) (hv t).1
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hschool : school P (s u) = 0 := by rw [hs] at he0; exact he0
  have hg : rate P (s u) ≤ b :=
    le_of_not_gt fun hgt => (active _ hgt).ne' hschool
  have hL : (s u).L ≤ B := le_of_not_gt fun hgt =>
    hg.not_gt (trigger _ _ (hv u).1 hgt.le)
  have hn : (s (u + 1)).L ≤ P.γ / P.q * B := by
    rw [hs u]
    change births P (s u) * _ ≤ _
    rw [births, hschool, cost, mul_zero, add_zero]
    exact mul_le_mul (div_le_div_of_nonneg_right (min_le_left _ _) hq.le)
      hL (hv u).2.2.2.1.le (div_pos hγ hq).le
  have hg' : (s (u + 1)).g ≤ b := by rw [hs]; exact hg
  exact lt_of_not_ge fun hz => ht.not_ge (mul_le_mul (cap _ (hv _) he0 hg' hz)
    hn (hv _).2.2.2.1.le hM.le)

end MathEconLibExamples.Macroeconomics.GalorWeil
end
