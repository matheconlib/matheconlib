/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.PriceBreaks
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal investment on a finite welfare frontier

A planner chooses expansion in a financed interval [0,B]. The gross benefit
is the least affine bill. For an LP interpretation via `PriceFrontier.frontier`,
the whole financed segment must be feasible. The cost is k t + g t², with
nonnegative curvature g. The linear term can include a per-unit subsidy.

See Boyd and Vandenberghe, *Convex Optimization* (2004), §4.2.3. Here a
one-sided test permits corners, tied rates and a singleton feasible interval.
-/

@[expose] public section

namespace MathEconLib.Optimization.Investment

open MathEconLib.Optimization.PriceFrontier

variable {L : Finset (ℝ × ℝ)} {k g B t s : ℝ}

/-- Welfare after paying for expansion. -/
noncomputable def net (hL : L.Nonempty) (k g t : ℝ) : ℝ :=
  L.inf' hL (fun a ↦ bill a t) - (k * t + g * t ^ 2)

/-- The proposed investment is affordable and maximizes net welfare. -/
def Optimal (hL : L.Nonempty) (k g B t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ B ∧ ∀ s, 0 ≤ s → s ≤ B → net hL k g s ≤ net hL k g t

/-- A rate high enough to rule out cuts and one low enough to rule out
increases. Each comparison is required only when the move is available. -/
def Certified (L : Finset (ℝ × ℝ)) (k g B t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ B ∧ ∃ a b, Active L t a ∧ Active L t b ∧
    (0 < t → k + 2 * g * t ≤ a.2) ∧ (t < B → b.2 ≤ k + 2 * g * t)

/-- A finite financing limit ensures attainment even with a signed linear cost. -/
theorem exists_optimal (hL : L.Nonempty) (k g : ℝ) (hB : 0 ≤ B) :
    ∃ t, Optimal hL k g B t := by
  have hc : Continuous (net hL k g) := by
    have hf : Continuous (fun t ↦ L.inf' hL (fun a ↦ bill a t)) :=
      Continuous.finset_inf'_apply (f := bill) hL fun a _ ↦
        continuous_const.add (continuous_id.mul continuous_const)
    exact hf.sub ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 2)))
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hB) hc.continuousOn
  exact ⟨t, ht.1, ht.2, fun _ hs hb ↦ hm ⟨hs, hb⟩⟩

private theorem value (hL : L.Nonempty) {a : ℝ × ℝ} (ha : Active L t a) :
    net hL k g t = bill a t - (k * t + g * t ^ 2) := by
  unfold net
  rw [le_antisymm (Finset.inf'_le (fun i ↦ bill i t) ha.1)
    (Finset.le_inf' hL _ ha.2)]

/-- An optimal certificate bounds the loss from any affordable deviation.
Positive curvature gives a strictly positive loss for every different choice. -/
theorem Certified.loss (h : Certified L k g B t) (hL : L.Nonempty)
    (hs : 0 ≤ s) (hb : s ≤ B) :
    g * (s - t) ^ 2 ≤ net hL k g t - net hL k g s := by
  obtain ⟨_, _, a, b, ha, hbb, hl, hr⟩ := h
  have aux (i : ℝ × ℝ) (hi : Active L t i)
      (hm : (s - t) * (i.2 - (k + 2 * g * t)) ≤ 0) :
      g * (s - t) ^ 2 ≤ net hL k g t - net hL k g s := by
    rw [value hL hi]
    have he : net hL k g s ≤ bill i s - (k * s + g * s ^ 2) :=
      sub_le_sub (Finset.inf'_le _ hi.1) le_rfl
    unfold bill at he ⊢
    linarith only [he, hm]
  rcases lt_trichotomy s t with he | he | he
  · exact aux a ha (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.le)
      (sub_nonneg.mpr (hl (hs.trans_lt he))))
  · simp [he]
  · exact aux b hbb (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he.le)
      (sub_nonpos.mpr (hr (he.trans_le hb))))

private theorem small_step (hg : 0 ≤ g) {δ m r : ℝ} (hd : 0 < δ)
    (hm : 0 < m) (hr : 0 < r) :
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ h ≤ m ∧ g * h < r := by
  have hg' : 0 < g + 1 := by linarith
  let h := min (min (δ / 2) m) (r / (g + 1))
  have hp : 0 < h := lt_min (lt_min (half_pos hd) hm) (div_pos hr hg')
  have he : h * (g + 1) ≤ r := (le_div_iff₀ hg').mp (min_le_right _ _)
  exact ⟨h, hp, ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hd),
    (min_le_left _ _).trans (min_le_right _ _), by linarith only [hp, he]⟩

variable {hL : L.Nonempty}

/-- The one-sided rate test is necessary and sufficient. It permits a
strict rate drop across marginal cost and does not require an exact tie. -/
theorem optimal_iff (hg : 0 ≤ g) : Optimal hL k g B t ↔ Certified L k g B t := by
  constructor
  · rintro ⟨ht, hb, ho⟩
    obtain ⟨a, b, δ, hd, hreg, _, _⟩ := local_regimes hL t
    have h0 : Active L t a ∧ Active L t b := by simpa using hreg 0 le_rfl hd
    refine ⟨ht, hb, a, b, h0.1, h0.2, ?_, ?_⟩
    · intro hpos
      by_contra! he
      obtain ⟨h, hh, hδ, hm, hr⟩ := small_step hg hd hpos (sub_pos.mpr he)
      have hle := ho (t - h) (sub_nonneg.mpr hm) (by linarith)
      rw [value hL (hreg h hh.le hδ).1, value hL h0.1] at hle
      unfold bill at hle
      linarith only [hle, mul_lt_mul_of_pos_left hr hh]
    · intro hpos
      by_contra! he
      obtain ⟨h, hh, hδ, hm, hr⟩ := small_step hg hd (sub_pos.mpr hpos) (sub_pos.mpr he)
      have hle := ho (t + h) (add_nonneg ht hh.le) (by linarith)
      rw [value hL (hreg h hh.le hδ).2, value hL h0.2] at hle
      unfold bill at hle
      linarith only [hle, mul_lt_mul_of_pos_left hr hh]
  · intro h
    exact ⟨h.1, h.2.1, fun _ hs hb ↦ sub_nonneg.mp
      ((mul_nonneg hg (sq_nonneg _)).trans (h.loss hL hs hb))⟩

/-- Strictly increasing marginal cost gives a unique optimal amount. -/
theorem Optimal.unique (ht : Optimal hL k g B t) (hs : Optimal hL k g B s)
    (hg : 0 < g) : s = t := by
  by_contra h
  have hl := ((optimal_iff hg.le).mp ht).loss hL hs.1 hs.2.1
  exact (mul_pos hg (sq_pos_of_ne_zero (sub_ne_zero.mpr h))).not_ge
    (hl.trans (sub_nonpos.mpr (hs.2.2 _ ht.1 ht.2.1)))

/-- Every interior optimum is a breakpoint or has an active rate exactly
equal to marginal cost. At constant cost the second case allows flat regions. -/
theorem Optimal.interior (ht : Optimal hL k g B t) (hg : 0 ≤ g)
    (hl : 0 < t) (hr : t < B) :
    t ∈ breakpoints L ∨ ∃ a, Active L t a ∧ a.2 = k + 2 * g * t := by
  obtain ⟨_, _, a, b, ha, hb, h₁, h₂⟩ := (optimal_iff hg).mp ht
  rcases (h₁ hl).eq_or_lt with e | h
  · exact Or.inr ⟨a, ha, e.symm⟩
  · exact Or.inl (mem_breakpoints.mpr ⟨a, b, ha, hb, (h₂ hr).trans_lt h⟩)

/-- With constant marginal cost, every amount between two optima is optimal. -/
theorem Optimal.between (hs : Optimal hL k 0 B s) (ht : Optimal hL k 0 B t)
    {r : ℝ} (hl : s ≤ r) (hr : r ≤ t) : Optimal hL k 0 B r := by
  obtain ⟨a, ha, he⟩ := L.exists_min_image (fun i ↦ bill i r) hL
  refine ⟨hs.1.trans hl, hr.trans ht.2.1, fun z hz hB ↦ ?_⟩
  rw [value hL (show Active L r a from ⟨ha, he⟩)]
  have aux (w : ℝ) : net hL k 0 w ≤ bill a w - (k * w + 0 * w ^ 2) :=
    sub_le_sub (Finset.inf'_le _ ha) le_rfl
  rcases le_total k a.2 with h | h
  · refine ((hs.2.2 z hz hB).trans (aux s)).trans ?_
    unfold bill
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)]
  · refine ((ht.2.2 z hz hB).trans (aux t)).trans ?_
    unfold bill
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]

/-- Affordable endpoints, breaks and stationary points of individual pieces.
At zero curvature only endpoints and breaks are needed. -/
noncomputable def candidates (L : Finset (ℝ × ℝ)) (k g B : ℝ) : Finset ℝ := by
  classical
  exact (insert 0 (insert B (breakpoints L ∪
    (if g = 0 then ∅ else L.image fun a ↦ (a.2 - k) / (2 * g))))).filter
      fun t ↦ 0 ≤ t ∧ t ≤ B

/-- Finite search is sufficient even if the optimum is an entire interval. -/
theorem exists_candidate (hL : L.Nonempty) (k : ℝ) (hg : 0 ≤ g) (hB : 0 ≤ B) :
    ∃ t ∈ candidates L k g B, Optimal hL k g B t := by
  classical
  obtain ⟨t, ht⟩ := exists_optimal hL k g hB
  rcases ht.1.eq_or_lt with e | hl
  · subst t
    exact ⟨0, by simp [candidates, hB], ht⟩
  rcases ht.2.1.eq_or_lt with e | hr
  · subst t
    exact ⟨B, by simp [candidates, hB], ht⟩
  rcases ht.interior hg hl hr with hb | ⟨a, ha, he⟩
  · exact ⟨t, by simp [candidates, hb, hl.le, hr.le], ht⟩
  rcases hg.eq_or_lt with e | hp
  · subst g
    simp only [mul_zero, zero_mul, add_zero] at he
    have flat (r : ℝ) (h₁ : 0 ≤ r) (h₂ : r ≤ B) (h : Active L r a) :
        Optimal hL k 0 B r := by
      apply (optimal_iff le_rfl).mpr
      exact ⟨h₁, h₂, a, a, h, h, fun _ ↦ by simp [he], fun _ ↦ by simp [he]⟩
    by_cases h : Active L B a
    · exact ⟨B, by simp [candidates, hB], flat B hB le_rfl h⟩
    obtain ⟨r, hb, htr, hrB, har⟩ := ha.break_of_loss hr.le h
    have hz := hl.le.trans htr
    exact ⟨r, by simp [candidates, hb, hz, hrB.le], flat r hz hrB.le har⟩
  · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)), hl.le, hr.le⟩, ht⟩
    rw [ite_eq_right hp.ne']
    exact Finset.mem_image.mpr ⟨a, ha.1, (div_eq_iff (mul_pos zero_lt_two hp).ne').mpr
      (by linarith only [he])⟩

/-- A candidate wins the finite comparison exactly when it wins globally. -/
theorem candidate_iff (hg : 0 ≤ g) (ht : t ∈ candidates L k g B) :
    Optimal hL k g B t ↔ ∀ s ∈ candidates L k g B, net hL k g s ≤ net hL k g t := by
  obtain ⟨hz, hb⟩ := (Finset.mem_filter.mp ht).2
  constructor
  · intro h s hs
    obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp hs).2
    exact h.2.2 s hl hr
  · intro h
    obtain ⟨r, hr, ho⟩ := exists_candidate hL k hg (hz.trans hb)
    exact ⟨hz, hb, fun s hl hu ↦ (ho.2.2 s hl hu).trans (h r hr)⟩

open MathEconLib.Optimization.FiniteLP

/-- Joint investment and production. If the financed segment is feasible and
there is one supporting quote, a certified investment and an attaining plan
beat every affordable alternative, including changes in the delivery targets. -/
theorem exists_plan {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
    {A : Matrix R I ℝ} {S : Matrix J I ℝ} {c : I → ℝ}
    {p b u : R → ℝ} {q d v : J → ℝ}
    (hp : Supports A S c p q) (hB : 0 ≤ B) (k : ℝ) (hg : 0 ≤ g)
    (hf : ∀ t : ℝ, 0 ≤ t → t ≤ B → ∃ x, Balanced A (b + t • u) S (d + t • v) x) :
    ∃ t x, 0 ≤ t ∧ t ≤ B ∧ Balanced A (b + t • u) S (d + t • v) x ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ B → ∀ y, Balanced A (b + s • u) S (d + s • v) y →
        dotProduct c y - (k * s + g * s ^ 2) ≤ dotProduct c x - (k * t + g * t ^ 2) := by
  obtain ⟨M, hm, _, _, hfront⟩ := frontier hp b u d v
  have step (r : ℝ) (hz : 0 ≤ r) (hb : r ≤ B) :
      ∃ x, Balanced A (b + r • u) S (d + r • v) x ∧
        net hm k g r = dotProduct c x - (k * r + g * r ^ 2) ∧
        ∀ y, Balanced A (b + r • u) S (d + r • v) y → dotProduct c y ≤ dotProduct c x := by
    obtain ⟨z, hz'⟩ := hf r hz hb
    obtain ⟨x, hx, ho, he⟩ := hfront r z hz'
    obtain ⟨a, ha, hmin⟩ := M.exists_min_image (fun i ↦ bill i r) hm
    have hact : Active M r a := ⟨ha, hmin⟩
    exact ⟨x, hx, by rw [value hm hact, (he a ha).mp hact], ho⟩
  obtain ⟨r, _, hr⟩ := exists_candidate hm k hg hB
  obtain ⟨x, hx, he, _⟩ := step r hr.1 hr.2.1
  refine ⟨r, x, hr.1, hr.2.1, hx, fun w hw hwB y hy ↦ ?_⟩
  obtain ⟨z, _, hz, ho⟩ := step w hw hwB
  have hle := hr.2.2 w hw hwB
  rw [hz, he] at hle
  exact (sub_le_sub (ho y hy) le_rfl).trans hle

end MathEconLib.Optimization.Investment
