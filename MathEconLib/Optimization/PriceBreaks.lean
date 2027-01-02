/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.PriceFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pricing regimes on a finite lower envelope

The menu from `PriceFrontier.frontier` consists of intercepts and rates.
A crossing counts only when both bills are cheapest and their rates differ.
The largest active rate gives the left marginal value, the smallest the right.
These statements describe the envelope on the real line. For welfare, restrict
to steps with feasible plans, and take two-sided rates only at interior steps.
-/

@[expose] public section

namespace MathEconLib.Optimization.PriceFrontier

variable {L : Finset (ℝ × ℝ)} {s t : ℝ} {a b : ℝ × ℝ}

/-- Endpoint rates bound the welfare change over any finite expansion. -/
theorem Active.gain_bounds (ha : Active L s a) (hb : Active L t b) :
    (t - s) * b.2 ≤ bill b t - bill a s ∧
      bill b t - bill a s ≤ (t - s) * a.2 := by
  have h := ha.2 b hb.1
  have k := hb.2 a ha.1
  unfold bill at *
  constructor <;> linarith only [h, k]

/-- Every earlier active rate dominates every later one, even at ties. -/
theorem Active.rate_antitone (ha : Active L s a) (hb : Active L t b) (hst : s < t) :
    b.2 ≤ a.2 := by
  have h := ha.gain_bounds hb
  exact le_of_mul_le_mul_left (h.1.trans h.2) (sub_pos.mpr hst)

/-- A genuine rate change, excluding crossings above the minimum. -/
def IsBreak (L : Finset (ℝ × ℝ)) (t : ℝ) : Prop :=
  ∃ a b, Active L t a ∧ Active L t b ∧ b.2 < a.2

/-- Intersect each ordered pair with decreasing slopes and retain active ties. -/
noncomputable def breakpoints (L : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact (((L ×ˢ L).filter fun w ↦ w.2.2 < w.1.2).image
    fun w ↦ (w.2.1 - w.1.1) / (w.1.2 - w.2.2)).filter (IsBreak L)

/-- The pairwise intersection list contains exactly the genuine breaks. -/
theorem mem_breakpoints : t ∈ breakpoints L ↔ IsBreak L t := by
  classical
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨a, b, ha, hb, hlt⟩ := h
  refine Finset.mem_image.mpr ⟨(a, b),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha.1, hb.1⟩, hlt⟩, ?_⟩
  have he := le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  apply (div_eq_iff (sub_pos.mpr hlt).ne').mpr
  unfold bill at he
  linarith only [he]

/-- If an active quote ceases to be cheapest, the first lower-rate competitor
to catch it produces a genuine break. In particular a single line suffices
throughout an interval that starts and stays free of breaks. -/
theorem Active.break_of_loss (ha : Active L s a) (hst : s ≤ t)
    (hloss : ¬ Active L t a) :
    ∃ r ∈ breakpoints L, s ≤ r ∧ r < t ∧ Active L r a := by
  classical
  let F := L.filter fun k ↦ k.2 < a.2
  let hit (k : ℝ × ℝ) := (k.1 - a.1) / (a.2 - k.2)
  have slower (k) (hk : k ∈ L) (r : ℝ) (hr : s ≤ r) (h : bill k r < bill a r) :
      k ∈ F := by
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    by_contra! hle
    have he := ha.2 k hk
    unfold bill at he h
    linarith only [he, h, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hle)]
  have cheap (k) (hk : k ∈ F) (r : ℝ) : bill a r ≤ bill k r ↔ r ≤ hit k := by
    have h := (Finset.mem_filter.mp hk).2
    unfold hit bill
    rw [le_div_iff₀ (sub_pos.mpr h)]
    constructor <;> intro e <;> linarith only [e]
  have hex : ∃ k ∈ L, bill k t < bill a t := by
    by_contra! h
    exact hloss ⟨ha.1, h⟩
  obtain ⟨j, hj, hlt⟩ := hex
  have hj' := slower j hj t hst hlt
  obtain ⟨k, hk, hmin⟩ := F.exists_min_image hit ⟨j, hj'⟩
  obtain ⟨hkl, hka⟩ := Finset.mem_filter.mp hk
  have hs := (cheap k hk s).mp (ha.2 k hkl)
  have ht : hit k < t := (hmin j hj').trans_lt
    (lt_of_not_ge fun h ↦ hlt.not_ge ((cheap j hj' t).mpr h))
  have har : Active L (hit k) a := by
    refine ⟨ha.1, fun i hi ↦ ?_⟩
    by_contra! h
    have hi' := slower i hi _ hs h
    exact h.not_ge ((cheap i hi' _).mpr (hmin i hi'))
  have he : bill k (hit k) = bill a (hit k) := by
    have eq : k.1 - a.1 = hit k * (a.2 - k.2) :=
      (div_eq_iff (sub_pos.mpr hka).ne').mp rfl
    unfold bill
    linarith only [eq]
  have hkr : Active L (hit k) k :=
    ⟨hkl, fun i hi ↦ he.le.trans (har.2 i hi)⟩
  exact ⟨_, mem_breakpoints.mpr ⟨a, k, har, hkr, hka⟩, hs, ht, har⟩

private theorem small (g d : ℝ) (hg : 0 ≤ g) (hd : g = 0 → d ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h < δ → h * d ≤ g := by
  rcases le_or_gt d 0 with h | h
  · exact ⟨1, zero_lt_one, fun _ hz _ ↦ (mul_nonpos_of_nonneg_of_nonpos hz h).trans hg⟩
  have hpos : 0 < g := hg.lt_of_ne fun e ↦ h.not_ge (hd e.symm)
  exact ⟨g / d, div_pos hpos h, fun _ _ he ↦ ((lt_div_iff₀ h).mp he).le⟩

private theorem persists (ha : Active L t a) (r : ℝ)
    (hex : ∀ k, Active L t k → r * (a.2 - k.2) ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h < δ → Active L (t + h * r) a := by
  classical
  have step (k : ℝ × ℝ) (hk : k ∈ L) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h < δ →
        bill a (t + h * r) ≤ bill k (t + h * r) := by
    have aux : bill k t - bill a t = 0 → r * (a.2 - k.2) ≤ 0 := by
      intro e
      exact hex k ⟨hk, fun w hw ↦ (sub_eq_zero.mp e).le.trans (ha.2 w hw)⟩
    obtain ⟨δ, hδ, hh⟩ := small _ _ (sub_nonneg.mpr (ha.2 k hk)) aux
    refine ⟨δ, hδ, fun h hz he ↦ ?_⟩
    have hb := hh h hz he
    unfold bill at hb ⊢
    linarith only [hb]
  choose δ hδ hstep using step
  have hk := ha.1
  let f (w : {k // k ∈ L}) := δ w.1 w.2
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image Finset.univ f
    ⟨⟨a, hk⟩, Finset.mem_univ _⟩
  exact ⟨f w, hδ _ _, fun h hz he ↦ ⟨ha.1, fun j hj ↦
    hstep j hj h hz (he.trans_le (hw ⟨j, hj⟩ (Finset.mem_univ _)))⟩⟩

/-- Exact one-sided affine regimes at every point, with a strict drop in rate
precisely at the listed breakpoints. -/
theorem local_regimes (hL : L.Nonempty) (t : ℝ) :
    ∃ a b δ, 0 < δ ∧
      (∀ h : ℝ, 0 ≤ h → h < δ → Active L (t - h) a ∧ Active L (t + h) b) ∧
      b.2 ≤ a.2 ∧ (t ∈ breakpoints L ↔ b.2 < a.2) := by
  classical
  let F := L.filter (Active L t)
  have hF : F.Nonempty := by
    obtain ⟨k, hk, he⟩ := L.exists_min_image (fun k ↦ bill k t) hL
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hk, he⟩⟩
  obtain ⟨a, ha, hmax⟩ := F.exists_max_image Prod.snd hF
  obtain ⟨b, hb, hmin⟩ := F.exists_min_image Prod.snd hF
  have aa := (Finset.mem_filter.mp ha).2
  have ab := (Finset.mem_filter.mp hb).2
  have mem (k) (hk : Active L t k) : k ∈ F := Finset.mem_filter.mpr ⟨hk.1, hk⟩
  obtain ⟨u, hu, hleft⟩ := persists aa (-1) fun k hk ↦ by
    linarith only [hmax k (mem k hk)]
  obtain ⟨v, hv, hright⟩ := persists ab 1 fun k hk ↦ by
    linarith only [hmin k (mem k hk)]
  refine ⟨a, b, min u v, lt_min hu hv, ?_, hmin a ha, ?_⟩
  · intro h hz he
    obtain ⟨hl, hr⟩ := lt_min_iff.mp he
    simpa [sub_eq_add_neg] using And.intro (hleft h hz hl) (hright h hz hr)
  · rw [mem_breakpoints]
    refine ⟨?_, fun h ↦ ⟨a, b, aa, ab, h⟩⟩
    rintro ⟨i, j, hi, hj, h⟩
    exact (hmin j (mem j hj)).trans_lt (h.trans_le (hmax i (mem i hi)))

end MathEconLib.Optimization.PriceFrontier
