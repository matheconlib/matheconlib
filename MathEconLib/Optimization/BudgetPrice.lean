/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Supporting prices for a single scarce resource

The choice space need not carry a vector space structure. It suffices to implement
each strict mixture with weakly lower use and weakly higher reward. A strictly
feasible choice bounds the slopes of all profitable over-budget deviations.
-/

@[expose] public section

namespace MathEconLib.BudgetPrice

variable {X : Type*} {cost reward : X → ℝ} {B D p q : ℝ} {x y : X}

/-- A global affine upper bound passing through the achieved budget value. -/
def Supports (cost reward : X → ℝ) (B : ℝ) (x : X) (p : ℝ) : Prop :=
  cost x ≤ B ∧ 0 ≤ p ∧ ∀ y, reward y ≤ reward x + p * (cost y - B)

/-- The constrained maximizer and supporting price form a saddle point. -/
theorem saddle (h : Supports cost reward B x p) (y : X) (hq : 0 ≤ q) :
    reward y + p * (B - cost y) ≤ reward x ∧
    reward x ≤ reward x + q * (B - cost x) := by
  constructor
  · linarith [h.2.2 y]
  · exact le_add_of_nonneg_right (mul_nonneg hq (sub_nonneg.mpr h.1))

/-- Unspent capacity has zero price. -/
theorem slackness (h : Supports cost reward B x p) : p * (B - cost x) = 0 := by
  have a := saddle h x h.2.1
  linarith [a.1, a.2]

/-- Two prices bracket the benefit of a budget change, even at a kink. -/
theorem bracket (h : Supports cost reward B x p) (k : Supports cost reward D y q) :
    q * (D - B) ≤ reward y - reward x ∧ reward y - reward x ≤ p * (D - B) := by
  constructor
  · linarith [k.2.2 x, mul_le_mul_of_nonneg_left h.1 k.2.1]
  · linarith [h.2.2 y, mul_le_mul_of_nonneg_left k.1 h.2.1]

/-- The price can be chosen as the least nonnegative price deterring all deviations. -/
theorem exists_least_price
    (mix : ∀ u v : X, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∃ z, cost z ≤ a * cost u + b * cost v ∧ a * reward u + b * reward v ≤ reward z)
    (strict : ∃ w, cost w < B) (hx : cost x ≤ B)
    (opt : ∀ v, cost v ≤ B → reward v ≤ reward x) :
    ∃ p, Supports cost reward B x p ∧ ∀ q, Supports cost reward B x q → p ≤ q := by
  let L : Set ℝ := insert 0 {t | ∃ v, B < cost v ∧ t = (reward v - reward x) / (cost v - B)}
  have h0 : (0 : ℝ) ∈ L := Set.mem_insert _ _
  have upper (u : X) (hu : cost u < B) :
      ∀ t ∈ L, t ≤ (reward x - reward u) / (B - cost u) := by
    rintro t (rfl | ⟨v, hv, rfl⟩)
    · exact div_nonneg (sub_nonneg.mpr (opt u hu.le)) (sub_nonneg.mpr hu.le)
    have hd : 0 < cost v - cost u := by linarith
    obtain ⟨z, hz, hr⟩ := mix u v ((cost v - B) / (cost v - cost u))
      ((B - cost u) / (cost v - cost u)) (div_pos (sub_pos.mpr hv) hd)
      (div_pos (sub_pos.mpr hu) hd)
      (by rw [← add_div]; exact (div_eq_one_iff_eq hd.ne').mpr (by ring))
    have hc : cost z ≤ B := hz.trans (by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd]
      exact le_of_eq (by ring))
    have h := hr.trans (opt z hc)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd] at h
    rw [div_le_div_iff₀ (sub_pos.mpr hv) (sub_pos.mpr hu)]
    linarith
  obtain ⟨w, hw⟩ := strict
  have hb : BddAbove L := ⟨_, upper w hw⟩
  refine ⟨sSup L, ⟨hx, le_csSup hb h0, ?_⟩, ?_⟩
  · intro v
    rcases lt_trichotomy (cost v) B with hv | hv | hv
    · have h := (le_div_iff₀ (sub_pos.mpr hv)).mp (csSup_le ⟨0, h0⟩ (upper v hv))
      linarith
    · simpa only [hv, sub_self, mul_zero, add_zero] using opt v hv.le
    · have h := (div_le_iff₀ (sub_pos.mpr hv)).mp
        (le_csSup hb (show (reward v - reward x) / (cost v - B) ∈ L from
          Or.inr ⟨v, hv, rfl⟩))
      linarith
  · intro q hq
    apply csSup_le ⟨0, h0⟩
    rintro t (rfl | ⟨v, hv, rfl⟩)
    · exact hq.2.1
    · exact (div_le_iff₀ (sub_pos.mpr hv)).mpr (by linarith [hq.2.2 v])

section Compact

variable [TopologicalSpace X] [CompactSpace X]

/-- The best payoff after charging for excess resource use at price p. -/
noncomputable def dual (cost reward : X → ℝ) (B p : ℝ) : ℝ :=
  sSup (Set.range fun y ↦ reward y + p * (B - cost y))

/-- A feasible maximizer exists even at the smallest feasible budget. -/
theorem exists_optimum (hc : Continuous cost) (hr : Continuous reward)
    (feas : ∃ y, cost y ≤ B) :
    ∃ x, cost x ≤ B ∧ ∀ y, cost y ≤ B → reward y ≤ reward x := by
  obtain ⟨x, hx, h⟩ := (isClosed_le hc (continuous_const (y := B))).isCompact.exists_isMaxOn
    feas hr.continuousOn
  exact ⟨x, hx, fun _ hy ↦ h hy⟩

/-- Boundary-safe strong duality. The price infimum need not be attained.
Compactness separates the choices beating the optimum by ε from the budget. -/
theorem dual_glb
    (mix : ∀ u v : X, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∃ z, cost z ≤ a * cost u + b * cost v ∧ a * reward u + b * reward v ≤ reward z)
    (hc : Continuous cost) (hr : Continuous reward)
    (hx : cost x ≤ B) (opt : ∀ y, cost y ≤ B → reward y ≤ reward x) :
    IsGLB (dual cost reward B '' Set.Ici 0) (reward x) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    have cont : Continuous (fun y ↦ reward y + p * (B - cost y)) :=
      hr.add (continuous_const.mul (continuous_const.sub hc))
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ p from hp)
      (sub_nonneg.mpr hx))) (le_csSup (isCompact_range cont).bddAbove (Set.mem_range_self x))
  intro z hz
  by_contra! h
  obtain ⟨m, hm, hmz⟩ := exists_between h
  suffices ∃ p : ℝ, 0 ≤ p ∧ ∀ y, reward y + p * (B - cost y) ≤ m by
    obtain ⟨p, hp, hbound⟩ := this
    have le : dual cost reward B p ≤ m :=
      csSup_le ⟨_, Set.mem_range_self x⟩ (by rintro _ ⟨y, rfl⟩; exact hbound y)
    exact hmz.not_ge ((hz (Set.mem_image_of_mem _ hp)).trans le)
  by_cases strict : ∃ w, cost w < B
  · obtain ⟨p, h, _⟩ := exists_least_price mix strict hx opt
    exact ⟨p, h.2.1, fun y ↦ (saddle h y h.2.1).1.trans hm.le⟩
  by_cases bad : ∃ y, m ≤ reward y
  · obtain ⟨v, hv, hmin⟩ := (isClosed_le (continuous_const (y := m)) hr).isCompact.exists_isMinOn
      bad hc.continuousOn
    have hv' : m ≤ reward v := hv
    have hd : B < cost v := lt_of_not_ge fun hle ↦ hm.not_ge (hv'.trans (opt v hle))
    obtain ⟨w, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ hr.continuousOn
    have hw : m ≤ reward w := hv'.trans (hmax (Set.mem_univ v))
    let p := (reward w - m) / (cost v - B)
    have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hd.le)
    refine ⟨p, hp, fun y ↦ ?_⟩
    by_cases hy : m ≤ reward y
    · have he : p * (cost v - B) = reward w - m := div_mul_cancel₀ _ (sub_pos.mpr hd).ne'
      have hcy : cost v ≤ cost y := hmin hy
      have hry : reward y ≤ reward w := hmax (Set.mem_univ y)
      linarith [mul_le_mul_of_nonneg_left hcy hp]
    have hcy : B ≤ cost y := le_of_not_gt fun hlt ↦ strict ⟨y, hlt⟩
    linarith [mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hcy)]
  · exact ⟨0, le_rfl, fun y ↦ by
      simpa using (lt_of_not_ge fun hy ↦ bad ⟨y, hy⟩ : reward y < m).le⟩

end Compact
/-- A primal optimum, the exact dual infimum, and, under strict feasibility,
a least supporting price. The last clause makes no claim at a vertical tangent. -/
def PricedOptimum {X : Type*} (c r : X → ℝ) (B : ℝ) (x : X) : Prop :=
  c x ≤ B ∧ (∀ y, c y ≤ B → r y ≤ r x) ∧
  IsGLB (dual c r B '' Set.Ici 0) (r x) ∧
  ((∃ y, c y < B) → ∃ p, Supports c r B x p ∧ ∀ q, Supports c r B x q → p ≤ q)

/-- Solve a compact one-budget problem with implementable mixtures. -/
theorem solve {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {c r : X → ℝ} {B : ℝ} (hc : Continuous c) (hr : Continuous r)
    (feas : ∃ y, c y ≤ B)
    (mixing : ∀ u v : X, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∃ z, c z ≤ a * c u + b * c v ∧ a * r u + b * r v ≤ r z) :
    ∃ x, PricedOptimum c r B x := by
  obtain ⟨x, hx, ho⟩ := exists_optimum hc hr feas
  exact ⟨x, hx, ho, dual_glb mixing hc hr hx ho,
    fun strict ↦ exists_least_price mixing strict hx ho⟩

/-- A supporting price attains the dual bound, including in the slack case. -/
theorem dual_eq (h : Supports cost reward B x p) : dual cost reward B p = reward x := by
  have ub : ∀ z ∈ Set.range (fun y ↦ reward y + p * (B - cost y)), z ≤ reward x := by
    rintro _ ⟨y, rfl⟩
    exact (saddle h y h.2.1).1
  apply le_antisymm (csSup_le ⟨_, Set.mem_range_self x⟩ ub)
  exact (saddle h x h.2.1).2.trans (le_csSup ⟨_, ub⟩ (Set.mem_range_self x))

/-- Increasing capacity weakly lowers every supporting price. -/
theorem price_antitone (h : Supports cost reward B x p) (k : Supports cost reward D y q)
    (hBD : B < D) : q ≤ p := by
  have a := bracket h k
  exact le_of_mul_le_mul_right (a.1.trans a.2) (sub_pos.mpr hBD)

end MathEconLib.BudgetPrice
