/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Diminishing returns and capacity limits in climate investment

A report arrives before each allocation. The planner releases inventory and divides a
budget between durable construction and restocking. Both purchases arrive after
deterioration. The two resulting stocks face separate ceilings. Benefits are concave
quadratics, increasing up to their peaks. Beyond a peak the model allows negative
marginal net benefit. Assume stocks stay below the peaks for pure avoided damage.

Following Bellman (1957), *Dynamic Programming*, verify a contingent plan by backward
induction. Each report supplies an affine upper bound tight at its planned stocks.
`gap_eq` accounts for curvature and unused priced resources. `verified_optimum`
compares the plan to every feasible history and bounds changes in the opening budget
with future budgets fixed. The certificate is sufficient. No differentiability of
the optimal value or existence of supporting prices is assumed.
-/

@[expose] public section

namespace MathEconLib.Welfare.ClimateCapacity

open MathEconLib.Probability

/-- Technology at a report. Benefits are bK − aK² and eu − ju². -/
structure Site where
  /-- Initial marginal benefit of installed protection. -/
  b : ℝ
  /-- Quadratic cost of increasing protection beyond its linear benefit. -/
  a : ℝ
  /-- Initial marginal benefit of emergency release. -/
  e : ℝ
  /-- Curvature coefficient for diminishing relief. -/
  j : ℝ
  /-- Fraction of installed capital surviving to the next period. -/
  durable : ℝ
  /-- Fraction of unused inventory surviving to the next period. -/
  retention : ℝ
  /-- Maximum installed capital after construction. -/
  capitalCap : ℝ
  /-- Maximum inventory after replenishment. -/
  reserveCap : ℝ
  capitalConcave : 0 ≤ a
  reliefConcave : 0 ≤ j
  durable_mem : durable ∈ Set.Icc 0 1
  retention_mem : retention ∈ Set.Icc 0 1

/-- Dispatch from opening stock and purchases for next period. -/
structure Move where
  /-- Inventory dispatched for immediate relief. -/
  release : ℝ
  /-- New durable protection purchased today. -/
  build : ℝ
  /-- Inventory purchased for the next period. -/
  refill : ℝ

/-- A supporting affine function of opening capital and inventory. -/
structure Plane where
  /-- Intercept of the affine bound. -/
  base : ℝ
  /-- Supporting price per unit of installed capital. -/
  capital : ℝ
  /-- Supporting price per unit of emergency inventory. -/
  reserve : ℝ

/-- Rents on the spending limit, two ceilings and the release limit. -/
structure Rents where
  /-- Rent on the current spending cap. -/
  budget : ℝ
  /-- Rent on the ceiling for installed protection. -/
  capital : ℝ
  /-- Rent on the inventory ceiling. -/
  storage : ℝ
  /-- Rent on the limit imposed by available inventory. -/
  stock : ℝ

variable (t : Site) (K R B : ℝ) (x : Move)

/-- Installed capital after deterioration and construction. -/
noncomputable def installed : ℝ := t.durable * K + x.build

/-- Inventory after dispatch, spoilage and replenishment. -/
noncomputable def stored : ℝ := t.retention * (R - x.release) + x.refill

/-- All physical and spending constraints, including nonnegative opening stocks. -/
def Feasible : Prop :=
  0 ≤ K ∧ 0 ≤ R ∧ 0 ≤ x.release ∧ x.release ≤ R ∧ 0 ≤ x.build ∧ 0 ≤ x.refill ∧
  x.build + x.refill ≤ B ∧ installed t K x ≤ t.capitalCap ∧ stored t R x ≤ t.reserveCap

/-- Current net benefit in units with one unit of either purchase costing one. -/
noncomputable def flow : ℝ :=
  t.b * K - t.a * K ^ 2 + t.e * x.release - t.j * x.release ^ 2 - x.build - x.refill

/-- Evaluate a supporting plane at two stock levels. -/
noncomputable def eval (v : Plane) (k r : ℝ) : ℝ := v.base + v.capital * k + v.reserve * r

variable (v : Plane) (d : Rents)

/-- Reduced costs and complementary slackness. The continuation plane v already
includes discounting. Positive spending must cover cost, budget rent and the
corresponding capacity rent. The release comparison prices foregone carry. -/
structure Priced : Prop where
  budget_nonneg : 0 ≤ d.budget
  capital_nonneg : 0 ≤ d.capital
  storage_nonneg : 0 ≤ d.storage
  stock_nonneg : 0 ≤ d.stock
  build_le : v.capital ≤ 1 + d.budget + d.capital
  refill_le : v.reserve ≤ 1 + d.budget + d.storage
  release_le : t.e - 2 * t.j * x.release ≤ t.retention * (v.reserve - d.storage) + d.stock
  budget_tight : d.budget * (B - (x.build + x.refill)) = 0
  capital_tight : d.capital * (t.capitalCap - installed t K x) = 0
  storage_tight : d.storage * (t.reserveCap - stored t R x) = 0
  stock_tight : d.stock * (R - x.release) = 0
  build_tight : (1 + d.budget + d.capital - v.capital) * x.build = 0
  refill_tight : (1 + d.budget + d.storage - v.reserve) * x.refill = 0
  release_tight :
    (t.retention * (v.reserve - d.storage) + d.stock - (t.e - 2 * t.j * x.release)) * x.release = 0

/-- Today's supporting plane, including the value of headroom and the quadratic
tangent intercepts. -/
noncomputable def tangent : Plane where
  base := v.base + t.a * K ^ 2 + t.j * x.release ^ 2 + d.budget * B +
    d.capital * t.capitalCap + d.storage * t.reserveCap
  capital := t.b - 2 * t.a * K + t.durable * (v.capital - d.capital)
  reserve := t.retention * (v.reserve - d.storage) + d.stock

/-- Exact excess of the supporting bound over the one-step comparison with
continuation v. For a priced reference and feasible rival every term is nonnegative. -/
theorem gap_eq (k r b : ℝ) (y : Move) :
    eval (tangent t K B x v d) k r + d.budget * (b - B) -
      (flow t k y + eval v (installed t k y) (stored t r y)) =
    t.a * (k - K) ^ 2 + t.j * (y.release - x.release) ^ 2 +
    d.budget * (b - (y.build + y.refill)) +
    d.capital * (t.capitalCap - installed t k y) +
    d.storage * (t.reserveCap - stored t r y) +
    d.stock * (r - y.release) +
    (1 + d.budget + d.capital - v.capital) * y.build +
    (1 + d.budget + d.storage - v.reserve) * y.refill +
    (t.retention * (v.reserve - d.storage) + d.stock -
      (t.e - 2 * t.j * x.release)) * y.release := by
  unfold eval tangent flow installed stored
  ring

variable {t K R B x v d}

/-- A priced move touches the bound at the reference stocks. -/
theorem touch (h : Priced t K R B x v d) :
    eval (tangent t K B x v d) K R = flow t K x + eval v (installed t K x) (stored t R x) := by
  have he := gap_eq t K B x v d K R B x
  simpa [h.budget_tight, h.capital_tight, h.storage_tight, h.stock_tight, h.build_tight,
    h.refill_tight, h.release_tight, sub_eq_zero] using he

/-- The bound remains valid at different stocks and budgets. -/
theorem support (h : Priced t K R B x v d) {k r b : ℝ} {y : Move}
    (hy : Feasible t k r b y) :
    flow t k y + eval v (installed t k y) (stored t r y) ≤
      eval (tangent t K B x v d) k r + d.budget * (b - B) := by
  obtain ⟨_, _, hu, hr, hx, hf, hb, hc, hs⟩ := hy
  rw [← sub_nonneg, gap_eq]
  have h₁ := add_nonneg (mul_nonneg t.capitalConcave (sq_nonneg (k - K)))
    (mul_nonneg t.reliefConcave (sq_nonneg (y.release - x.release)))
  have h₂ := add_nonneg h₁ (mul_nonneg h.budget_nonneg (sub_nonneg.mpr hb))
  have h₃ := add_nonneg h₂ (mul_nonneg h.capital_nonneg (sub_nonneg.mpr hc))
  have h₄ := add_nonneg h₃ (mul_nonneg h.storage_nonneg (sub_nonneg.mpr hs))
  have h₅ := add_nonneg h₄ (mul_nonneg h.stock_nonneg (sub_nonneg.mpr hr))
  have h₆ := add_nonneg h₅ (mul_nonneg (sub_nonneg.mpr h.build_le) hx)
  have h₇ := add_nonneg h₆ (mul_nonneg (sub_nonneg.mpr h.refill_le) hf)
  exact add_nonneg h₇ (mul_nonneg (sub_nonneg.mpr h.release_le) hu)

/-- If the marginal value of a durable purchase falls strictly below its
all-in cost, construction stops. The same rule applies to replenishment. -/
theorem stop_investing (h : Priced t K R B x v d) :
    (v.capital < 1 + d.budget + d.capital → x.build = 0) ∧
    (v.reserve < 1 + d.budget + d.storage → x.refill = 0) :=
  ⟨fun hc => (mul_eq_zero.mp h.build_tight).resolve_left (sub_pos.mpr hc).ne',
   fun hr => (mul_eq_zero.mp h.refill_tight).resolve_left (sub_pos.mpr hr).ne'⟩

/-- If replenishment beats both construction and cash, and storage still has
room, the entire budget must go to inventory. Capacity rent is what can
reverse this ranking at a full store. -/
theorem redirect_to_reserve (h : Priced t K R B x v d)
    (room : stored t R x < t.reserveCap) (hq : 1 < v.reserve)
    (hp : v.capital < v.reserve) : x.build = 0 ∧ x.refill = B := by
  have hz := (mul_eq_zero.mp h.storage_tight).resolve_right (sub_pos.mpr room).ne'
  have hl : 0 < d.budget := by linarith only [hz, hq, h.refill_le]
  have hx := (stop_investing h).1 (by
    linarith only [hp, h.refill_le, hz, h.capital_nonneg])
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp h.budget_tight).resolve_left hl.ne')
  exact ⟨hx, by simpa [hx] using hb.symm⟩

/-- With strictly diminishing relief, the release is the unconstrained
marginal crossing clipped to the opening reserve. -/
theorem release_eq (hx : Feasible t K R B x) (h : Priced t K R B x v d) (hj : 0 < t.j) :
    x.release = min R (max 0 ((t.e - t.retention * (v.reserve - d.storage)) / (2 * t.j))) := by
  have hd := mul_pos zero_lt_two hj
  have hu := hx.2.2.1
  have hr := hx.2.2.2.1
  apply le_antisymm
  · refine le_min hr ?_
    rcases hu.eq_or_lt with he | hp
    · exact he.ge.trans (le_max_left _ _)
    have he := sub_eq_zero.mp ((mul_eq_zero.mp h.release_tight).resolve_right hp.ne')
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ hd]
    linarith only [he, h.stock_nonneg]
  · rcases hr.eq_or_lt with he | hp
    · exact (min_le_left _ _).trans he.ge
    have hz := (mul_eq_zero.mp h.stock_tight).resolve_right (sub_pos.mpr hp).ne'
    apply le_trans (min_le_right _ _)
    refine max_le hu ?_
    rw [div_le_iff₀ hd]
    linarith only [hz, h.release_le]

/-- Forecast transitions, current technologies and default future budgets.
The report can include the date. -/
structure Process (S : Type*) [Fintype S] where
  /-- Technology conditional on the observed report. -/
  site : S → Site
  /-- Conditional distribution of tomorrow's report. -/
  next : S → FinDist S
  /-- Future budget for each report. -/
  budget : S → ℝ
  /-- Discount factor applied to conditional continuation value. -/
  discount : ℝ
  nonneg : 0 ≤ discount

variable {S : Type*} [Fintype S] (m : Process S) (s : S)

/-- Conditional discounted average of the next supporting planes. -/
noncomputable def average (w : S → Plane) : Plane where
  base := m.discount * (m.next s).expect (fun u => (w u).base)
  capital := m.discount * (m.next s).expect (fun u => (w u).capital)
  reserve := m.discount * (m.next s).expect (fun u => (w u).reserve)

private theorem eval_average (w : S → Plane) (k r : ℝ) :
    eval (average m s w) k r =
      m.discount * (m.next s).expect (fun u => eval (w u) k r) := by
  simp only [eval, average, FinDist.expect_eq_sum, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Expected returns attainable with n periods left. The current move precedes
the next report. The opening budget can vary independently of future budgets. -/
def returns : ℕ → S → ℝ → ℝ → ℝ → Set ℝ
  | 0, _, _, _, _ => {0}
  | n + 1, i, k, r, b => {z | ∃ y, Feasible (m.site i) k r b y ∧ ∃ f : S → ℝ,
      (∀ u, f u ∈ returns n u (installed (m.site i) k y) (stored (m.site i) r y) (m.budget u)) ∧
      z = flow (m.site i) k y + m.discount * (m.next i).expect f}

/-- A tree of feasible moves and prices. Its output is a supporting plane and
the opening budget rent. At zero horizon there is no salvage. -/
def Verified : ℕ → S → ℝ → ℝ → ℝ → Plane → ℝ → Prop
  | 0, _, _, _, _, v, l => v = ⟨0, 0, 0⟩ ∧ l = 0
  | n + 1, i, k, r, b, v, l => ∃ (y : Move) (d : Rents) (w : S → Plane),
      Feasible (m.site i) k r b y ∧
      (∀ u, ∃ p, Verified n u (installed (m.site i) k y) (stored (m.site i) r y)
        (m.budget u) (w u) p) ∧
      Priced (m.site i) k r b y (average m i w) d ∧
      v = tangent (m.site i) k b y (average m i w) d ∧ l = d.budget

variable {m s} {n : ℕ} {l : ℝ}

/-- Verification against all feasible histories. The quoted return is attainable,
and its supporting plane bounds rivals even if initial stocks and funding change. -/
theorem verified_optimum (h : Verified m n s K R B v l) :
    IsGreatest (returns m n s K R B) (eval v K R) ∧
      ∀ k r b z, z ∈ returns m n s k r b → z ≤ eval v k r + l * (b - B) := by
  induction n generalizing s K R B v l with
  | zero =>
    rw [Verified] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [returns, eval, IsGreatest]
  | succ n ih =>
    rw [Verified] at h
    obtain ⟨x, d, w, hx, hw, hp, rfl, rfl⟩ := h
    have step (u : S) := ih (hw u).choose_spec
    have bound (k r b z : ℝ) (hz : z ∈ returns m (n + 1) s k r b) :
        z ≤ eval (tangent (m.site s) K B x (average m s w) d) k r + d.budget * (b - B) := by
      rw [returns] at hz
      obtain ⟨y, hy, f, hf, rfl⟩ := hz
      refine le_trans ?_ (support hp hy)
      rw [eval_average]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((m.next s).expect_mono _ _ fun u => ?_) m.nonneg)
      simpa using (step u).2 _ _ _ _ (hf u)
    refine ⟨⟨?_, fun z hz => ?_⟩, bound⟩
    · rw [returns, touch hp, eval_average]
      exact ⟨x, hx, _, fun u => (step u).1.1, rfl⟩
    · simpa using bound K R B z hz

/-- Prices at two certified plans bracket the value of increasing today's
budget. In particular the supporting rent cannot rise with a strict increase. -/
theorem funding_bounds {W : Plane} {b p : ℝ} (h : Verified m n s K R B v l)
    (h' : Verified m n s K R b W p) :
    p * (b - B) ≤ eval W K R - eval v K R ∧ eval W K R - eval v K R ≤ l * (b - B) := by
  obtain ⟨hv, hu⟩ := verified_optimum h
  obtain ⟨hw, ht⟩ := verified_optimum h'
  constructor
  · linarith only [ht K R B _ hv.1]
  · linarith only [hu K R b _ hw.1]

/-- Across two certified plans a strict funding increase weakly lowers the
opening budget rent, even if tomorrow's storage ceilings bind. -/
theorem rent_antitone {W : Plane} {b p : ℝ} (h : Verified m n s K R B v l)
    (h' : Verified m n s K R b W p) (hb : B < b) : p ≤ l := by
  obtain ⟨lo, hi⟩ := funding_bounds h h'
  exact le_of_mul_le_mul_right (lo.trans hi) (sub_pos.mpr hb)

end MathEconLib.Welfare.ClimateCapacity
