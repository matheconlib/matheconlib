/-
Copyright (c) 2026 Sven Hardy Benson and Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Revolving credit under voluntary repayment

A fund advances principal before each harvest and carries cash forward.
Default preserves today's gross household benefit but ends future access.
Repayment is weakly optimal if the continuation covers the payment. The
household must also receive its promised utility net of repayment.

All quantities use the same undiscounted units. Seasons are known, with
no outside injection, interest or private saving. The fund can spend its
initial capital because its only cash requirement at maturity is a
nonnegative balance. Terminal access is valued by the household and
supplies no cash to the fund. The solution compresses every remaining
horizon into three scalars and constructs a payment list.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.RevolvingCredit

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Gross benefit is incremental household utility before repayment.
Surplus is harvest income less protected consumption and may be negative. -/
structure Season (K : Type*) [Field K] [LinearOrder K] where
  advance : K
  benefit : K
  surplus : K
  nonneg : 0 ≤ advance
  benefit_nonneg : 0 ≤ benefit

/-- No collection below subsistence or above the current principal. -/
def cap (s : Season K) : K := min s.advance (max 0 s.surplus)

/-- To deliver v today and deter default on r, tomorrow's utility must
cover both r and v minus today's net benefit. -/
def promise (s : Season K) (v r : K) : K := r + max 0 (v - s.benefit)

omit [IsStrictOrderedRing K] in
/-- A terminal stake w and a schedule of actual repayments. Cash k must
cover the advance before the fund receives any repayment. -/
def Feasible (w : K) : List (Season K) → K → K → List K → Prop
  | [], k, v, [] => 0 ≤ k ∧ v ≤ w
  | s :: ss, k, v, r :: rs =>
      s.advance ≤ k ∧ 0 ≤ r ∧ r ≤ cap s ∧
        Feasible w ss (k - s.advance + r) (promise s v r) rs
  | _, _, _, _ => False

/-- Voluntary repayment and initial participation give distinct constraints. -/
theorem promise_le_iff (s : Season K) (v r u : K) :
    promise s v r ≤ u ↔ r ≤ u ∧ v ≤ s.benefit - r + u := by
  rw [promise, ← le_sub_iff_add_le', max_le_iff]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- A suffix can deliver utility up to ceiling. Starting cash must cover
both reserve and promised utility plus spread. -/
structure Frontier (K : Type*) where
  ceiling : K
  reserve : K
  spread : K

/-- The joint constraint also implies a cash floor when utility is zero. -/
def edge (t : Frontier K) : K := max (t.reserve - t.ceiling) t.spread

/-- Eliminate one repayment from the cash and participation inequalities. -/
def step (s : Season K) (t : Frontier K) : Frontier K where
  ceiling := s.benefit + t.ceiling
  reserve := s.advance + max 0 (max (t.reserve - cap s) (edge t))
  spread := s.advance + edge t - s.benefit

/-- At maturity, only nonnegative cash and the terminal stake matter. -/
def frontier (w : K) : List (Season K) → Frontier K
  | [] => ⟨w, 0, -w⟩
  | s :: ss => step s (frontier w ss)

/-- Required capital at a given promise, provided the promise is attainable. -/
def required (t : Frontier K) (v : K) : K := max t.reserve (v + t.spread)

/-- Collect just enough to cover the next reserve. -/
def collect (s : Season K) (t : Frontier K) (k : K) : K :=
  max 0 (t.reserve - (k - s.advance))

/-- A concrete schedule, evaluated only on feasible starting states. -/
def schedule (w : K) : List (Season K) → K → List K
  | [], _ => []
  | s :: ss, k =>
      let r := collect s (frontier w ss) k
      r :: schedule w ss (k - s.advance + r)

variable {w k v r : K} {s : Season K} {t : Frontier K} {ss : List (Season K)}

private theorem lower (hk : s.advance ≤ k) (hr : 0 ≤ r) (hc : r ≤ cap s)
    (hv : promise s v r ≤ t.ceiling)
    (ht : required t (promise s v r) ≤ k - s.advance + r) :
    v ≤ (step s t).ceiling ∧ required (step s t) v ≤ k := by
  rw [required, max_le_iff] at ht
  have hm := le_max_left (0 : K) (v - s.benefit)
  have hn := le_max_right (0 : K) (v - s.benefit)
  unfold promise at hv ht
  have he : edge t ≤ k - s.advance - max 0 (v - s.benefit) := by
    rw [edge, max_le_iff]
    constructor <;> linarith
  simp only [step, required, max_le_iff]
  constructor
  · linarith
  constructor
  · rw [← le_sub_iff_add_le', max_le_iff, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  · linarith

private theorem attain (ht : 0 ≤ t.ceiling)
    (h : v ≤ (step s t).ceiling ∧ required (step s t) v ≤ k) :
    let z := collect s t k
    s.advance ≤ k ∧ 0 ≤ z ∧ z ≤ cap s ∧ promise s v z ≤ t.ceiling ∧
      required t (promise s v z) ≤ k - s.advance + z := by
  simp only [step, required, max_le_iff] at h
  obtain ⟨hv, hk, hj⟩ := h
  rw [← le_sub_iff_add_le', max_le_iff, max_le_iff] at hk
  obtain ⟨ha, hc, he⟩ := hk
  have hu : edge t + max 0 (v - s.benefit) ≤ k - s.advance := by
    rw [← le_sub_iff_add_le', max_le_iff]
    constructor <;> linarith
  have hl := le_max_left (t.reserve - t.ceiling) t.spread
  have hs := le_max_right (t.reserve - t.ceiling) t.spread
  unfold edge at hu
  have hz := le_max_right 0 (t.reserve - (k - s.advance))
  dsimp only [collect, promise, required]
  refine ⟨by linarith, le_max_left .., max_le ?_ (by linarith), ?_, max_le ?_ ?_⟩
  · exact le_min s.nonneg (le_max_left ..)
  · rw [← le_sub_iff_add_le, max_le_iff]
    constructor
    · rw [sub_nonneg, max_le_iff]
      constructor <;> linarith
    · linarith
  · linarith
  · linarith

/-- Every nonnegative terminal stake permits a zero utility promise
when the fund has sufficient capital. -/
theorem ceiling_nonneg (hw : 0 ≤ w) (seasons : List (Season K)) :
    0 ≤ (frontier w seasons).ceiling := by
  induction seasons with
  | nil => exact hw
  | cons a _ ih => exact add_nonneg a.benefit_nonneg ih

/-- Every feasible repayment schedule respects both frontier inequalities. -/
theorem Feasible.bounds {rs : List K} (h : Feasible w ss k v rs) :
    v ≤ (frontier w ss).ceiling ∧ required (frontier w ss) v ≤ k := by
  induction ss generalizing k v rs with
  | nil =>
    cases rs with
    | nil =>
      rw [Feasible] at h
      simp only [frontier, required, max_le_iff]
      exact ⟨h.2, h.1, by linarith⟩
    | cons => exact False.elim h
  | cons a seasons ih =>
    cases rs with
    | nil => exact False.elim h
    | cons z zs =>
      rw [Feasible] at h
      obtain ⟨hk, hz, hc, hf⟩ := h
      obtain ⟨hv, ht⟩ := ih hf
      exact lower hk hz hc hv ht

private theorem schedule_sum_take_add_le {k' : K} {rs : List K}
    (hkk : k ≤ k') (h : Feasible w ss k' v rs) (n : ℕ) :
    ((schedule w ss k).take n).sum + k ≤ (rs.take n).sum + k' := by
  induction ss generalizing k k' v rs n with
  | nil =>
    cases rs with
    | nil => simpa [schedule] using hkk
    | cons => exact False.elim h
  | cons a seasons ih =>
    cases n with
    | zero => simpa using hkk
    | succ n =>
      cases rs with
      | nil => exact False.elim h
      | cons z zs =>
        rw [Feasible] at h
        obtain ⟨_, hz, _, hf⟩ := h
        have hreserve := (le_max_left _ _).trans hf.bounds.2
        have hnext : k - a.advance + collect a (frontier w seasons) k ≤ k' - a.advance + z := by
          rw [collect, ← le_sub_iff_add_le', max_le_iff]
          exact ⟨by linarith only [hkk, hz], by linarith only [hreserve]⟩
        simp only [schedule, List.take_succ_cons, List.sum_cons]
        linarith only [ih hnext hf n]

/-- At the same starting capital, the reserve rule minimizes cumulative
repayments over every prefix of seasons among feasible schedules. -/
theorem schedule_sum_take_le {rs : List K} (h : Feasible w ss k v rs) (n : ℕ) :
    ((schedule w ss k).take n).sum ≤ (rs.take n).sum :=
  le_of_add_le_add_right (schedule_sum_take_add_le le_rfl h n)

/-- The reserve rule implements any point in the feasible region. -/
theorem schedule_feasible (hw : 0 ≤ w) (hv : v ≤ (frontier w ss).ceiling)
    (hk : required (frontier w ss) v ≤ k) :
    Feasible w ss k v (schedule w ss k) := by
  induction ss generalizing k v with
  | nil =>
    simp only [frontier, required, max_le_iff] at hk
    exact ⟨hk.1, hv⟩
  | cons a seasons ih =>
    obtain ⟨ha, hz, hc, hu, ht⟩ :=
      attain (s := a) (k := k) (v := v) (ceiling_nonneg hw seasons) ⟨hv, hk⟩
    exact ⟨ha, hz, hc, ih hu ht⟩

/-- Sharp capital and participation frontier for any finite horizon. -/
theorem feasible_iff (hw : 0 ≤ w) :
    (∃ rs, Feasible w ss k v rs) ↔
      v ≤ (frontier w ss).ceiling ∧ required (frontier w ss) v ≤ k :=
  ⟨fun ⟨_, h⟩ => h.bounds, fun ⟨hv, hk⟩ => ⟨_, schedule_feasible hw hv hk⟩⟩

/-- The least fund size is selected by MEL's cost-minimizing choice rule. -/
theorem minimum_capital (hw : 0 ≤ w) (hv : v ≤ (frontier w ss).ceiling) :
    required (frontier w ss) v ∈ Choice.maximizers
      (Preferences.Preference.ofUtility (fun z : K => -z))
      {z | ∃ rs, Feasible w ss z v rs} := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  exact ⟨⟨_, schedule_feasible hw hv le_rfl⟩, fun _ ⟨_, h⟩ => neg_le_neg h.bounds.2⟩

/-- A promise increase uses up slack before it costs capital dollar for dollar. -/
theorem extra_capital (t : Frontier K) {u : K} (h : v ≤ u) :
    required t u - required t v = max 0 (u + t.spread - required t v) := by
  have e : required t u = max (required t v) (u + t.spread) := by
    rw [required, required, max_assoc, max_eq_right (add_le_add_left h _)]
  rw [e, ← max_sub_sub_right, sub_self]

/-- Without terminal access or sanctions no positive final payment is
voluntarily recoverable, even after a very large harvest. -/
theorem last_payment {rs : List K} (h : Feasible 0 [s] k v (r :: rs)) : r = 0 := by
  cases rs with
  | cons => simp [Feasible] at h
  | nil =>
    simp only [Feasible] at h
    have ht := ((promise_le_iff _ _ _ _).mp h.2.2.2.2).1
    exact le_antisymm ht h.2.1

/-- Realized utility on a matched list. A mismatched list is excluded
by Voluntary regardless of the convention used here. -/
def payoff (w : K) : List (Season K) → List K → K
  | s :: ss, r :: rs => s.benefit - r + payoff w ss rs
  | _, _ => w

/-- Direct behavioral test. At each harvest the farmer can default and
keep the current benefit. Compliance must weakly dominate that deviation. -/
def Voluntary (w : K) : List (Season K) → K → List K → Prop
  | [], k, [] => 0 ≤ k
  | s :: ss, k, r :: rs =>
      s.advance ≤ k ∧ 0 ≤ r ∧ r ≤ cap s ∧
        s.benefit ≤ payoff w (s :: ss) (r :: rs) ∧
        Voluntary w ss (k - s.advance + r) rs
  | _, _, _ => False

/-- Promise accounting is equivalent to checking actual participation
and all subsequent default choices against realized continuation payoffs. -/
theorem feasible_iff_voluntary {rs : List K} :
    Feasible w ss k v rs ↔ Voluntary w ss k rs ∧ v ≤ payoff w ss rs := by
  induction ss generalizing k v rs with
  | nil => cases rs <;> simp [Feasible, Voluntary, payoff]
  | cons a seasons ih =>
    cases rs with
    | nil => simp [Feasible, Voluntary]
    | cons z zs =>
      rw [Feasible, Voluntary, ih, promise_le_iff, payoff]
      constructor
      · rintro ⟨ha, hz, hc, ht, hu, hv⟩
        exact ⟨⟨ha, hz, hc, by linarith only [hu], ht⟩, hv⟩
      · rintro ⟨⟨ha, hz, hc, hu, ht⟩, hv⟩
        exact ⟨ha, hz, hc, ht, by linarith only [hu], hv⟩

private theorem Voluntary.payoff_bounds {rs : List K} (h : Voluntary w ss k rs) :
    (frontier w ss).reserve ≤ k ∧
      payoff w ss rs ≤ min (frontier w ss).ceiling (k - (frontier w ss).spread) := by
  obtain ⟨hceiling, hcapital⟩ := (feasible_iff_voluntary.mpr ⟨h, le_rfl⟩).bounds
  exact ⟨(le_max_left _ _).trans hcapital,
    le_min hceiling (le_sub_iff_add_le.mpr ((le_max_right _ _).trans hcapital))⟩

/-- With a nonnegative terminal stake and starting cash at least the reserve,
the reserve rule attains the highest voluntary household payoff. -/
theorem schedule_payoff (hw : 0 ≤ w) (hk : (frontier w ss).reserve ≤ k) :
    payoff w ss (schedule w ss k) = min (frontier w ss).ceiling (k - (frontier w ss).spread) := by
  let u := min (frontier w ss).ceiling (k - (frontier w ss).spread)
  have hv : u ≤ (frontier w ss).ceiling := min_le_left _ _
  have hu : u + (frontier w ss).spread ≤ k :=
    le_sub_iff_add_le.mp (min_le_right _ _)
  have h := feasible_iff_voluntary.mp (schedule_feasible hw hv (max_le hk hu))
  exact le_antisymm h.1.payoff_bounds.2 h.2

/-- At the same starting capital, the reserve rule gives at least as much household payoff
as any voluntary repayment schedule. -/
theorem schedule_payoff_max (hw : 0 ≤ w) {rs : List K} (h : Voluntary w ss k rs) :
    payoff w ss rs ≤ payoff w ss (schedule w ss k) := by
  obtain ⟨hreserve, hpayoff⟩ := h.payoff_bounds
  rw [schedule_payoff hw hreserve]
  exact hpayoff

/-- In two identical seasons, each advance and surplus equals `d` and each
gross benefit is `b` with `0 ≤ b ≤ d`. With zero terminal stake, a promise
`v` is feasible exactly when `v ≤ 2 * b` and starting capital covers both
`2 * d - b` and `v + 2 * d - 2 * b`. -/
theorem two_seasons_of_benefit_le_advance {b d : K} (hd : 0 ≤ d) (hb : 0 ≤ b) (hbd : b ≤ d) :
    let a : Season K := ⟨d, b, d, hd, hb⟩
    (∃ rs, Voluntary 0 [a, a] k rs ∧ v ≤ payoff 0 [a, a] rs) ↔
      v ≤ 2 * b ∧ max (2 * d - b) (v + 2 * d - 2 * b) ≤ k := by
  intro a
  simp only [← feasible_iff_voluntary, feasible_iff (le_refl (0 : K))]
  have ha : a.advance = d := rfl
  have hab : a.benefit = b := rfl
  have hc : cap a = d := by simp [cap, a, max_eq_right hd]
  have h₀ : frontier 0 ([] : List (Season K)) = ⟨0, 0, 0⟩ := by simp [frontier]
  have h₁ : frontier 0 [a] = ⟨b, d, d - b⟩ := by
    rw [frontier, h₀]
    simp [step, edge, hc, ha, hab, max_eq_right (neg_nonpos.mpr hd)]
  rw [frontier, h₁]
  simp only [step, edge, required, ha, hab, hc, max_self, sub_self,
    max_eq_right (sub_nonneg.mpr hbd)]
  rw [← two_mul, show d + (d - b) = 2 * d - b by linarith,
    show v + (2 * d - b - b) = v + 2 * d - 2 * b by linarith]

/-- For two identical seasons with zero terminal stake, a voluntary schedule exists
exactly when initial capital is at least `2 * d - b`, where `d` is both the advance
and surplus and `0 ≤ b ≤ d` is the gross benefit. -/
theorem two_seasons_benefit_zero {b d : K} (hd : 0 ≤ d) (hb : 0 ≤ b) (hbd : b ≤ d) :
    let a : Season K := ⟨d, b, d, hd, hb⟩
    (∃ rs, Voluntary 0 [a, a] k rs) ↔ 2 * d - b ≤ k := by
  intro a
  have h := two_seasons_of_benefit_le_advance (k := k) (v := 0) hd hb hbd
  have hm : max (2 * d - b) (0 + 2 * d - 2 * b) = 2 * d - b :=
    max_eq_left (by linarith)
  rw [hm] at h
  constructor
  · rintro ⟨rs, hvol⟩
    have hp : 0 ≤ payoff 0 [a, a] rs := by
      cases rs with
      | nil => exact False.elim hvol
      | cons r rs => exact a.benefit_nonneg.trans hvol.2.2.2.1
    exact (h.mp ⟨rs, hvol, hp⟩).2
  · intro hk
    have hv : (0 : K) ≤ 2 * b := by linarith
    obtain ⟨rs, hvol, _⟩ := h.mpr ⟨hv, hk⟩
    exact ⟨rs, hvol⟩

/-- Two identical seasons. Each advance, gross benefit and collectible
surplus equals d. Without a terminal stake, promising d requires d of
capital while promising both seasons' gross benefits requires twice that.
All intermediate promises are priced exactly. -/
theorem two_seasons {d : K} (hd : 0 ≤ d) :
    let a : Season K := ⟨d, d, d, hd, hd⟩
    (∃ rs, Voluntary 0 [a, a] k rs ∧ v ≤ payoff 0 [a, a] rs) ↔
      v ≤ d + d ∧ max d v ≤ k := by
  simpa only [two_mul, add_sub_cancel_right] using
    (two_seasons_of_benefit_le_advance (k := k) (v := v) hd hd le_rfl)

end MathEconLib.Examples.RevolvingCredit
