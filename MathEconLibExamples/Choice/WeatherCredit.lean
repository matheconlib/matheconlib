/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.RevolvingCredit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weather-contingent revolving credit

A fork reveals public information. A payment above a fork is common to
all its continuations. A season debits the planting advance and a compulsory
subsistence grant before collection. The harvest is disposable income
before the grant. Intake up to the adequate target is protected. Any
remaining nutritional deficit reduces subsequent harvests.

The promise is a lower bound on every path, including after histories of
repeated drought. Benefits of access and the terminal stake are exogenous
as in RevolvingCredit. No utility is imputed from the deficit law itself.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.RevolvingCredit.Weather

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A public weather realization and its local credit and nutrition terms. -/
structure Crop (K : Type*) [Field K] [LinearOrder K] where
  loan : K
  benefit : K
  income : K
  basic : K
  target : K
  damage : K
  persistence : K
  loan_ok : 0 ≤ loan
  benefit_ok : 0 ≤ benefit
  basic_ok : 0 ≤ basic
  adequate : basic ≤ target
  damage_ok : 0 ≤ damage
  carry_ok : 0 ≤ persistence

/-- Nonnegative harvest resources after the productivity loss from past deficits. -/
def harvest (a : Crop K) (d : K) : K := max 0 (a.income - a.damage * d)

/-- Compulsory top-up before any debt collection. -/
def grant (a : Crop K) (d : K) : K := max 0 (a.basic - harvest a d)

/-- Unmet nutrition carries forward alongside the persistent part of old deficits. -/
def next (a : Crop K) (d : K) : K :=
  a.persistence * d + max 0 (a.target - (harvest a d + grant a d))

/-- The seasonal cash debit includes the grant. A positive grant implies zero
collectible surplus, so including it can never increase the repayment cap. -/
def terms (a : Crop K) (d : K) : Season K where
  advance := a.loan + grant a d
  benefit := a.benefit
  surplus := harvest a d - a.target
  nonneg := add_nonneg a.loan_ok (le_max_left ..)
  benefit_nonneg := a.benefit_ok

/-- Collection cannot recover a grant or reduce consumption below subsistence.
It leaves the same nutritional shortfall as zero collection. -/
theorem protected_intake (a : Crop K) (d : K) {r : K} (hr : 0 ≤ r)
    (hc : r ≤ cap (terms a d)) :
    r ≤ a.loan ∧ a.basic ≤ harvest a d + grant a d - r ∧
      next a d = a.persistence * d + max 0 (a.target - (harvest a d + grant a d - r)) := by
  simp only [cap, terms, le_min_iff] at hc
  have ht := a.adequate
  by_cases h : harvest a d ≤ a.target
  · rw [max_eq_left (sub_nonpos.mpr h)] at hc
    have e := le_antisymm hc.2 hr
    subst r
    rw [sub_zero]
    exact ⟨a.loan_ok, by unfold grant; linarith [le_max_right 0 (a.basic - harvest a d)], rfl⟩
  · have he : grant a d = 0 := max_eq_left (by linarith)
    rw [max_eq_right (by linarith : 0 ≤ harvest a d - a.target), he, add_zero] at hc
    refine ⟨hc.1, by rw [he]; linarith, ?_⟩
    unfold next
    rw [he, add_zero, max_eq_left (by linarith : a.target - harvest a d ≤ 0),
      max_eq_left (by linarith : a.target - (harvest a d - r) ≤ 0)]

/-- Public observations may be nested to represent any finite nonempty menu. -/
inductive Tree (K : Type*) [Field K] [LinearOrder K] where
  | stop
  | year (a : Crop K) (future : Tree K)
  | fork (left right : Tree K)

/-- A decision is contingent only on observations already made. -/
inductive Plan (K : Type*) where
  | stop
  | pay (r : K) (future : Plan K)
  | fork (left right : Plan K)

/-- Require the same capital and promise on entry into either branch.
At each harvest, promise_le_iff encodes both participation and voluntary payment. -/
def Safe (w : K) : Tree K → K → K → K → Plan K → Prop
  | .stop, _, k, v, .stop => 0 ≤ k ∧ v ≤ w
  | .fork l b, d, k, v, .fork x y => Safe w l d k v x ∧ Safe w b d k v y
  | .year a f, d, k, v, .pay r p =>
      let s := terms a d
      s.advance ≤ k ∧ 0 ≤ r ∧ r ≤ cap s ∧
        Safe w f (next a d) (k - s.advance + r) (promise s v r) p
  | _, _, _, _, _ => False

/-- Intersect feasible regions before observing the next weather outcome. -/
def joint (l b : Frontier K) : Frontier K :=
  ⟨min l.ceiling b.ceiling, max l.reserve b.reserve, max l.spread b.spread⟩

/-- Backward summary conditional on the current nutrition state. -/
def region (w : K) : Tree K → K → Frontier K
  | .stop, _ => ⟨w, 0, -w⟩
  | .fork l b, d => joint (region w l d) (region w b d)
  | .year a f, d => step (terms a d) (region w f (next a d))

/-- The contingent plan collects the smallest payment meeting the next reserve. -/
def policy (w : K) : Tree K → K → K → Plan K
  | .stop, _, _ => .stop
  | .fork l b, d, k => .fork (policy w l d k) (policy w b d k)
  | .year a f, d, k =>
      let s := terms a d
      let r := collect s (region w f (next a d)) k
      .pay r (policy w f (next a d) (k - s.advance + r))

variable {w k v d : K} {t : Tree K} {p : Plan K}

/-- Before disclosure, cash must cover the larger of the two capital needs. -/
theorem joint_required (l b : Frontier K) (v : K) :
    required (joint l b) v = max (required l v) (required b v) := by
  simp only [required, joint, add_max]
  ac_rfl

private theorem ceiling (hw : 0 ≤ w) (f : Tree K) (z : K) :
    0 ≤ (region w f z).ceiling := by
  induction f generalizing z with
  | stop => exact hw
  | fork _ _ hl hb => exact le_min (hl z) (hb z)
  | year a _ ih => exact add_nonneg a.benefit_ok (ih (next a z))

/-- No admissible policy can beat either bound. -/
theorem Safe.bounds (h : Safe w t d k v p) :
    v ≤ (region w t d).ceiling ∧ required (region w t d) v ≤ k := by
  induction t generalizing d k v p with
  | stop =>
    cases p <;> simp only [Safe] at h
    · exact ⟨h.2, max_le h.1 (by simp only [region]; linarith)⟩
  | fork l b hl hb =>
    cases p <;> simp only [Safe] at h
    obtain ⟨u, x⟩ := hl h.1
    obtain ⟨z, y⟩ := hb h.2
    rw [region, joint_required]
    exact ⟨le_min u z, max_le x y⟩
  | year a f ih =>
    cases p <;> simp only [Safe] at h
    obtain ⟨ha, hr, hc, hp⟩ := h
    obtain ⟨hu, hk⟩ := ih hp
    exact lower ha hr hc hu hk

/-- The rule is solvent after every history, including off the worst path. -/
theorem policy_safe (hw : 0 ≤ w) (hv : v ≤ (region w t d).ceiling)
    (hk : required (region w t d) v ≤ k) : Safe w t d k v (policy w t d k) := by
  induction t generalizing d k v with
  | stop => exact ⟨(le_max_left ..).trans hk, hv⟩
  | fork l b hl hb =>
    rw [region, joint_required, max_le_iff] at hk
    rw [region, joint, le_min_iff] at hv
    exact ⟨hl hv.1 hk.1, hb hv.2 hk.2⟩
  | year a f ih =>
    obtain ⟨ha, hr, hc, hu, ht⟩ :=
      attain (s := terms a d) (k := k) (v := v) (ceiling hw f (next a d)) ⟨hv, hk⟩
    exact ⟨ha, hr, hc, ih hu ht⟩

/-- Exact financing criterion over the entire weather tree. -/
theorem safe_iff (hw : 0 ≤ w) :
    (∃ p, Safe w t d k v p) ↔
      v ≤ (region w t d).ceiling ∧ required (region w t d) v ≤ k :=
  ⟨fun ⟨_, h⟩ => h.bounds, fun ⟨hv, hk⟩ => ⟨_, policy_safe hw hv hk⟩⟩

/-- The frontier value itself is attainable and no smaller fund works. -/
theorem minimum (hw : 0 ≤ w) (hv : v ≤ (region w t d).ceiling) :
    IsLeast {z | ∃ p, Safe w t d z v p} (required (region w t d) v) :=
  ⟨⟨_, policy_safe hw hv le_rfl⟩, fun _ ⟨_, h⟩ => h.bounds.2⟩

/-- First harvest covers the advance after adequate consumption.
One inherited deficit unit persists into the second season. -/
def opening : Crop ℚ := ⟨1, 0, 2, 1, 1, 0, 1, by decide, by decide,
  by decide, by decide, by decide, by decide⟩

/-- The productive continuation requires a new loan and may suffer damage. -/
def exposed (loss : ℚ) (h : 0 ≤ loss) : Crop ℚ :=
  ⟨1, 2, 1, 1, 1, loss, 0, by decide, by decide, by decide, by decide, h, by decide⟩

/-- With one inherited deficit unit, damage eliminates the second harvest.
The fund needs three units before disclosure, although either known path
requires at most two. Removing nutritional damage brings the need back
to two. Termination as the alternative precludes collecting early. -/
theorem disclosure_gap :
    let bad := Tree.year (exposed 1 (by decide)) .stop
    let mild := Tree.year (exposed 0 (by decide)) .stop
    let cost := fun f => required (region 0 (.year opening f) 1) 0
    cost bad = 2 ∧ cost .stop = 1 ∧ cost (.fork bad .stop) = 3 ∧
      cost (.fork mild .stop) = 2 := by
  norm_num [opening, exposed, required, region, joint, step, cap, terms, edge,
    next, grant, harvest, max_def, min_def]

end MathEconLib.Examples.RevolvingCredit.Weather
