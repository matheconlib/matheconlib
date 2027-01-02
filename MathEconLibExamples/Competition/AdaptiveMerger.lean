/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.MergerBudget
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adaptive financing after a joint merger signal

Choose an investigation design and pay its fee before observing the signal.
Both regimes can condition posted terms on that same public signal. Only
the pooled regime can reassign intervention reserves across transactions.
Every listed signal must be covered, including any with zero mass.
Use unconditional masses in the cells, with additive welfare across deals.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest.Adaptive

open Shared

variable {S J : Type} [Fintype S] [Nonempty S] [Fintype J]

def peak (f : S → ℝ) := Finset.univ.sup' Finset.univ_nonempty f

theorem le_peak (f : S → ℝ) (s : S) : f s ≤ peak f :=
  Finset.le_sup' f (Finset.mem_univ s)

theorem peak_at (f : S → ℝ) : ∃ s, peak f = f s := by
  obtain ⟨s, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨s, h⟩

variable (x : S → J → ℝ)

def dedicated := ∑ j, peak fun s ↦ x s j

def pooledNeed := peak fun s ↦ ∑ j, x s j

/-- The exact cost of locking cash into separate accounts. -/
theorem dedicated_iff (b : ℝ) :
    dedicated x ≤ b ↔ ∃ a : J → ℝ, (∀ s j, x s j ≤ a j) ∧ (∑ j, a j) ≤ b := by
  constructor
  · exact fun h ↦ ⟨fun j ↦ peak fun s ↦ x s j, fun s j ↦ le_peak (fun t ↦ x t j) s, h⟩
  · rintro ⟨a, ha, hb⟩
    refine le_trans (Finset.sum_le_sum ?_) hb
    intro j _
    obtain ⟨s, he⟩ := peak_at fun t ↦ x t j
    exact he.trans_le (ha s j)

theorem pooled_iff (b : ℝ) : pooledNeed x ≤ b ↔ ∀ s, (∑ j, x s j) ≤ b := by
  constructor
  · exact fun h s ↦ (le_peak (fun t ↦ ∑ j, x t j) s).trans h
  · intro h
    obtain ⟨s, he⟩ := peak_at fun t ↦ ∑ j, x t j
    exact he.trans_le (h s)

theorem pooling_le : pooledNeed x ≤ dedicated x :=
  (pooled_iff x _).mpr fun s ↦ Finset.sum_le_sum fun j _ ↦ le_peak (fun t ↦ x t j) s

/-- No capital is released precisely when all deal peaks can coincide. -/
theorem common_peak_iff :
    pooledNeed x = dedicated x ↔ ∃ s, ∀ j, x s j = peak (fun t ↦ x t j) := by
  constructor
  · intro h
    obtain ⟨s, he⟩ := peak_at fun t ↦ ∑ j, x t j
    refine ⟨s, fun j ↦ le_antisymm (le_peak (fun t ↦ x t j) s) (le_of_not_gt fun hl ↦ ?_)⟩
    have ht : (∑ k, x s k) < dedicated x :=
      Finset.sum_lt_sum (fun k _ ↦ le_peak (fun t ↦ x t k) s) ⟨j, Finset.mem_univ _, hl⟩
    exact ht.ne (he.symm.trans h)
  · rintro ⟨s, hs⟩
    refine le_antisymm (pooling_le x) ?_
    exact (Finset.sum_congr rfl (fun j _ ↦ (hs j).symm)).trans_le
      ((pooled_iff x _).mp le_rfl s)

theorem factor_bound (hx : ∀ s j, 0 ≤ x s j) :
    dedicated x ≤ Fintype.card J * pooledNeed x := by
  have h (j : J) : peak (fun s ↦ x s j) ≤ pooledNeed x := by
    obtain ⟨s, he⟩ := peak_at fun t ↦ x t j
    rw [he]
    exact (Finset.single_le_sum (f := x s) (fun k _ ↦ hx s k) (Finset.mem_univ j)).trans
      ((pooled_iff x _).mp le_rfl s)
  simpa [dedicated] using (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h j)

/-- Mutually exclusive unit draws attain the factor for every nonempty size. -/
theorem exclusive [DecidableEq S] :
    let u : S → S → ℝ := fun s j ↦ if s = j then 1 else 0
    dedicated u = Fintype.card S ∧ pooledNeed u = 1 := by
  intro u
  have hp (j : S) : peak (fun s ↦ u s j) = 1 := by
    obtain ⟨s, he⟩ := peak_at fun t ↦ u t j
    refine le_antisymm (he.trans_le ?_) ?_
    · unfold u
      split <;> norm_num
    · simpa [u] using (le_peak (fun t ↦ u t j) j)
  constructor
  · simp [dedicated, hp]
  · obtain ⟨s, he⟩ := peak_at fun t ↦ ∑ j, u t j
    exact he.trans (by simp [u])

variable {Ω : Type} [Fintype Ω] (C : Cell Ω) (F : Finance)

/-- A finite action is either a ban or a cutoff at a private gain. -/
def cash : Option Ω → ℝ
  | none => 0
  | some i => draw C (C.joint i)

def gain : Option Ω → ℝ
  | none => 0
  | some i => candidate C F (C.joint i)

theorem cash_nonneg (i : Option Ω) : 0 ≤ cash C i := by
  cases i with
  | none => exact le_rfl
  | some i => exact draw_nonneg _ _

theorem implement_cash (i : Option Ω) :
    gain C F i ∈ outcomes C (fund F (cash C i)) := by
  cases i with
  | none => exact Or.inl rfl
  | some i =>
    exact attainable C (fund F (cash C (some i)))
      ((viable_iff _ _ (C.joint i)).mpr (le_max_right _ _))

/-- Arbitrary continuous terms can be replaced without extra cash or welfare loss. -/
theorem reduce_cell {b y : ℝ} (hb : 0 ≤ b) (hy : y ∈ outcomes C (fund F b)) :
    ∃ i, cash C i ≤ b ∧ y ≤ gain C F i := by
  rcases solve C (fund F b) with h | ⟨i, hv, hi⟩
  · exact ⟨none, hb, h.2 hy⟩
  · have hl : draw C (C.joint i) ≤ max 0 b := (viable_iff C _ _).mp hv
    rw [max_eq_right hb] at hl
    exact ⟨some i, hl, hi.2 hy⟩

/-- True permits pooling. False commits separate reserves before the signal. -/
def reserve (flex : Bool) (z : S → J → ℝ) :=
  if flex then pooledNeed z else dedicated z

theorem reserve_mono (flex : Bool) {z : S → J → ℝ} (h : ∀ s j, x s j ≤ z s j) :
    reserve flex x ≤ reserve flex z := by
  cases flex
  · refine (dedicated_iff x _).mpr ⟨fun j ↦ peak fun s ↦ z s j, ?_, le_rfl⟩
    exact fun s j ↦ (h s j).trans (le_peak (fun t ↦ z t j) s)
  · exact (pooled_iff x _).mpr fun s ↦
      (Finset.sum_le_sum fun j _ ↦ h s j).trans ((pooled_iff z _).mp le_rfl s)

variable {K : Type} (D : K → S → J → Cell Ω) (fee : K → ℝ)

/-- A design chosen ex ante and the action for each observed signal and deal. -/
abbrev Plan (K S J Ω : Type) := K × (S → J → Option Ω)

def draws (q : Plan K S J Ω) (s : S) (j : J) := cash (D q.1 s j) (q.2 s j)

def cost (flex : Bool) (q : Plan K S J Ω) :=
  fee q.1 + reserve flex (draws D q)

def netGain (q : Plan K S J Ω) :=
  (∑ s, ∑ j, gain (D q.1 s j) F (q.2 s j)) - fee q.1

/-- Continuous intervention allowances and actual posted policy outcomes.
The finance parameter supplies the fiscal technology. Its old cap is replaced. -/
def reaches (flex : Bool) (B w : ℝ) : Prop :=
  ∃ (k : K) (b y : S → J → ℝ), (∀ s j, 0 ≤ b s j) ∧
    fee k + reserve flex b ≤ B ∧
    (∀ s j, y s j ∈ outcomes (D k s j) (fund F (b s j))) ∧
    w ≤ (∑ s, ∑ j, y s j) - fee k

/-- Simultaneous finite reduction for the budget and welfare problems. -/
theorem reaches_iff (flex : Bool) (B w : ℝ) :
    reaches F D fee flex B w ↔
      ∃ q, cost D fee flex q ≤ B ∧ w ≤ netGain F D fee q := by
  constructor
  · rintro ⟨k, b, y, hb, hc, hy, hw⟩
    choose a ha hl using fun s j ↦ reduce_cell (D k s j) F (hb s j) (hy s j)
    refine ⟨(k, a), le_trans (add_le_add le_rfl (reserve_mono (draws D (k, a)) flex ha)) hc,
      hw.trans (sub_le_sub ?_ le_rfl)⟩
    exact Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun j _ ↦ hl s j
  · rintro ⟨q, hc, hw⟩
    exact ⟨q.1, draws D q, fun s j ↦ gain (D q.1 s j) F (q.2 s j),
      fun _ _ ↦ cash_nonneg _ _, hc, fun _ _ ↦ implement_cash _ _ _, hw⟩

theorem relax {B w : ℝ} (h : reaches F D fee false B w) : reaches F D fee true B w := by
  obtain ⟨q, hc, hw⟩ := (reaches_iff _ _ _ _ _ _).mp h
  exact (reaches_iff _ _ _ _ _ _).mpr
    ⟨q, le_trans (add_le_add le_rfl (pooling_le (draws D q))) hc, hw⟩

def optimum (flex : Bool) (B w : ℝ) :=
  IsGreatest {v | reaches F D fee flex B v} w

def minimum (flex : Bool) (w B : ℝ) :=
  IsLeast {b | reaches F D fee flex b w} B

section Search

variable [Finite K]

/-- Search over investigation designs and cutoff tables attains best welfare. -/
theorem maximize {flex : Bool} {B v : ℝ} (h : reaches F D fee flex B v) :
    ∃ q, cost D fee flex q ≤ B ∧ optimum F D fee flex B (netGain F D fee q) := by
  classical
  let _ := Fintype.ofFinite K
  let A := Finset.univ.filter fun q ↦ cost D fee flex q ≤ B
  obtain ⟨q, hc, _⟩ := (reaches_iff _ _ _ _ _ _).mp h
  obtain ⟨r, hr, hm⟩ := A.exists_max_image (netGain F D fee)
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  have hl := (Finset.mem_filter.mp hr).2
  refine ⟨r, hl, (reaches_iff _ _ _ _ _ _).mpr ⟨r, hl, le_rfl⟩, ?_⟩
  intro w hw
  obtain ⟨u, hu, he⟩ := (reaches_iff F D fee flex B w).mp hw
  exact he.trans (hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))

/-- The least capital for any attainable target is also attained. -/
theorem minimize {flex : Bool} {B w : ℝ} (h : reaches F D fee flex B w) :
    ∃ q, w ≤ netGain F D fee q ∧ minimum F D fee flex w (cost D fee flex q) := by
  classical
  let _ := Fintype.ofFinite K
  let A := Finset.univ.filter fun q ↦ w ≤ netGain F D fee q
  obtain ⟨q, _, hw⟩ := (reaches_iff _ _ _ _ _ _).mp h
  obtain ⟨r, hr, hm⟩ := A.exists_min_image (cost D fee flex)
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hl := (Finset.mem_filter.mp hr).2
  refine ⟨r, hl, (reaches_iff _ _ _ _ _ _).mpr ⟨r, le_rfl, hl⟩, ?_⟩
  intro b hb
  obtain ⟨u, hu, he⟩ := (reaches_iff F D fee flex b w).mp hb
  exact (hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)).trans hu

end Search

/-- Pooling is strictly valuable exactly when every way of matching
the adaptive optimum would breach the dedicated appropriation. -/
theorem welfare_strict_iff {B u v : ℝ} (hu : optimum F D fee false B u)
    (hv : optimum F D fee true B v) :
    u < v ↔ ∀ q, cost D fee true q ≤ B → netGain F D fee q = v → B < cost D fee false q := by
  constructor
  · intro h q _ hq
    exact lt_of_not_ge fun hc ↦ h.not_ge (hu.2
      ((reaches_iff F D fee false B v).mpr ⟨q, hc, hq.ge⟩))
  · intro h
    obtain ⟨q, hc, hw⟩ := (reaches_iff F D fee false B u).mp hu.1
    have hp : cost D fee true q ≤ B :=
      le_trans (add_le_add le_rfl (pooling_le (draws D q))) hc
    have ht : netGain F D fee q ≤ v :=
      hv.2 ((reaches_iff _ _ _ _ _ _).mpr ⟨q, hp, le_rfl⟩)
    exact lt_of_not_ge fun he ↦ (h q hp (le_antisymm ht (he.trans hw))).not_ge hc

/-- At a welfare target the savings are strict precisely when *every*
cheapest pooled implementation lacks a simultaneous peak. -/
theorem capital_strict_iff {w a b : ℝ} (ha : minimum F D fee true w a)
    (hb : minimum F D fee false w b) :
    a < b ↔ ∀ q, w ≤ netGain F D fee q → cost D fee true q = a →
      ¬ ∃ s, ∀ j, draws D q s j = peak (fun t ↦ draws D q t j) := by
  have low (q : Plan K S J Ω) (h : w ≤ netGain F D fee q) :
      a ≤ cost D fee true q :=
    ha.2 ((reaches_iff _ _ _ _ _ _).mpr ⟨q, le_rfl, h⟩)
  constructor
  · intro h q hw he hs
    have hh : cost D fee true q = cost D fee false q :=
      congrArg (fee q.1 + ·) ((common_peak_iff _).mpr hs)
    have hl : b ≤ cost D fee false q :=
      hb.2 ((reaches_iff _ _ _ _ _ _).mpr ⟨q, le_rfl, hw⟩)
    exact h.not_ge (hl.trans_eq (hh.symm.trans he))
  · intro h
    obtain ⟨q, hc, hw⟩ := (reaches_iff F D fee false b w).mp hb.1
    have hl := low q hw
    have hm : cost D fee true q ≤ cost D fee false q :=
      add_le_add le_rfl (pooling_le (draws D q))
    refine lt_of_not_ge fun he ↦ h q hw (le_antisymm (hm.trans (hc.trans he)) hl) ?_
    apply (common_peak_iff _).mp
    exact add_left_cancel (le_antisymm hm (hc.trans (he.trans hl)))

/-- The exact budget interval on which pooling alone makes a target reachable. -/
theorem window_iff {w a b : ℝ} (ha : minimum F D fee true w a)
    (hb : minimum F D fee false w b) (B : ℝ) :
    (reaches F D fee true B w ∧ ¬ reaches F D fee false B w) ↔ a ≤ B ∧ B < b := by
  have aux {flex : Bool} {c : ℝ} (h : minimum F D fee flex w c) :
      reaches F D fee flex B w ↔ c ≤ B := by
    refine ⟨fun hr ↦ h.2 hr, fun hl ↦ ?_⟩
    obtain ⟨q, hc, hw⟩ := (reaches_iff F D fee flex c w).mp h.1
    exact (reaches_iff _ _ _ _ _ _).mpr ⟨q, hc.trans hl, hw⟩
  rw [aux ha, aux hb, not_le]

/-- Including the certain investigation fee, the ratio is at most the
number of transactions. Negative fees are excluded for this bound. -/
theorem capital_bound [Nonempty J] {w a b : ℝ} (ha : minimum F D fee true w a)
    (hb : minimum F D fee false w b) (hf : ∀ k, 0 ≤ fee k) :
    a ≤ b ∧ b ≤ Fintype.card J * a := by
  obtain ⟨q, hc, hw⟩ := (reaches_iff F D fee true a w).mp ha.1
  have hl : b ≤ cost D fee false q :=
    hb.2 ((reaches_iff _ _ _ _ _ _).mpr ⟨q, le_rfl, hw⟩)
  have hn : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have hm := factor_bound (draws D q) (fun _ _ ↦ cash_nonneg _ _)
  refine ⟨ha.2 (relax F D fee hb.1), hl.trans ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (zero_le_one.trans hn))
  change fee q.1 + dedicated (draws D q) ≤
    (Fintype.card J : ℝ) * (fee q.1 + pooledNeed (draws D q))
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (hf _) hn) hm

/-- The invoice must fit the remaining cash and the welfare improvement. -/
def headroom (B u : ℝ) (q : Plan K S J Ω) :=
  min (B - cost D fee true q) (netGain F D fee q - u)

/-- An adoption fee is paid from the appropriation and is a real resource cost. -/
theorem service_iff (B u p : ℝ) :
    reaches F D fee true (B - p) (u + p) ↔ ∃ q, p ≤ headroom F D fee B u q := by
  rw [reaches_iff]
  apply exists_congr
  intro q
  rw [headroom, le_min_iff]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

/-- Exact willingness to pay for pooling, with an attaining plan.
It is bounded by the gross welfare gain and can be strictly smaller. -/
theorem service_price [Finite K] {B u v : ℝ} (hu : optimum F D fee false B u)
    (hv : optimum F D fee true B v) :
    ∃ q, let p := headroom F D fee B u q
         0 ≤ p ∧ p ≤ v - u ∧
           IsGreatest {t | reaches F D fee true (B - t) (u + t)} p := by
  classical
  let _ := Fintype.ofFinite K
  have hz : reaches F D fee true (B - 0) (u + 0) := by
    rw [sub_zero, add_zero]
    exact relax F D fee hu.1
  obtain ⟨r, hr⟩ := (service_iff _ _ _ _ _ _).mp hz
  obtain ⟨q, _, hm⟩ := Finset.univ.exists_max_image (headroom F D fee B u)
    ⟨r, Finset.mem_univ _⟩
  have hn := hr.trans (hm r (Finset.mem_univ _))
  have hc : cost D fee true q ≤ B :=
    sub_nonneg.mp (hn.trans (min_le_left _ _))
  have hw : netGain F D fee q ≤ v :=
    hv.2 ((reaches_iff _ _ _ _ _ _).mpr ⟨q, hc, le_rfl⟩)
  refine ⟨q, hn, le_trans (min_le_right _ _) (sub_le_sub hw le_rfl),
    (service_iff _ _ _ _ _ _).mpr ⟨q, le_rfl⟩, ?_⟩
  intro t ht
  obtain ⟨a, ha⟩ := (service_iff F D fee B u t).mp ht
  exact ha.trans (hm a (Finset.mem_univ _))

section Sharp

variable [DecidableEq S]

/-- One valuable rescue per signal. Use unit mass per signal, so welfare
is measured in sums rather than averages. Firms lose one in every cell.
A subsidy costs one in distortion and workers gain three or two. -/
def rotation (_ : Unit) (s j : S) : Cell Unit where
  joint _ := -1
  damage _ := if s = j then -3 else -2
  mass _ := 1
  nonneg _ := zero_le_one

omit [Fintype S] [Nonempty S] in
private theorem rotation_draw (s j : S) :
    draw (rotation () s j) (-1) = 1 := by
  have hp : protection (rotation () s j) (-1) = 0 := by
    refine le_antisymm ((protection_iff _ _ _).mpr ⟨le_rfl, ?_⟩)
      (((protection_iff _ _ _).mp le_rfl).1)
    intro i _
    by_cases h : s = j <;> norm_num [rotation, h]
  rw [draw_eq, hp]
  norm_num

omit [Fintype S] [Nonempty S] in
private theorem rotation_gain (s j : S) (i : Option Unit) :
    gain (rotation () s j) unitFund i =
      if s = j then cash (rotation () s j) i else 0 := by
  cases i with
  | none => simp [gain, cash]
  | some i =>
    have hl : levy (rotation () s j) unitFund (-1) = -1 := by
      have h := levy_draw (rotation () s j) unitFund (-1)
      rw [rotation_draw, max_def] at h
      split at h <;> linarith
    change candidate (rotation () s j) unitFund (-1) =
      if s = j then draw (rotation () s j) (-1) else 0
    rw [candidate, hl, rotation_draw]
    by_cases h : s = j <;> norm_num [score, rotation, unitFund, fiscal, h]

/-- In this economy any dedicated policy earns at most its appropriation. -/
theorem rotation_cap (q : Plan Unit S S Unit) :
    netGain unitFund rotation (fun _ ↦ 0) q ≤ cost rotation (fun _ ↦ 0) false q := by
  have he : netGain unitFund rotation (fun _ ↦ 0) q = ∑ s, draws rotation q s s := by
    unfold netGain
    rw [sub_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (∑ j, gain (rotation () s j) unitFund (q.2 s j)) =
      cash (rotation () s s) (q.2 s s)
    simp [rotation_gain]
  rw [he, cost, zero_add]
  change _ ≤ dedicated (draws rotation q)
  exact Finset.sum_le_sum fun j _ ↦ le_peak (fun s ↦ draws rotation q s j) j

/-- One pooled unit delivers welfare n. The same welfare needs exactly n
dedicated units, even after reoptimizing all posted terms. -/
theorem sharp_capital (T : Type) [Fintype T] [Nonempty T] [DecidableEq T] :
    minimum unitFund (rotation (S := T)) (fun _ ↦ 0) true (Fintype.card T) 1 ∧
    minimum unitFund (rotation (S := T)) (fun _ ↦ 0) false (Fintype.card T)
      (Fintype.card T) := by
  let q : Plan Unit T T Unit := ((), fun s j ↦ if s = j then some () else none)
  have hd : draws rotation q = fun s j ↦ if s = j then 1 else 0 := by
    funext s j
    by_cases h : s = j
    · rw [ite_eq_left h]
      change cash (rotation () s j) (if s = j then some () else none) = 1
      rw [ite_eq_left h]
      exact rotation_draw s j
    · simp [draws, q, h, cash]
  have hv : netGain unitFund rotation (fun _ ↦ 0) q = Fintype.card T := by
    have he (s : T) : (∑ j, gain (rotation () s j) unitFund (q.2 s j)) = 1 := by
      simpa [rotation_gain, q] using
        (show cash (rotation () s s) (some ()) = 1 from rotation_draw s s)
    change (∑ s, ∑ j, gain (rotation () s j) unitFund (q.2 s j)) - 0 = _
    simp [he]
  have hc : dedicated (draws rotation q) = Fintype.card T ∧
      pooledNeed (draws rotation q) = 1 := by
    rw [hd]
    exact exclusive (S := T)
  have upper (b : ℝ) (hb : reaches unitFund (rotation (S := T)) (fun _ ↦ 0) true b
      (Fintype.card T)) : 1 ≤ b := by
    obtain ⟨r, hr, hw⟩ := (reaches_iff _ _ _ _ _ _).mp hb
    have hl := hw.trans (rotation_cap r)
    rw [cost, zero_add] at hr hl
    have hm := factor_bound (draws rotation r) (fun _ _ ↦ cash_nonneg _ _)
    have hn : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
    apply le_trans _ hr
    change 1 ≤ pooledNeed (draws rotation r)
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hl.trans hm) hn
  constructor
  · refine ⟨(reaches_iff _ _ _ _ _ _).mpr ⟨q, ?_, hv.ge⟩, fun {b} h ↦ upper b h⟩
    rw [cost, zero_add]
    exact hc.2.le
  · refine ⟨(reaches_iff _ _ _ _ _ _).mpr ⟨q, ?_, hv.ge⟩, ?_⟩
    · rw [cost, zero_add]
      exact hc.1.le
    · intro b h
      obtain ⟨r, hr, hw⟩ := (reaches_iff unitFund rotation _ false b _).mp h
      exact hw.trans ((rotation_cap r).trans hr)

end Sharp

end MathEconLibExamples.SupplierOwnership.SecondBest.Adaptive
