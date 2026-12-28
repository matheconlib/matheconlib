/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Maximizers
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Seasonal household finance

A fixed package costs each household its funding gap. A loan replaces grant
dollars one for one. Unit savings are discounted expected recoveries net of
servicing costs. The principal budget limits gross lending, independently of
the fiscal objective. Loans are divisible. Households have no joint exit
constraints. A protected tranche may be committed before ranking residual loans.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.SeasonalCredit

open Finset

variable {H K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Residual principal feasible after protected tranches have been reserved. -/
def Feasible (s : Finset H) (cap : H → K) (B : K) (x : H → K) : Prop :=
  (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ cap i) ∧ ∑ i ∈ s, x i ≤ B

/-- Price of the lending limit and household best responses at that price. -/
def Supports (s : Finset H) (cap r : H → K) (B : K) (x : H → K) (p : K) : Prop :=
  Feasible s cap B x ∧ 0 ≤ p ∧ p * (B - ∑ i ∈ s, x i) = 0 ∧
    ∀ i ∈ s, ∀ z, 0 ≤ z → z ≤ cap i → (r i - p) * z ≤ (r i - p) * x i

variable {s : Finset H} {cap r x y : H → K} {B p : K}

/-- Fill the best remaining positive recovery first. A marginal borrower
can absorb the balance, including at a tie. -/
theorem exists_support (hc : ∀ i ∈ s, 0 ≤ cap i) (hB : 0 ≤ B) (r : H → K) :
    ∃ x p, Supports s cap r B x p := by
  classical
  suffices ∀ M : K, 0 ≤ M → (∀ i ∈ s, r i ≤ M) →
      ∃ x p, Supports s cap r B x p ∧ p ≤ M by
    by_cases hs : s.Nonempty
    · obtain ⟨a, _, ha⟩ := s.exists_max_image r hs
      obtain ⟨x, p, h, _⟩ := this (max 0 (r a)) (le_max_left ..)
        (fun i hi => (ha i hi).trans (le_max_right ..))
      exact ⟨x, p, h⟩
    · obtain ⟨x, p, h, _⟩ := this 0 le_rfl (fun i hi => (hs ⟨i, hi⟩).elim)
      exact ⟨x, p, h⟩
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    intro M hM hr
    by_cases hn : ∀ i ∈ s, r i ≤ 0
    · refine ⟨fun _ => 0, 0, ⟨⟨fun i hi => ⟨le_rfl, hc i hi⟩, by simpa⟩,
        le_rfl, zero_mul _, ?_⟩, hM⟩
      intro i hi z hz _
      rw [mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hn i hi) hz
    push Not at hn
    obtain ⟨j, hj, hjr⟩ := hn
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image r ⟨j, hj⟩
    have hpos := hjr.le.trans (hmax j hj)
    by_cases hb : B ≤ cap a
    · let v : H → K := fun i => if i = a then B else 0
      have hv : ∑ i ∈ s, v i = B := by simp [v, ha]
      refine ⟨v, r a, ⟨⟨?_, hv.le⟩, hpos, by rw [hv, sub_self, mul_zero], ?_⟩, hr a ha⟩
      · intro i hi
        by_cases e : i = a
        · subst i
          simpa [v] using And.intro hB hb
        · simp [v, e, hc i hi]
      · intro i hi z hz _
        by_cases e : i = a
        · simp [e]
        · simp only [v, ite_eq_right e, mul_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax i hi)) hz
    obtain ⟨w, q, ⟨⟨hw, hsum⟩, hq, hsl, hopt⟩, hqa⟩ :=
      ih (s.erase a) (erase_ssubset ha) (fun i hi => hc i (mem_of_mem_erase hi))
        (sub_nonneg.mpr (le_of_not_ge hb)) (r a) hpos
        (fun i hi => hmax i (mem_of_mem_erase hi))
    let v : H → K := fun i => if i = a then cap a else w i
    have hv : ∑ i ∈ s, v i = ∑ i ∈ s.erase a, w i + cap a := by
      rw [← sum_erase_add s v ha]
      congr 1
      · exact sum_congr rfl (fun i hi => ite_eq_right (mem_erase.mp hi).1)
      · simp [v]
    refine ⟨v, q, ⟨⟨?_, by rw [hv]; linarith⟩, hq, ?_, ?_⟩, hqa.trans (hr a ha)⟩
    · intro i hi
      by_cases e : i = a
      · subst i
        simp [v, hc a ha]
      · simpa [v, e] using hw i (mem_erase.mpr ⟨e, hi⟩)
    · rw [hv, add_comm, ← sub_sub]
      exact hsl
    · intro i hi z hz hzc
      by_cases e : i = a
      · subst i
        simpa [v] using mul_le_mul_of_nonneg_left hzc (sub_nonneg.mpr hqa)
      · simpa [v, e] using hopt i (mem_erase.mpr ⟨e, hi⟩) z hz hzc

/-- Fiscal outlay for a package with gap g, protected principal f and
discretionary principal x. The first term is the residual grant. -/
def bill (s : Finset H) (g f r x : H → K) : K :=
  ∑ i ∈ s, (g i - (f i + x i) + (1 - r i) * (f i + x i))

/-- Exact loss from leaving funds idle and lending away from the cutoff. -/
theorem Supports.gap (h : Supports s cap r B x p) (g f y : H → K) :
    bill s g f r y - bill s g f r x =
      p * (B - ∑ i ∈ s, y i) +
        ∑ i ∈ s, ((r i - p) * x i - (r i - p) * y i) := by
  have he : p * (B - ∑ i ∈ s, y i) = ∑ i ∈ s, p * (x i - y i) := by
    rw [← mul_sum, sum_sub_distrib]
    linarith only [h.2.2.1]
  rw [he, ← sum_add_distrib]
  unfold bill
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- A single price bounds savings even for a different lending budget. -/
theorem Supports.bound (h : Supports s cap r B x p) {C : K}
    (hy : Feasible s cap C y) (g f : H → K) :
    bill s g f r x - bill s g f r y ≤ p * (C - B) := by
  have ht := sum_le_sum (s := s) fun i hi =>
    h.2.2.2 i hi (y i) (hy.1 i hi).1 (hy.1 i hi).2
  have he := h.gap g f y
  rw [sum_sub_distrib] at he
  linarith only [he, ht, mul_nonneg h.2.1 (sub_nonneg.mpr hy.2)]

/-- An attained least bill, including a minimum commitment to each household.
The cap is total eligible credit, already bounded by the package gap. -/
theorem minimum_bill (g f : H → K) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ cap i)
    (hg : ∀ i ∈ s, cap i ≤ g i) (hB : ∑ i ∈ s, f i ≤ B) (r : H → K) :
    ∃ x p, Supports s (fun i => cap i - f i) r (B - ∑ i ∈ s, f i) x p ∧
      (∀ i ∈ s, f i ≤ f i + x i ∧ 0 ≤ g i - (f i + x i)) ∧
      (∑ i ∈ s, (f i + x i)) ≤ B ∧
      ∀ z, (∀ i ∈ s, f i ≤ z i ∧ z i ≤ cap i) → (∑ i ∈ s, z i) ≤ B →
        bill s g f r x ≤ bill s g (fun _ => 0) r z := by
  obtain ⟨x, p, h⟩ := exists_support (s := s) (cap := fun i => cap i - f i)
    (fun i hi => sub_nonneg.mpr (hf i hi).2) (sub_nonneg.mpr hB) r
  refine ⟨x, p, h, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hl, hu⟩ := h.1.1 i hi
    constructor <;> linarith [hg i hi]
  · rw [sum_add_distrib]
    linarith only [h.1.2]
  · intro z hz hs
    have hy : Feasible s (fun i => cap i - f i) (B - ∑ i ∈ s, f i)
        (fun i => z i - f i) :=
      ⟨fun i hi => ⟨sub_nonneg.mpr (hz i hi).1, sub_le_sub (hz i hi).2 le_rfl⟩,
        by rw [sum_sub_distrib]; exact sub_le_sub hs le_rfl⟩
    have ht := h.bound hy g f
    simpa [bill, sub_nonpos] using ht

/-- Harvest receipts after protected consumption, truncated by promised debt. -/
def paid (debt harvest food : K) : K := min debt (max 0 (harvest - food))

/-- A positive promise is safe precisely when the harvest covers both uses. -/
theorem safe_iff {d : K} (hd : 0 < d) (a n : K) :
    paid d a n = d ↔ d + n ≤ a := by
  rw [paid, min_eq_left_iff, le_max_iff, or_iff_right (not_le.mpr hd), le_sub_iff_add_le]

/-- A full guarantee pays the shortfall in each weather state. -/
theorem guarantee (d a n : K) :
    d - paid d a n = max 0 (d - max 0 (a - n)) := by
  unfold paid
  rcases le_total d (max 0 (a - n)) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

/-- Expected net recovery per unit of equal-sized farm loans under two yields.
Harvest and subsistence needs here are expressed per unit financed. -/
def recovery (q d bad good food fee : K) : K :=
  q * paid d bad food + (1 - q) * paid d good food - fee

omit [IsStrictOrderedRing K] in
/-- Moving probability to drought lowers savings by the repayment spread. -/
theorem drought_loss (q t d bad good food fee : K) :
    recovery q d bad good food fee - recovery (q + t) d bad good food fee =
      t * (paid d good food - paid d bad food) := by
  unfold recovery
  ring

/-- Probability-weighted bill with a single allocation fixed before verification. -/
def prior (s : Finset H) (g f a b : H → K) (q : K) (z : H → K) : K :=
  q * bill s g f a z + (1 - q) * bill s g f b z

omit [IsStrictOrderedRing K] [LinearOrder K] in
/-- Without verification, rank by mean recoveries. -/
theorem prior_eq (g f a b z : H → K) (q : K) :
    prior s g f a b q z = bill s g f (fun i => q * a i + (1 - q) * b i) z := by
  unfold prior bill
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Any supported plan minimizes the fiscal bill. -/
theorem Supports.le (h : Supports s cap r B x p) (hy : Feasible s cap B y)
    (g f : H → K) : bill s g f r x ≤ bill s g f r y := by
  simpa [sub_nonpos] using h.bound hy g f

/-- Perfect verification of two possible repayment profiles. The maximum
fee is nonnegative and compares against every uninformed feasible policy.
The fee is external to the principal budget. -/
theorem survey {a b z : H → K} {q u v : K} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : Supports s cap a B x p) (hb : Supports s cap b B y u)
    (hz : Supports s cap (fun i => q * a i + (1 - q) * b i) B z v)
    (g f : H → K) :
    let informed := q * bill s g f a x + (1 - q) * bill s g f b y
    0 ≤ prior s g f a b q z - informed ∧
      ∀ fee, (∀ w, Feasible s cap B w → informed + fee ≤ prior s g f a b q w) ↔
        fee ≤ prior s g f a b q z - informed := by
  intro informed
  constructor
  · exact sub_nonneg.mpr (add_le_add (mul_le_mul_of_nonneg_left (ha.le hz.1 g f) hq)
      (mul_le_mul_of_nonneg_left (hb.le hz.1 g f) (sub_nonneg.mpr hq')))
  · intro fee
    constructor
    · intro h
      exact le_sub_iff_add_le'.mpr (h z hz.1)
    · intro h w hw
      apply (le_sub_iff_add_le'.mp h).trans
      rw [prior_eq, prior_eq]
      exact hz.le hw g f

/-- Next harvest is base output plus the product of usable infrastructure
and nutrition up to satiation. -/
def output (base capacity intake need : K) : K :=
  base + capacity * min intake need

omit [IsStrictOrderedRing K] in
/-- Below satiation, additional food raises output by installed productivity
times additional intake. Above satiation it has no further output effect. -/
theorem nutrition_gain {i j n : K} (hi : i ≤ n) (hj : n ≤ j) (a k : K) :
    output a k j n - output a k i n = k * (n - i) := by
  unfold output
  rw [min_eq_left hi, min_eq_right hj]
  ring

/-- Two-season choice. Building now changes the next harvest and hence
repayment. Both regimes reoptimize credit. The comparison includes every
feasible no-build continuation, including ties. -/
theorem build_iff {a b : H → K} {u : K}
    (ha : Supports s cap a B x p) (hb : Supports s cap b B y u)
    (g f : H → K) {δ : K} (hd : 0 ≤ δ) (cost : K) :
    (∃ z, Feasible s cap B z ∧ ∀ w, Feasible s cap B w →
      cost + δ * bill s g f b z ≤ δ * bill s g f a w) ↔
      cost ≤ δ * (bill s g f a x - bill s g f b y) := by
  rw [mul_sub, le_sub_iff_add_le]
  constructor
  · rintro ⟨z, hz, h⟩
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb.le hz g f) hd)).trans (h x ha.1)
  · exact fun h => ⟨y, hb.1, fun w hw =>
      h.trans (mul_le_mul_of_nonneg_left (ha.le hw g f) hd)⟩

/-- Productive capacity needed to keep a loan current. With positive
effective intake this gives an exact threshold, even at satiation. -/
theorem safe_capacity {i n d : K} (hi : 0 < min i n) (hd : 0 < d)
    (a k food : K) :
    paid d (output a k i n) food = d ↔ (d + food - a) / min i n ≤ k := by
  rw [safe_iff hd, div_le_iff₀ hi, output, sub_le_iff_le_add, add_comm a]

/-- The first-period transfer needed to sustain next-period debt service.
If the required intake exceeds satiation no finite food grant works.
Food is the numeraire and all available cash is spent on it. -/
theorem transfer_iff {d k : K} (hd : 0 < d) (hk : 0 < k)
    (base cash grant need food : K) :
    let required := (d + food - base) / k
    (0 ≤ grant ∧ paid d (output base k (cash + grant) need) food = d) ↔
      required ≤ need ∧ max 0 (required - cash) ≤ grant := by
  dsimp only
  rw [safe_iff hd, output, max_le_iff, sub_le_iff_le_add, add_comm grant,
    ← and_assoc]
  constructor
  · rintro ⟨hg, h⟩
    have ht : (d + food - base) / k ≤ min (cash + grant) need := by
      rw [div_le_iff₀ hk, mul_comm]
      linarith only [h]
    exact ⟨⟨ht.trans (min_le_right ..), hg⟩, ht.trans (min_le_left ..)⟩
  · rintro ⟨⟨hn, hg⟩, hc⟩
    have ht := le_min hc hn
    rw [div_le_iff₀ hk, mul_comm] at ht
    exact ⟨hg, by linarith only [ht]⟩

/-- The supported plan belongs to MEL's full choice set, including ties. -/
theorem Supports.mem_maximizers (h : Supports s cap r B x p) (g f : H → K) :
    x ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (fun z => -bill s g f r z)) {z | Feasible s cap B z} := by
  rw [Choice.mem_maximizers_ofUtility, isMaxOn_iff]
  exact ⟨h.1, fun _ hy => neg_le_neg (h.le hy g f)⟩


/-- Exact fiscal premium for reserving credit for priority households.
Compare a supported unrestricted allocation x to the protected optimum
f + y. The two nonnegative terms price idle funds and displacement. -/
theorem equity_premium {f : H → K} {u : K}
    (hx : Supports s cap r B x p) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hy : Supports s (fun i => cap i - f i) r (B - ∑ i ∈ s, f i) y u)
    (g : H → K) :
    let z := fun i => f i + y i
    0 ≤ bill s g f r y - bill s g (fun _ => 0) r x ∧
    bill s g f r y - bill s g (fun _ => 0) r x =
      p * (B - ∑ i ∈ s, z i) +
        ∑ i ∈ s, ((r i - p) * x i - (r i - p) * z i) := by
  intro z
  have hz : Feasible s cap B z := by
    constructor
    · intro i hi
      obtain ⟨hl, hu⟩ := hy.1.1 i hi
      exact ⟨add_nonneg (hf i hi) hl, by unfold z; linarith only [hu]⟩
    · unfold z
      rw [sum_add_distrib]
      linarith only [hy.1.2]
  have he : bill s g f r y = bill s g (fun _ => 0) r z := by simp [bill, z]
  rw [he]
  exact ⟨sub_nonneg.mpr (hx.le hz g _), hx.gap g _ z⟩

/-- A rural investment changes both weather-state yields per loan unit.
The affordable construction cost includes the gain from retargeting.
Keeping the old borrowers gives a certified lower bound. -/
theorem build_floor {a b : H → K} {u δ : K}
    (hx : Supports s cap a B x p) (hy : Supports s cap b B y u)
    (hd : 0 ≤ δ) (g f : H → K) :
    δ * (∑ i ∈ s, (b i - a i) * (f i + x i)) ≤
      δ * (bill s g f a x - bill s g f b y) := by
  apply mul_le_mul_of_nonneg_left _ hd
  calc
    _ = bill s g f a x - bill s g f b x := by
      unfold bill
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by linarith only [hy.le hx.1 g f]

end MathEconLib.Examples.SeasonalCredit
