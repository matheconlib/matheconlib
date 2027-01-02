/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLibExamples.AssetPricing.CompressedCall
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Rounding a state report to price intervals

Assign each terminal price to a nearest conditional mean of the original report.
At strike K compare with the original exercise decisions at the two adjacent
means. Their combined regret pays for the rounded report's exercise errors.
Null cells and repeated prices need no positivity assumption.

If the original report respects price ties, a different rounding improves
the factor from two to the golden ratio. For each price y choose the least
original center a for which the expected positive part of X − a restricted
to X ≤ y is at most φ times the error budget. The eligible set shrinks as y
increases. Thus the new centers are monotone and at any strike the exercise
policy can make errors in only one direction.
-/
@[expose] public noncomputable section
namespace MathEconLib.Examples.CompressedCall
open Finset MathEconLib.Probability

variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (x : S → ℝ) (r : S → B) (p : FinDist S)

/-- Each label contains all observations between any two prices it reports. -/
def IntervalReport {ι β : Type*} (price : ι → ℝ) (report : ι → β) : Prop :=
  ∀ i j k, price i ≤ price j → price j ≤ price k → report i = report k → report i = report j

private def center (b : B) : ℝ :=
  (∑ i ∈ univ with r i = b, p.pmf i * x i) / ∑ i ∈ univ with r i = b, p.pmf i

omit [Fintype B] in
private theorem net (b : B) (t : ℝ) :
    (∑ i ∈ univ with r i = b, p.pmf i * (x i - t)) =
      (∑ i ∈ univ with r i = b, p.pmf i) * (center x r p b - t) := by
  let s := univ.filter fun i => r i = b
  unfold center
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  congr 1
  by_cases h : (∑ i ∈ s, p.pmf i) = 0
  · have hz := (sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => p.nonneg i)).mp h
    have e : (∑ i ∈ s, p.pmf i * x i) = 0 :=
      sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    change (∑ i ∈ s, p.pmf i * x i) = (∑ i ∈ s, p.pmf i) * _
    rw [e, h, zero_mul]
  exact (mul_div_cancel₀ _ h).symm

/-- Foregone payoff relative to observing the terminal price before exercise. -/
def regret (u t : ℝ) (exercise : Bool) : ℝ :=
  max 0 (u - t) - if exercise then u - t else 0

private theorem account (t : ℝ) (d : B → Bool) :
    (∑ i, p.pmf i * regret (x i) t (d (r i))) =
      call x p t - ∑ b, if d b then (∑ i ∈ univ with r i = b, p.pmf i * (x i - t)) else 0 := by
  simp only [regret, mul_sub, sum_sub_distrib, call, FinDist.expect, smul_eq_mul]
  congr 1
  rw [← sum_fiberwise univ r]
  refine sum_congr rfl fun b _ => ?_
  split
  · rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2, ite_eq_left ‹d b = true›, mul_sub]
  · apply sum_eq_zero
    intro i hi
    rw [(mem_filter.mp hi).2, ite_eq_right ‹¬d b = true›, mul_zero]

private theorem optimal (d : B → Bool) (t : ℝ)
    (h : ∀ b, if d b then t ≤ center x r p b else center x r p b ≤ t) :
    (∑ i, p.pmf i * regret (x i) t (d (r i))) = call x p t - compressed x r p t := by
  rw [account]
  unfold compressed
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [net]
  have hw : 0 ≤ ∑ i ∈ univ with r i = b, p.pmf i := sum_nonneg fun i _ => p.nonneg i
  specialize h b
  split at h
  · rw [ite_eq_left ‹d b = true›, max_eq_right (mul_nonneg hw (sub_nonneg.mpr h))]
  · rw [ite_eq_right ‹¬d b = true›,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr h))]

/-- The loss is attained by an exercise policy and is no larger than the
expected regret of any policy based on the report. -/
theorem loss_isLeast (K : ℝ) :
    IsLeast (Set.range fun d : B → Bool => ∑ i, p.pmf i * regret (x i) K (d (r i)))
      (call x p K - compressed x r p K) := by
  constructor
  · let d := fun b => decide (K < center x r p b)
    refine ⟨d, optimal x r p d K ?_⟩
    intro b
    simp only [d, decide_eq_true_eq]
    split <;> linarith
  rintro _ ⟨d, rfl⟩
  dsimp only
  rw [account]
  apply sub_le_sub_left
  unfold compressed
  apply sum_le_sum
  intro j _
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

private theorem policy_bound (K : ℝ) (d : B → Bool) :
    call x p K - compressed x r p K ≤ ∑ i, p.pmf i * regret (x i) K (d (r i)) :=
  (loss_isLeast x r p K).2 ⟨d, rfl⟩

private theorem midpoint {u a b : ℝ} (ha : a < b) (h : |u - a| ≤ |u - b|) :
    2 * u ≤ a + b := by
  rcases le_total u b with e | e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    linarith [le_abs_self (u - a)]
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
  linarith [le_abs_self (u - a)]

omit [Fintype S] [Fintype B] [DecidableEq B] in
private theorem nearest [Finite B] [Nonempty B] (m : B → ℝ) :
    ∃ q : S → B, IntervalReport x q ∧ ∀ i b, |x i - m (q i)| ≤ |x i - m b| := by
  classical
  let _ := Fintype.ofFinite B
  choose f _ hf using fun y : ℝ => univ.exists_min_image (fun b => |y - m b|) univ_nonempty
  let q := fun i => Function.invFun m (m (f (x i)))
  have eq (i : S) : m (q i) = m (f (x i)) := Function.invFun_eq (Set.mem_range_self _)
  have close (i : S) (b : B) : |x i - m (q i)| ≤ |x i - m b| := by
    rw [eq]
    exact hf _ b (mem_univ b)
  have mono (i j : S) (h : x i ≤ x j) : m (q i) ≤ m (q j) := by
    rcases h.eq_or_lt with e | e
    · rw [eq, eq, e]
    by_contra! bad
    have lo := midpoint bad (close j (q i))
    have hi := midpoint (show -m (q i) < -m (q j) by linarith)
      (u := -x i) (by simpa only [neg_sub_neg, abs_sub_comm] using close i (q j))
    linarith
  refine ⟨q, ?_, close⟩
  intro i j k hij hjk e
  have h := mono j k hjk
  rw [← e] at h
  have same := (mono i j hij).antisymm h
  rw [eq, eq] at same
  exact congrArg (Function.invFun m) same

omit [Fintype S] [Fintype B] [DecidableEq B] in
private theorem bracket [Finite B] (m : B → ℝ) (K : ℝ) :
    ∃ a b : ℝ, a ≤ K ∧ K ≤ b ∧
      (∀ j, m j ≤ K → m j ≤ a ∧ ∃ i, m i = a) ∧
      (∀ j, K < m j → K < b ∧ b ≤ m j ∧ ∃ i, m i = b) := by
  classical
  let _ := Fintype.ofFinite B
  have left : ∃ a, a ≤ K ∧ ∀ j, m j ≤ K → m j ≤ a ∧ ∃ i, m i = a := by
    let s := univ.filter fun i => m i ≤ K
    by_cases h : s.Nonempty
    · obtain ⟨i, hi, hi'⟩ := s.exists_max_image m h
      exact ⟨m i, (mem_filter.mp hi).2, fun j hj =>
        ⟨hi' j (mem_filter.mpr ⟨mem_univ _, hj⟩), i, rfl⟩⟩
    exact ⟨K, le_rfl, fun j hj => (h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim⟩
  obtain ⟨a, ha, l⟩ := left
  let s := univ.filter fun i => K < m i
  by_cases h : s.Nonempty
  · obtain ⟨i, hi, hi'⟩ := s.exists_min_image m h
    exact ⟨a, m i, ha, (mem_filter.mp hi).2.le, l, fun j hj =>
      ⟨(mem_filter.mp hi).2, hi' j (mem_filter.mpr ⟨mem_univ _, hj⟩), i, rfl⟩⟩
  exact ⟨a, K, ha, le_rfl, l, fun j hj => (h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).elim⟩

/-- Rounding each price to a nearest report mean costs at most the sum of the
original losses at two strikes bracketing the requested strike. -/
theorem interval_rounding :
    ∃ q : S → B, IntervalReport x q ∧ ∀ K : ℝ, ∃ a b : ℝ, a ≤ K ∧ K ≤ b ∧
      call x p K - compressed x q p K ≤
        (call x p a - compressed x r p a) + (call x p b - compressed x r p b) := by
  classical
  cases isEmpty_or_nonempty B with
  | inl he =>
    let _ : IsEmpty S := ⟨fun i => he.false (r i)⟩
    have h := p.sum_one
    simp at h
  | inr hb =>
    let m := center x r p
    obtain ⟨q, hq, near⟩ := nearest x m
    refine ⟨q, hq, fun K => ?_⟩
    obtain ⟨a, b, ha, hb', left, right⟩ := bracket m K
    let d := fun j => decide (K < m j)
    have good (t : ℝ) (lo : a ≤ t) (hi : t ≤ b) (j : B) :
        if d j then t ≤ center x r p j else center x r p j ≤ t := by
      simp only [d, decide_eq_true_eq]
      split
      · exact hi.trans (right j ‹_›).2.1
      · exact (left j (le_of_not_gt ‹_›)).1.trans lo
    refine ⟨a, b, ha, hb', ?_⟩
    rw [← optimal x r p d a (good a le_rfl (ha.trans hb')),
        ← optimal x r p d b (good b (ha.trans hb') le_rfl)]
    refine le_trans (policy_bound x q p K d) ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
    have up (h : m (q i) ≤ K) (e : K < m (r i)) : 2 * x i ≤ a + b := by
      obtain ⟨lt, -, j, hj⟩ := right _ e
      have hn := near i j
      rw [hj] at hn
      linarith [midpoint (h.trans_lt lt) hn, (left _ h).1]
    have down (h : K < m (q i)) (e : m (r i) ≤ K) : a + b ≤ 2 * x i := by
      obtain ⟨-, j, hj⟩ := left _ e
      have hn := near i j
      rw [hj] at hn
      have aux := midpoint (show -m (q i) < -a by linarith) (u := -x i)
        (by simpa only [neg_sub_neg, abs_sub_comm] using hn)
      linarith [(right _ h).2.1]
    simp only [regret, d, decide_eq_true_eq, max_def]
    grind

/-- A uniform error guarantee survives restriction to price intervals with
a factor of two and no increase in alphabet size. -/
theorem interval_two {ε : ℝ} (h : ∀ t, call x p t - compressed x r p t ≤ ε) :
    ∃ q : S → B, IntervalReport x q ∧ ∀ t, call x p t - compressed x q p t ≤ 2 * ε := by
  obtain ⟨q, hq, he⟩ := interval_rounding x r p
  refine ⟨q, hq, fun t => ?_⟩
  obtain ⟨a, b, -, -, hab⟩ := he t
  linarith [h a, h b]


/-! ## Reports that respect price ties

At a cut y, the cumulative cost of not exercising below y and the cost of
exercising above y both count the pivot. Weight the side of its original
decision by the golden ratio. The identity f² = f + 1 pays for this overlap.
-/
namespace Golden

private def low (a y u : ℝ) := if u ≤ y then max 0 (u - a) else 0
private def high (b y u : ℝ) := if y ≤ u then max 0 (b - u) else 0

private theorem charge {a b y u c d f : ℝ} (ha : a < y) (hb : y < b)
    (hc : 0 < c) (hd : 0 < d) (hf : 1 ≤ f) (hcd : c ≤ f * d) (hdc : d ≤ f * c)
    (e : Bool) (ht : u = y → c + d ≤ if e then f * d else f * c) :
    c * (b - y) * low a y u + d * (y - a) * high b y u ≤
      c * (b - y) * (f * regret u a e) + d * (y - a) * (f * regret u b e) := by
  have l := sub_pos.mpr ha
  have r' := sub_pos.mpr hb
  have fc := mul_pos (by linarith : 0 < f) hc
  have fd := mul_pos (by linarith : 0 < f) hd
  have cl : c ≤ f * c := by nlinarith
  have dr : d ≤ f * d := by nlinarith
  have off (t : ℝ) : regret u t false = max 0 (u - t) := by simp [regret]
  have on' (t : ℝ) : regret u t true = max 0 (t - u) := by
    simp only [regret, ite_true, max_def]
    split_ifs <;> linarith
  rcases lt_trichotomy u y with h | h | h
  · simp only [low, high, ite_eq_left h.le, ite_eq_right h.not_ge, mul_zero, add_zero]
    cases e
    · rw [off, off, max_eq_left (sub_nonpos.mpr (h.trans hb).le)]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr cl) r'.le)
        (le_max_left (0 : ℝ) (u - a))]
    rw [on', on', max_eq_right (sub_nonneg.mpr (h.trans hb).le)]
    have z : max 0 (u - a) ≤ y - a := max_le l.le (by linarith)
    linarith only [mul_nonneg (mul_pos hc r').le (sub_nonneg.mpr z),
      mul_nonneg (sub_nonneg.mpr hcd) (mul_pos l r').le,
      mul_nonneg (mul_pos fd l).le (sub_pos.mpr h).le,
      mul_nonneg (mul_pos fc r').le (le_max_left (0 : ℝ) (a - u))]
  · specialize ht h
    subst u
    simp only [low, high, le_refl, ite_true, max_eq_right l.le, max_eq_right r'.le]
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ht
    · rw [off, off, max_eq_right l.le, max_eq_left (sub_nonpos.mpr hb.le)]
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (mul_pos l r').le]
    rw [on', on', max_eq_right r'.le, max_eq_left (sub_nonpos.mpr ha.le)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (mul_pos l r').le]
  simp only [low, high, ite_eq_left h.le, ite_eq_right h.not_ge, mul_zero, zero_add]
  cases e
  · rw [off, off, max_eq_right (sub_nonneg.mpr (ha.trans h).le)]
    have z : max 0 (b - u) ≤ b - y := max_le r'.le (by linarith)
    linarith only [mul_nonneg (mul_pos hd l).le (sub_nonneg.mpr z),
      mul_nonneg (sub_nonneg.mpr hdc) (mul_pos l r').le,
      mul_nonneg (mul_pos fc r').le (sub_pos.mpr h).le,
      mul_nonneg (mul_pos fd l).le (le_max_left (0 : ℝ) (u - b))]
  rw [on', on', max_eq_left (sub_nonpos.mpr (ha.trans h).le)]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr dr) l.le)
    (le_max_left (0 : ℝ) (b - u))]

private def cost (p : FinDist S) (g : ℝ → ℝ) := ∑ i, p.pmf i * g (x i)

omit [Fintype B] [DecidableEq B] in
private theorem cut {a b f ε : ℝ} (hf : 1 < f) (hs : f ^ 2 = f + 1)
    (tie : ∀ i j, x i = x j → r i = r j) (j : S) (ha : a < x j) (hb : x j < b)
    (e : B → Bool)
    (hl : (∑ i, p.pmf i * regret (x i) a (e (r i))) ≤ ε)
    (hr : (∑ i, p.pmf i * regret (x i) b (e (r i))) ≤ ε) :
    cost x p (low a (x j)) ≤ f * ε ∨ cost x p (high b (x j)) ≤ f * ε := by
  have weights : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c ≤ f * d ∧ d ≤ f * c ∧
      c + d ≤ if e (r j) then f * d else f * c := by
    split
    · exact ⟨1, f, by norm_num, by linarith, by nlinarith, by linarith, by nlinarith⟩
    exact ⟨f, 1, by linarith, by norm_num, by linarith, by nlinarith, by nlinarith⟩
  obtain ⟨c, d, hc, hd, cd, dc, ht⟩ := weights
  have A := mul_pos hc (sub_pos.mpr hb)
  have D := mul_pos hd (sub_pos.mpr ha)
  have fp : 0 < f := by linarith
  by_contra! bad
  have hh := add_lt_add
    (mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left hl fp.le).trans_lt bad.1) A)
    (mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left hr fp.le).trans_lt bad.2) D)
  apply hh.not_ge
  simp only [cost, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := charge ha hb hc hd hf.le cd dc (e (r i)) (u := x i)
    (fun he => by rw [tie i j he]; exact ht)
  linarith only [mul_le_mul_of_nonneg_left h (p.nonneg i)]

private theorem increasing {a b y z : ℝ} (hab : a ≤ b) (hy : y ≤ z) :
    cost x p (low b y) ≤ cost x p (low a z) := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
  unfold low
  split_ifs <;> grind

set_option maxHeartbeats 2000000 in
-- Compare the two extreme price errors with the costs at bracketing means.
/-- Rounding to the least affordable conditional mean gives the golden-ratio
guarantee whenever the input report treats equal prices alike. -/
theorem rounding {f ε : ℝ} (hf : 1 < f) (hs : f ^ 2 = f + 1)
    (tie : ∀ i j, x i = x j → r i = r j)
    (h : ∀ t, call x p t - compressed x r p t ≤ ε) :
    ∃ q : S → B, IntervalReport x q ∧ ∀ t, call x p t - compressed x q p t ≤ f * ε := by
  classical
  let m := center x r p
  have hS : Nonempty S := by
    by_contra! he
    have h1 := p.sum_one
    simp at h1
  have hB : Nonempty B := hS.map r
  obtain ⟨u, -, hu⟩ := univ.exists_max_image m univ_nonempty
  have top := optimal x r p (fun _ => false) (m u) (fun j => hu j (mem_univ j))
  have wall := top.trans_le (h (m u))
  have ez : 0 ≤ ε := le_trans (sum_nonneg (fun i _ =>
    mul_nonneg (p.nonneg i) (by simp [regret]))) wall
  have ef : ε ≤ f * ε := by nlinarith
  let s := fun i => univ.filter fun j => cost x p (low (m j) (x i)) ≤ f * ε
  have feasible (i : S) : (s i).Nonempty := by
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, le_trans ?_ (wall.trans ef)⟩⟩
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg j)
    simp only [low, regret, Bool.false_eq_true, ite_false, sub_zero]
    split <;> simp
  choose g hg least using fun i => (s i).exists_min_image m (feasible i)
  let q := fun i => Function.invFun m (m (g i))
  have eq (i : S) : m (q i) = m (g i) := Function.invFun_eq (Set.mem_range_self _)
  have ok (i : S) : cost x p (low (m (q i)) (x i)) ≤ f * ε := by
    rw [eq]
    exact (mem_filter.mp (hg i)).2
  have small (i : S) (j : B) (hj : cost x p (low (m j) (x i)) ≤ f * ε) :
      m (q i) ≤ m j := by
    rw [eq]
    exact least i j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have mono (i j : S) (hij : x i ≤ x j) : m (q i) ≤ m (q j) :=
    small i _ ((increasing x p le_rfl hij).trans (ok j))
  refine ⟨q, ?_, fun K => ?_⟩
  · intro i j k ij jk e
    have aux := mono j k jk
    rw [← e] at aux
    have same := (mono i j ij).antisymm aux
    rw [eq, eq] at same
    exact congrArg (Function.invFun m) same
  let d := fun j => decide (K < m j)
  refine le_trans (policy_bound x q p K d) ?_
  by_cases miss : ∃ i, m (q i) ≤ K ∧ K < x i
  · obtain ⟨i, hi, hx⟩ := miss
    obtain ⟨j, hj, hj'⟩ := (univ.filter fun k => m (q k) ≤ K).exists_max_image x
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hjk := (mem_filter.mp hj).2
    refine le_trans ?_ (ok j)
    refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg k)
    by_cases hk : m (q k) ≤ K
    · have hjx := hj' k (mem_filter.mpr ⟨mem_univ _, hk⟩)
      simp only [regret, d, low, decide_eq_true_eq, max_def]
      grind
    have hkx : K < x k := hx.trans_le (le_of_not_gt fun e =>
      hk ((mono k i e.le).trans hi))
    simp only [regret, d, low, decide_eq_true_eq, max_def]
    grind
  push Not at miss
  by_cases allOn : ∀ j, K < m j
  · refine le_trans ?_ ((h K).trans ef)
    rw [← optimal x r p d K (fun j => by
      simp only [d, decide_eq_true_eq, ite_eq_left (allOn j)]
      exact (allOn j).le)]
    exact le_of_eq (sum_congr rfl fun i _ => by simp [d, allOn])
  push Not at allOn
  obtain ⟨v, hv⟩ := allOn
  let onSet := univ.filter fun i => K < m (q i)
  by_cases active : onSet.Nonempty
  · obtain ⟨j, hj, hj'⟩ := onSet.exists_min_image x active
    obtain ⟨a, b, ha, hb, left, right⟩ := bracket m K
    obtain ⟨-, w, hw⟩ := left v hv
    obtain ⟨kb, -⟩ := right _ (mem_filter.mp hj).2
    have expensive : ¬ cost x p (low a (x j)) ≤ f * ε := by
      rw [← hw]
      exact fun h' => (mem_filter.mp hj).2.not_ge ((small j w h').trans (hw.le.trans ha))
    have ax : a < x j := by
      by_contra! bad
      apply expensive
      refine le_trans ?_ (ez.trans ef)
      apply sum_nonpos
      intro i _
      apply mul_nonpos_of_nonneg_of_nonpos (p.nonneg i)
      unfold low
      split <;> grind
    have pay : cost x p (high b (x j)) ≤ f * ε := by
      by_cases xb : x j < b
      · have good (t : ℝ) (lo : a ≤ t) (hi : t ≤ b) (l : B) :
            if d l then t ≤ center x r p l else center x r p l ≤ t := by
          simp only [d, decide_eq_true_eq]
          split
          · exact hi.trans (right l ‹_›).2.1
          · exact (left l (le_of_not_gt ‹_›)).1.trans lo
        exact (cut x r p hf hs tie j ax xb d
          ((optimal x r p d a (good a le_rfl (ha.trans hb))).trans_le (h a))
          ((optimal x r p d b (good b (ha.trans hb) le_rfl)).trans_le (h b))).resolve_left expensive
      refine le_trans ?_ (ez.trans ef)
      apply sum_nonpos
      intro i _
      apply mul_nonpos_of_nonneg_of_nonpos (p.nonneg i)
      unfold high
      split <;> grind
    refine le_trans ?_ pay
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg i)
    by_cases hi : K < m (q i)
    · have ji := hj' i (mem_filter.mpr ⟨mem_univ _, hi⟩)
      simp only [regret, high, d, decide_eq_true_eq, max_def]
      grind
    have hh := miss i (le_of_not_gt hi)
    simp only [regret, high, d, decide_eq_true_eq, max_def]
    grind
  refine le_trans ?_ (ez.trans ef)
  apply sum_nonpos
  intro i _
  have hq : ¬ K < m (q i) := fun e => active ⟨i, mem_filter.mpr ⟨mem_univ _, e⟩⟩
  have hh := miss i (le_of_not_gt hq)
  simp [regret, d, hq, sub_nonpos.mpr hh]

end Golden
end MathEconLib.Examples.CompressedCall
