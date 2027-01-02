/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.ResearchRounds
import Mathlib.Tactic.Linarith

/-!
# Pricing faster research

In the address market of ResearchRounds a simultaneous batch costs one period
of delay, irrespective of its size. Even an empty batch (waiting) consumes time.
The deadline counts periods. Faster delivery reduces the opportunity cost per
period. An upfront fee enters welfare separately from the report count cap.

See Hébert and Woodford, *Rational Inattention When Decisions Take Time*, on
costly time in sequential decisions. Here the criterion is worst-case loss.
-/

@[expose] public section

namespace MathEconLibExamples.ResearchSpeed

open ResearchRounds FactorInformation

variable {k : ℕ}

/-- With r periods and b purchases left, stop now or spend one period on a batch.
The continuation may use exactly the answers observed. -/
def Timed (c d : ℝ) : ℕ → ℕ → Set (World k) → ℝ → Prop
  | 0, _, X, L => stop X L
  | r + 1, b, X, L => stop X L ∨ ∃ C : Finset (Query k), C.card ≤ b ∧
      ∀ s ∈ X, Timed c d r (b - C.card) (fiber answer X C s) (L - C.card * c - d)

/-- At most k+1 reports can be bought, irrespective of the deadline. -/
def Feasible (k r : ℕ) (c d L : ℝ) :=
  Timed (k := k) c d r (k + 1) Set.univ L

variable {c d e L z : ℝ} {r b n i : ℕ} {X : Set (World k)}

private theorem nonneg (hc : 0 < c) (hd : 0 ≤ d) (hx : X.Nonempty)
    (h : Timed c d r b X L) : 0 ≤ L := by
  have aux {Y : Set (World k)} {l : ℝ} (hy : Y.Nonempty) (ha : stop Y l) : 0 ≤ l := by
    obtain ⟨s, hs⟩ := hy
    obtain ⟨p, hp⟩ := ha
    have he := hp s hs ∅
    rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)] at he
    simpa using he
  induction r generalizing X b L with
  | zero => exact aux hx h
  | succ r ih =>
    rw [Timed] at h
    rcases h with ha | ⟨C, _, hw⟩
    · exact aux hx ha
    obtain ⟨s, hs⟩ := hx
    have hn := ih (X := fiber answer X C s) ⟨s, hs, fun _ _ ↦ rfl⟩ (hw s hs)
    linarith [show 0 ≤ (C.card : ℝ) * c by positivity]

/-- Every strict improvement needs a full sequence of remaining levels, even
with spare time, idling, or parallel purchases. -/
theorem required (hc : 0 < c) (hd : 0 ≤ d) (hi : i ≤ k) (hb : b ≤ k + 1)
    (p : Path k) (hx : cone i p ⊆ X) (h : Timed c d r b X L) (hl : L < 1) :
    k < i + r ∧ ((k : ℝ) + 1) * (c + d) ≤ L + i * (c + d) := by
  have no {Y : Set (World k)} {j : ℕ} {l : ℝ} {v : Path k}
      (hj : j ≤ k) (hy : cone j v ⊆ Y) (ha : stop Y l) (hz : l < 1) : False := by
    have he := (necessary hc hj (Nat.zero_le (k + 1)) v hy
      (show Can answer stop c 0 0 Y l from ha) hz).1
    omega
  induction r generalizing i b p X L with
  | zero => exact (no hi hx h hl).elim
  | succ r ih =>
    rw [Timed] at h
    rcases h with ha | ⟨C, he, hw⟩
    · exact (no hi hx ha hl).elim
    have hs : (p, false) ∈ X := hx (fun _ _ ↦ rfl)
    rcases C.eq_empty_or_nonempty with hC | hC
    · subst C
      have hh : cone i p ⊆ fiber answer X ∅ (p, false) :=
        fun _ hv ↦ ⟨hx hv, by simp⟩
      have ht := hw _ hs
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, tsub_zero] at ht
      obtain ⟨hr, hz⟩ := ih hi hb p hh ht (by linarith)
      exact ⟨by omega, by linarith⟩
    have h1 : c ≤ C.card * c := by
      simpa using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ C.card by exact_mod_cast Finset.card_pos.mpr hC) hc.le
    rcases hi.eq_or_lt with heq | hlt
    · subst i
      have ht := nonneg hc hd (X := fiber answer X C (p, false))
        ⟨(p, false), hs, fun _ _ ↦ rfl⟩ (hw _ hs)
      exact ⟨by omega, by linarith⟩
    obtain ⟨u, hu, hf⟩ := escape i hlt p C (he.trans hb)
    have hh : cone (i + 1) u ⊆ fiber answer X C (u, false) :=
      fun _ hv ↦ ⟨hx (hf hv).1, (hf hv).2⟩
    obtain ⟨hr, hz⟩ := ih (by omega) (by omega) u hh (hw _ (hx hu)) (by linarith)
    push_cast at hz
    exact ⟨by omega, by linarith⟩

/-- Transfer a policy that finishes in n batches, reserving only n periods of
delay even if the deadline allows longer. -/
theorem schedule (hd : 0 ≤ d) (hr : n ≤ r) (h : Can answer stop c n b X L)
    (hz : L + n * d ≤ z) : Timed c d r b X z := by
  have aux {Y : Set (World k)} {l y : ℝ} {t a : ℕ} (ha : stop Y l) (he : l ≤ y) :
      Timed c d t a Y y := by
    obtain ⟨p, hp⟩ := ha
    have ho : stop Y y := ⟨p, fun s hs I ↦ (hp s hs I).trans he⟩
    cases t with
    | zero => exact ho
    | succ t => rw [Timed]; exact Or.inl ho
  induction n generalizing r b X L z with
  | zero => exact aux h (by simpa using hz)
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Can] at h
      rcases h with ha | ⟨C, _, he, hw⟩
      · exact aux ha ((le_add_of_nonneg_right (by positivity)).trans hz)
      rw [Timed]
      refine Or.inr ⟨C, he, fun s hs ↦ ih (by omega) (hw s hs) ?_⟩
      push_cast at hz
      linarith

open AdaptivityGap.Market FactorPremia

private theorem immediate (k r : ℕ) (c d : ℝ) : Feasible k r c d 1 := by
  have hs : stop (Set.univ : Set (World k)) 1 := by
    refine ⟨fun _ _ ↦ 0, ?_⟩
    intro s _ I
    rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)]
    by_cases hi : 0 ∈ I <;> simp [error, mean, hi, ite_pow]
  unfold Feasible
  cases r with
  | zero => exact hs
  | succ r => rw [Timed]; exact Or.inl hs

/-- Deadline-adjusted optimum. Report and time charges are incurred only if
the investor chooses to research. -/
noncomputable def loss (k r : ℕ) (c d : ℝ) :=
  if k < r then min 1 (((k : ℝ) + 1) * (c + d)) else 1

/-- Act immediately or start now and follow the address for k+1 periods.
No other timing or batching arrangement improves on these alternatives. -/
theorem timing (k r : ℕ) (hc : 0 < c) (hd : 0 ≤ d) :
    IsLeast {L | Feasible k r c d L} (loss k r c d) := by
  let p : Path k := fun _ ↦ 0
  constructor
  · unfold loss
    split
    · rename_i hr
      rcases le_total 1 (((k : ℝ) + 1) * (c + d)) with he | he
      · rw [min_eq_left he]
        exact immediate _ _ _ _
      rw [min_eq_right he]
      have h := follow (d := 0) (r := k) (c := c) p (X := Set.univ)
        (fun _ _ _ hj ↦ by omega) (by omega) le_rfl
      apply schedule hd (Nat.succ_le_of_lt hr) h
      push_cast
      linarith
    · exact immediate _ _ _ _
  · intro L h
    by_cases hl : L < 1
    · obtain ⟨hr, hz⟩ := required hc hd (Nat.zero_le k) le_rfl p (Set.subset_univ _)
        (show Timed c d r (k + 1) Set.univ L from h) hl
      unfold loss
      simp only [show k < r by omega, ↓reduceIte]
      exact (min_le_right _ _).trans (by simpa using hz)
    · unfold loss
      split
      · exact (min_le_left _ _).trans (le_of_not_gt hl)
      · exact le_of_not_gt hl

/-- Exact test for a strict gain from researching rather than acting immediately. -/
theorem start_iff (k r : ℕ) (hc : 0 < c) (hd : 0 ≤ d) :
    (∃ L < 1, Feasible k r c d L) ↔ k < r ∧ ((k : ℝ) + 1) * (c + d) < 1 := by
  have ht := timing k r hc hd
  have he : (∃ L < 1, Feasible k r c d L) ↔ loss k r c d < 1 :=
    ⟨fun ⟨_, hl, hf⟩ ↦ lt_of_le_of_lt (ht.2 hf) hl, fun hl ↦ ⟨_, hl, ht.1⟩⟩
  rw [he, loss]
  split <;> simp_all only [min_lt_iff, lt_self_iff_false, false_or, true_and, false_and]

/-- Saving after optimizing on each side, including a possible deadline change. -/
noncomputable def premium (k r t : ℕ) (c d e : ℝ) := loss k r c d - loss k t c e

/-- The largest upfront fee that a new policy can cover against every old guarantee.
This compares attained policies even when speed changes the decision to participate. -/
theorem willingness (k r t : ℕ) (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    IsGreatest {f : ℝ | ∃ L, Feasible k t c e L ∧
      ∀ z, Feasible k r c d z → L + f ≤ z} (premium k r t c d e) := by
  have old := timing k r hc hd
  have new := timing k t hc he
  unfold premium
  constructor
  · exact ⟨_, new.1, fun z hz ↦ by linarith [old.2 hz]⟩
  · rintro f ⟨L, hL, hf⟩
    linarith [hf _ old.1, new.2 hL]

/-- At a common sufficient deadline willingness to pay is capped by the surplus
that fast research can deliver over immediate action. -/
theorem premium_eq (hr : k < r) (he : e ≤ d) (c : ℝ) :
    premium k r r c d e =
      min (((k : ℝ) + 1) * (d - e)) (max 0 (1 - ((k : ℝ) + 1) * (c + e))) := by
  have hn := mul_nonneg (show (0:ℝ) ≤ k + 1 by positivity) (sub_nonneg.mpr he)
  simp only [premium, loss, hr, ↓reduceIte, min_def, max_def]
  split_ifs <;> linarith

/-- Crossing the deadline unlocks exactly the fast program's positive surplus. -/
theorem deadline_premium {t : ℕ} (hr : r ≤ k) (ht : k < t) (c d e : ℝ) :
    premium k r t c d e = max 0 (1 - ((k : ℝ) + 1) * (c + e)) := by
  simp only [premium, loss, not_lt.mpr hr, ht, ↓reduceIte, min_def, max_def]
  split_ifs <;> linarith

/-- Candidate reduction in delay cost when acceleration x costs a x² upfront. -/
noncomputable def reduction (k : ℕ) (d a : ℝ) :=
  min d (((k : ℝ) + 1) / (2 * a))

/-- Total cost of completing research with the chosen acceleration. -/
noncomputable def complete (k : ℕ) (c d a x : ℝ) :=
  ((k : ℝ) + 1) * (c + (d - x)) + a * x ^ 2

variable {a x : ℝ}

/-- Deviating from the capped interior solution costs at least the quadratic
distance penalty, with equality at an interior optimum. -/
theorem deviation (k : ℕ) (ha : 0 < a) (hx : x ≤ d) (c : ℝ) :
    complete k c d a (reduction k d a) + a * (x - reduction k d a) ^ 2 ≤
      complete k c d a x := by
  have hp : 0 < 2 * a := by positivity
  unfold complete reduction
  rcases le_total d (((k : ℝ) + 1) / (2 * a)) with h | h
  · rw [min_eq_left h]
    linarith [mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ hp).mp h)) (sub_nonneg.mpr hx)]
  · rw [min_eq_right h]
    have he := div_mul_cancel₀ ((k : ℝ) + 1) hp.ne'
    linarith [congrArg (fun y : ℝ ↦ y * (x - (((k : ℝ) + 1) / (2 * a)))) he]

/-- Buy the capped reduction only if completing the program covers its full cost.
At the tie this rule selects immediate action. -/
noncomputable def buy (k r : ℕ) (c d a : ℝ) :=
  if k < r ∧ complete k c d a (reduction k d a) < 1 then reduction k d a else 0

/-- Joint optimal speed and timing. The selected speed has an attaining research
policy and beats or ties every feasible speed and policy, net of acceleration fees. -/
theorem optimal_speed (k r : ℕ) (hc : 0 < c) (hd : 0 ≤ d) (ha : 0 < a) :
    let y := buy k r c d a
    y ∈ Set.Icc 0 d ∧ ∃ L, Feasible k r c (d - y) L ∧
      ∀ x ∈ Set.Icc 0 d, ∀ z, Feasible k r c (d - x) z →
        L + a * y ^ 2 ≤ z + a * x ^ 2 := by
  intro y
  have hy : y ∈ Set.Icc 0 d := by
    unfold y buy
    split
    · exact ⟨le_min hd (by positivity), min_le_left _ _⟩
    · exact ⟨le_rfl, hd⟩
  refine ⟨hy, _, (timing k r hc (sub_nonneg.mpr hy.2)).1, ?_⟩
  rintro x ⟨_, hx⟩ z hz
  have ht := (timing k r hc (sub_nonneg.mpr hx)).2 hz
  have hn := mul_nonneg ha.le (sq_nonneg x)
  have hv := (le_add_of_nonneg_right
    (mul_nonneg ha.le (sq_nonneg (x - reduction k d a)))).trans (deviation k ha hx c)
  by_cases hr : k < r
  · have lb : min 1 (complete k c d a (reduction k d a)) ≤ z + a * x ^ 2 := by
      simp only [loss, hr, ↓reduceIte, min_le_iff] at ht
      rcases ht with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (hv.trans (add_le_add_left h _))
    refine le_trans ?_ lb
    simp only [loss, y, buy, hr, true_and, ↓reduceIte]
    split
    · rename_i he
      rw [min_eq_right he.le]
      exact add_le_add_left (min_le_right _ _) _
    · rename_i he
      rw [min_eq_left (le_of_not_gt he)]
      simp
  · simp only [loss, y, buy, hr, false_and, ↓reduceIte] at ht ⊢
    linarith

end MathEconLibExamples.ResearchSpeed
