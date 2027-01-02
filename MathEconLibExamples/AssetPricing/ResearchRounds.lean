/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.AdaptivityGap
import Mathlib.Tactic.Linarith

/-!
# The value of one more research round

A round buys a simultaneous batch. The entire budget can be spent in round one.
After observing the answers the investor may stop or choose the next batch.
The finite example uses prefix queries and the one-factor sign problem of
AdaptivityGap. See Canonne and Gur (2017), *An Adaptivity Hierarchy Theorem for
Property Testing*, for addressing in query complexity. We count batches directly.
-/

@[expose] public section

namespace MathEconLibExamples.ResearchRounds

variable {S J D : Type*} (report : J → S → D) (act : Set S → ℝ → Prop) (c : ℝ)

/-- All states producing the same transcript on the chosen batch. -/
def fiber (X : Set S) (C : Finset J) (s : S) : Set S :=
  {u ∈ X | ∀ j ∈ C, report j u = report j s}

/-- Attainability with r rounds and b purchases left at a common fee c.
The continuation problem depends only on the answer fiber. Repeated purchases
across rounds are allowed and charged again. Stopping is always available. -/
def Can : ℕ → ℕ → Set S → ℝ → Prop
  | 0, _, X, L => act X L
  | r + 1, b, X, L => act X L ∨ ∃ C : Finset J, C.Nonempty ∧ C.card ≤ b ∧
      ∀ s ∈ X, Can r (b - C.card) (fiber report X C s) (L - C.card * c)

open AdaptivityGap.Market FactorInformation FactorPremia ResearchTree

variable {k : ℕ}

/-- One padding coordinate lets the last report use the same format as earlier ones. -/
abbrev Path (k : ℕ) := Fin (k + 1) → Fin (k + 2)

/-- Hidden address and sign. -/
abbrev World (k : ℕ) := Path k × Bool

/-- Query level and proposed address. Only the strict prefix is checked. -/
abbrev Query (k : ℕ) := Fin (k + 1) × Path k

/-- On a match reveal the next symbol. Only the last level reveals the sign. -/
def answer (q : Query k) (s : World k) : Option (Fin (k + 2) × Bool) :=
  if ∀ i < q.1, s.1 i = q.2 i then
    some (s.1 q.1, if q.1.val = k then s.2 else false)
  else none

/-- The address is payoff irrelevant. The hidden bit selects the loading sign. -/
noncomputable def beta (s : World k) := loading (0, fun _ ↦ s.2)

/-- Unit mean on asset zero, no initial information, curvature one half. -/
def stop (X : Set (World k)) (L : ℝ) : Prop :=
  ∃ p, price (mean 1) beta (fun _ ↦ ()) (1/2) X p L

/-- All extensions of the first d symbols, with either sign. -/
def cone (d : ℕ) (p : Path k) : Set (World k) :=
  {s | ∀ i : Fin (k + 1), i.val < d → s.1 i = p i}

private theorem self_mem (d : ℕ) (p : Path k) (b : Bool) : (p, b) ∈ cone d p :=
  fun _ _ ↦ rfl

/-- A batch cannot cover every next symbol. One complete subcone survives. -/
theorem escape (d : ℕ) (hd : d < k) (p : Path k) (C : Finset (Query k))
    (hc : C.card ≤ k + 1) :
    ∃ u : Path k, (u, false) ∈ cone d p ∧
      cone (d + 1) u ⊆ fiber answer (cone d p) C (u, false) := by
  let i : Fin (k + 1) := ⟨d, by omega⟩
  have hm : ∃ a, a ∉ C.image (fun q ↦ q.2 i) := by
    by_contra! h
    have he := Finset.card_le_card (Finset.subset_iff.mpr
      (fun a (_ : a ∈ Finset.univ) ↦ h a))
    rw [Finset.card_univ, Fintype.card_fin] at he
    exact (show k + 1 < k + 2 by omega).not_ge (he.trans (Finset.card_image_le.trans hc))
  obtain ⟨a, ha⟩ := hm
  let u := Function.update p i a
  have hu : (u, false) ∈ cone d p := by
    intro j hj
    have hne : j ≠ i := fun h ↦ (show j.val ≠ d by omega) (congrArg Fin.val h)
    exact Function.update_of_ne hne _ _
  refine ⟨u, hu, ?_⟩
  intro s hs
  refine ⟨fun j hj ↦ (hs j (by omega)).trans (hu j hj), ?_⟩
  intro q hq
  by_cases h : i < q.1
  · have hn : u i ≠ q.2 i := by
      simp only [u, Function.update_self]
      exact fun he ↦ ha (Finset.mem_image.mpr ⟨q, hq, he.symm⟩)
    have h1 : ¬∀ j < q.1, s.1 j = q.2 j :=
      fun he ↦ hn ((hs i (Nat.lt_succ_self d)).symm.trans (he i h))
    have h2 : ¬∀ j < q.1, u j = q.2 j := fun he ↦ hn (he i h)
    simp [answer, h1, h2]
  · have hj : q.1.val ≤ d := Fin.le_def.mp (le_of_not_gt h)
    have he : (∀ j < q.1, s.1 j = q.2 j) ↔ ∀ j < q.1, u j = q.2 j := by
      apply forall_congr'
      intro j
      exact forall_congr' fun hj' ↦ by rw [hs j (by omega)]
    simp [answer, he, hs q.1 (by omega), show q.1.val ≠ k by omega]

variable {c L : ℝ} {X : Set (World k)} {r b d : ℕ}

private theorem collision (p : Path k) (hx : cone d p ⊆ X) (h : stop X L) :
    1 ≤ L := by
  obtain ⟨q, hq⟩ := h
  have hl := hq _ (hx (self_mem d p false)) {0}
  have hr := hq _ (hx (self_mem d p true)) {0}
  rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)] at hl hr
  norm_num [error, beta, loading, mean] at hl hr
  nlinarith [sq_nonneg (q () ())]

private theorem nonneg (hc : 0 < c) (hx : X.Nonempty) (h : Can answer stop c r b X L) :
    0 ≤ L := by
  have aux {Y : Set (World k)} {z : ℝ} (hy : Y.Nonempty) (ho : stop Y z) : 0 ≤ z := by
    obtain ⟨s, hs⟩ := hy
    obtain ⟨p, hp⟩ := ho
    have he := hp s hs ∅
    rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)] at he
    simpa using he
  induction r generalizing X b L with
  | zero => exact aux hx h
  | succ r ih =>
    rw [Can] at h
    rcases h with ho | ⟨C, _, _, he⟩
    · exact aux hx ho
    obtain ⟨s, hs⟩ := hx
    have hn := ih (X := fiber answer X C s) ⟨s, hs, fun _ _ ↦ rfl⟩ (he s hs)
    exact le_trans (by positivity : 0 ≤ (C.card : ℝ) * c) (sub_nonneg.mp hn)

/-- Any guarantee below one needs enough rounds and pays for every remaining level. -/
theorem necessary (hc : 0 < c) (hd : d ≤ k) (hb : b ≤ k + 1) (p : Path k)
    (hx : cone d p ⊆ X) (h : Can answer stop c r b X L) (hl : L < 1) :
    k < d + r ∧ ((k : ℝ) + 1) * c ≤ L + d * c := by
  induction r generalizing d b p X L with
  | zero => exact (hl.not_ge (collision p hx h)).elim
  | succ r ih =>
    rw [Can] at h
    rcases h with ho | ⟨C, hn, he, hw⟩
    · exact (hl.not_ge (collision p hx ho)).elim
    have h1 : c ≤ C.card * c := by
      simpa using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ C.card by exact_mod_cast Finset.card_pos.mpr hn) hc.le
    rcases hd.eq_or_lt with hdk | hdk
    · subst d
      have hs := hx (self_mem k p false)
      have ht := nonneg hc (X := fiber answer X C (p, false))
        ⟨(p, false), hs, fun _ _ ↦ rfl⟩ (hw _ hs)
      exact ⟨by omega, by linarith⟩
    obtain ⟨u, hu, hf⟩ := escape d hdk p C (he.trans hb)
    have hh : cone (d + 1) u ⊆ fiber answer X C (u, false) :=
      fun _ hv ↦ ⟨hx (hf hv).1, (hf hv).2⟩
    obtain ⟨hr, hz⟩ := ih (by omega) (by omega) u hh (hw _ (hx hu)) (by linarith)
    push_cast at hz
    exact ⟨by omega, by linarith⟩

private theorem known (s : World k) (h : ∀ u ∈ X, u.2 = s.2) (hl : 0 ≤ L) :
    stop X L := by
  let q : Unit → Unit → ℝ := fun _ _ ↦ if s.2 then 1 else -1
  refine ⟨q, ?_⟩
  intro u hu I
  rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)]
  have he (i : ℕ) : error (mean 1) (beta u) (q ()) i = 0 := by
    by_cases hi : i = 0 <;> cases hs : s.2 <;>
      simp [q, error, beta, loading, mean, hi, h u hu, hs]
  simpa [he] using hl

/-- One query per round follows the address, then reads the sign. -/
theorem follow (p : Path k) (hx : X ⊆ cone d p) (hr : d + r = k)
    (hl : ((r : ℝ) + 1) * c ≤ L) :
    Can answer stop c (r + 1) (r + 1) X L := by
  suffices ∀ n e : ℕ, e + n = k → ∀ (Y : Set (World k)) (v : Path k) (z : ℝ),
      Y ⊆ cone e v → ((n : ℝ) + 1) * c ≤ z → Can answer stop c (n + 1) (n + 1) Y z from
    this r d hr X p L hx hl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e he Y v z hy hz
    let i : Fin (k + 1) := ⟨e, by omega⟩
    let q : Query k := (i, v)
    rw [Can]
    refine Or.inr ⟨{q}, Finset.singleton_nonempty _, by simp, ?_⟩
    intro s hs
    simp only [Finset.card_singleton, Nat.add_sub_cancel, Nat.cast_one, one_mul]
    have data (u : World k) (hu : u ∈ fiber answer Y {q} s) :
        u.1 i = s.1 i ∧ (if e = k then u.2 else false) = (if e = k then s.2 else false) := by
      have hq := hu.2 q (Finset.mem_singleton_self _)
      have h1 : ∀ j < i, u.1 j = v j := fun j hj ↦ hy hu.1 j hj
      have h2 : ∀ j < i, s.1 j = v j := fun j hj ↦ hy hs j hj
      change answer (i, v) u = answer (i, v) s at hq
      unfold answer at hq
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true h2)] at hq
      exact Prod.mk.inj (Option.some.inj hq)
    cases n with
    | zero =>
      rw [Can]
      apply known s
      · intro u hu
        simpa [show e = k by omega] using (data u hu).2
      · norm_num at hz
        linarith
    | succ n =>
      apply ih n (by omega) (e + 1) (by omega) _ s.1
      · intro u hu j hj
        by_cases hj' : j.val = e
        · have hji : j = i := Fin.ext hj'
          rw [hji]
          exact (data u hu).1
        · exact (hy hu.1 j (by omega)).trans (hy hs j (by omega)).symm
      · push_cast at hz
        linarith

/-- The same budget of k+1 purchases at every round limit. -/
def Achieves (k r : ℕ) (c L : ℝ) := Can (answer (k := k)) stop c r (k + 1) Set.univ L

private theorem abstain (k r : ℕ) (c : ℝ) : Achieves k r c 1 := by
  have hs : stop (Set.univ : Set (World k)) 1 := by
    refine ⟨fun _ _ ↦ 0, ?_⟩
    intro s _ I
    rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)]
    by_cases hi : 0 ∈ I <;> simp [error, mean, hi, ite_pow]
  unfold Achieves
  cases r with
  | zero => exact hs
  | succ r => rw [Can]; exact Or.inl hs

/-- Exact loss at both adjacent round limits, with fees included. -/
theorem hierarchy (k : ℕ) (hc : 0 < c) :
    IsLeast {L | Achieves k k c L} 1 ∧
    IsLeast {L | Achieves k (k + 1) c L} (min 1 (((k : ℝ) + 1) * c)) := by
  let p : Path k := fun _ ↦ 0
  have hx : cone 0 p ⊆ Set.univ := Set.subset_univ _
  refine ⟨⟨abstain k k c, ?_⟩, ?_, ?_⟩
  · intro L h
    by_contra! hl
    have hh := (necessary hc (Nat.zero_le k) le_rfl p hx (show Can _ _ _ k _ _ L from h) hl).1
    omega
  · rcases le_total 1 (((k : ℝ) + 1) * c) with he | he
    · rw [min_eq_left he]
      exact abstain _ _ _
    · rw [min_eq_right he]
      exact follow (d := 0) (r := k) p (fun _ _ _ hj ↦ by omega) (by omega) le_rfl
  · intro L h
    by_cases hl : L < 1
    · have hh := (necessary hc (Nat.zero_le k) le_rfl p hx
        (show Can _ _ _ (k + 1) _ _ L from h) hl).2
      exact (min_le_right _ _).trans (by simpa using hh)
    · exact (min_le_left _ _).trans (le_of_not_gt hl)

/-- No finite factor bounds the loss ratio at any adjacent pair of round limits.
Both buyers face the very same positive fee and the same pathwise purchase cap. -/
theorem unbounded (k : ℕ) (K : ℝ) :
    ∃ c F A : ℝ, 0 < c ∧ IsLeast {L | Achieves k k c L} F ∧
      IsLeast {L | Achieves k (k + 1) c L} A ∧ 0 < A ∧ K < F / A := by
  let c := 1 / (((k : ℝ) + 1) * (|K| + 1))
  have hc : 0 < c := by unfold c; positivity
  have he : ((k : ℝ) + 1) * c = 1 / (|K| + 1) := by unfold c; field_simp
  obtain ⟨hf, ha⟩ := hierarchy k hc
  refine ⟨c, _, _, hc, hf, ha, by positivity, ?_⟩
  rw [he, min_eq_right (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by simp : 1 ≤ |K| + 1) |>.trans (by norm_num)), one_div_one_div]
  linarith [le_abs_self K]

end MathEconLibExamples.ResearchRounds
