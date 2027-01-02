/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Matching.Classical.Roommates
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic

/-!
# A sharp boundary for symmetric roommate priorities

Path example suggested by Svyable on PR #1972. Each agent prefers right, then left,
then being single, then all remaining agents in increasing order of label.
Both phases are stable on the ray; the last vertex fixes the phase on each prefix.
-/

@[expose] public section

namespace MathEconLibTest.Matching.RoommatesPath

open MathEconLib.Matching

/-- Position in the agent's ranking, with smaller numbers preferred. -/
def pos (a b : ℕ) : ℕ :=
  if b = a + 1 then 0 else if b + 1 = a then 1 else if b = a then 2 else b + 3

theorem pos_injective (a : ℕ) : Function.Injective (pos a) := by
  intro b c h
  unfold pos at h
  split_ifs at h <;> omega

variable {A : Type*} (v : A → ℕ) (hv : Function.Injective v)

/-- Restrict the same strict preferences along any injection into the ray. -/
def path (v : A → ℕ) (hv : Function.Injective v) : RoommatesMarket A where
  pref a := LinearOrder.lift' (fun b ↦ OrderDual.toDual (pos (v a) (v b)))
    (fun _ _ h ↦ hv (pos_injective (v a) h))

theorem acceptable (a b : A) :
    (path v hv).Acceptable a b ↔ v b = v a + 1 ∨ v b + 1 = v a := by
  change pos (v a) (v b) < pos (v a) (v a) ↔ _
  unfold pos
  split_ifs <;> omega

private theorem better {a b c : A} (hb : (path v hv).Acceptable a b)
    (hc : (path v hv).Acceptable a c) (h : (path v hv).lt a b c) :
    v b + 1 = v a ∧ v c = v a + 1 := by
  rw [acceptable] at hb hc
  change pos (v a) (v c) < pos (v a) (v b) at h
  unfold pos at h
  split_ifs at h <;> omega

/-- Phase zero starts with 0 paired to 1; phase one leaves 0 single. -/
def mate (t n : ℕ) : ℕ := if n % 2 = t then n + 1 else n - 1

theorem twice (t n : ℕ) (ht : t < 2) : mate t (mate t n) = n := by
  unfold mate
  split_ifs <;> omega

private theorem wants_right {t a b : ℕ} (h : pos a b < pos a (mate t a)) :
    b = a + 1 := by
  unfold mate pos at h
  split_ifs at h <;> omega

private theorem stable (t : ℕ) (μ : RoommatesMatching A)
    (hm : ∀ a, v (μ a) = mate t (v a)) : (path v hv).IsStableMatching μ := by
  constructor
  · intro a
    change pos (v a) (v (μ a)) ≤ pos (v a) (v a)
    rw [hm]
    unfold mate pos
    split_ifs <;> omega
  · rintro a b ⟨_, hab, hba⟩
    change pos (v a) (v b) < pos (v a) (v (μ a)) at hab
    change pos (v b) (v a) < pos (v b) (v (μ b)) at hba
    rw [hm] at hab hba
    have ha := wants_right hab
    have hb := wants_right hba
    omega

/-- The infinite path. -/
def ray : RoommatesMarket ℕ := path id Function.injective_id

/-- The two stable matchings disagree even at zero. -/
theorem two_phases :
    ∃ μ ν, ray.IsStableMatching μ ∧ ray.IsStableMatching ν ∧ μ 0 = 1 ∧ ν 0 = 0 := by
  let m (t : ℕ) (ht : t < 2) : RoommatesMatching ℕ := ⟨mate t, fun n ↦ twice t n ht⟩
  exact ⟨m 0 (by decide), m 1 (by decide), stable id Function.injective_id 0 _ (fun _ ↦ rfl),
    stable id Function.injective_id 1 _ (fun _ ↦ rfl), rfl, rfl⟩

/-- The edge {n,n + 1} has priority 1/(n + 1). -/
def priority (a b : ℕ) : ℚ := 1 / ((min a b : ℕ) + 1 : ℚ)

theorem bounded (a b : ℕ) : 0 < priority a b ∧ priority a b ≤ 1 := by
  have h : (1 : ℚ) ≤ (min a b : ℕ) + (1 : ℚ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact ⟨one_div_pos.mpr (lt_of_lt_of_le zero_lt_one h),
    (one_div_le_one_div_of_le zero_lt_one h).trans_eq (div_one _)⟩

theorem symmetric (a b : ℕ) : priority a b = priority b a := by
  unfold priority
  rw [min_comm]

theorem respects {a b c : ℕ} (hb : ray.Acceptable a b)
    (hc : ray.Acceptable a c) (h : ray.lt a b c) : priority a c < priority a b := by
  have e : b + 1 = a ∧ c = a + 1 := better id Function.injective_id hb hc h
  exact one_div_lt_one_div_of_lt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (add_lt_add_left (Nat.cast_lt.mpr (by omega : min a b < min a c)) _)

theorem not_unique : ¬∃! μ, ray.IsStableMatching μ := by
  obtain ⟨μ, ν, hm, hn, h, k⟩ := two_phases
  intro u
  rw [u.unique hm hn, k] at h
  contradiction

/-- There is no least priority even among the actual edges. -/
theorem descending (n : ℕ) : priority (n + 1) (n + 2) < priority n (n + 1) := by
  rw [symmetric n]
  apply respects
  · exact (acceptable id Function.injective_id _ _).mpr (Or.inr rfl)
  · exact (acceptable id Function.injective_id _ _).mpr (Or.inl rfl)
  · change pos (n + 1) (n + 2) < pos (n + 1) n
    unfold pos
    split_ifs <;> omega

/-- Well-foundedness fails on the edge priorities, not just on the ambient rationals. -/
theorem not_wellFounded :
    ¬ WellFounded (fun i j : ℕ ↦ priority i (i + 1) < priority j (j + 1)) := by
  intro h
  suffices ∀ n : ℕ, False from this 0
  intro n
  exact h.induction n (C := fun _ ↦ False) fun k ih ↦ ih (k + 1) (descending k)

/-- Restriction to vertices 0 through N. -/
def initialSegment (N : ℕ) : RoommatesMarket (Fin (N + 1)) := path Fin.val Fin.val_injective

/-- Pair greedily from the right endpoint. -/
def greedy (N : ℕ) : RoommatesMatching (Fin (N + 1)) where
  toFun i := ⟨mate ((N + 1) % 2) i.val, by unfold mate; split <;> omega⟩
  involutive i := Fin.ext (twice _ _ (Nat.mod_lt _ (by decide)))

theorem unique_prefix (N : ℕ) (μ : RoommatesMatching (Fin (N + 1))) :
    (initialSegment N).IsStableMatching μ ↔ μ = greedy N := by
  have s : (initialSegment N).IsStableMatching (greedy N) :=
    stable Fin.val Fin.val_injective ((N + 1) % 2) _ (fun _ ↦ rfl)
  have u := (initialSegment N).existsUnique_stableMatching_of_symmetric_priority
    (fun a b ↦ N - min a.val b.val) (fun _ _ _ _ ↦ by rw [min_comm]) (by
      intro a b c hb _ hc _ h
      have e := better Fin.val Fin.val_injective hb hc h
      omega)
  exact ⟨fun h ↦ u.unique h s, fun e ↦ e.symm ▸ s⟩

/-- The unique outcomes alternate at agent zero as the number of vertices grows. -/
theorem alternates (N : ℕ) : ((greedy N) 0).val = N % 2 := by
  change mate ((N + 1) % 2) 0 = _
  unfold mate
  split <;> omega

/-- No sequence of stable prefix matchings is eventually constant at zero. -/
theorem no_pointwise_limit (μ : ∀ N, RoommatesMatching (Fin (N + 1)))
    (h : ∀ N, (initialSegment N).IsStableMatching (μ N)) :
    ¬ ∃ k b : ℕ, ∀ N ≥ k, (μ N 0).val = b := by
  rintro ⟨k, b, hb⟩
  have hk := hb k le_rfl
  have hl := hb (k + 1) (Nat.le_succ k)
  rw [(unique_prefix _ _).mp (h k), alternates] at hk
  rw [(unique_prefix _ _).mp (h (k + 1)), alternates] at hl
  omega

end MathEconLibTest.Matching.RoommatesPath
