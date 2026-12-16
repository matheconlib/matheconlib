/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.RomanoShaikh.StepDown
public import Mathlib.Data.Set.Card

/-! # Deleting updates and finite stopping

Nonempty-set monotonicity suffices. No restriction is imposed on the critical
value of the empty set: deleting updates remain empty even when ordinary updates
would regrow. Their intersections nevertheless agree.
-/

@[expose] public section
namespace MathEconLib.Statistics.RomanoShaikh

variable {Ω Θ V : Type*} [LinearOrder V]

/-- Monotonicity only for comparisons whose smaller set is nonempty. -/
def NonemptyMonotone (c : Set Θ → V) : Prop :=
  ∀ A B, A.Nonempty → A ⊆ B → c A ≤ c B

/-- Retain only previously accepted parameters. -/
def survivors (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω) : ℕ → Set Θ
  | 0 => Set.univ
  | n + 1 => survivors T c ω n ∩ {θ | T ω θ ≤ c ω (survivors T c ω n)}

theorem survivors_nested (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω) (n : ℕ) :
    survivors T c ω (n + 1) ⊆ survivors T c ω n := Set.inter_subset_left

theorem survivors_antitone (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω) :
    Antitone (survivors T c ω) := antitone_nat_of_succ_le (survivors_nested T c ω)

/-- With nonempty current survivors, the new threshold cannot admit a point
previously deleted. -/
theorem threshold_subset_survivors (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω)
    (hmono : NonemptyMonotone (c ω)) :
    ∀ n, (survivors T c ω n).Nonempty →
      {θ | T ω θ ≤ c ω (survivors T c ω n)} ⊆ survivors T c ω n := by
  intro n
  induction n with
  | zero => intro _; exact Set.subset_univ _
  | succ n ih =>
    intro hn θ hθ
    have hprev : (survivors T c ω n).Nonempty := hn.mono (survivors_nested T c ω n)
    have hpass : T ω θ ≤ c ω (survivors T c ω n) :=
      hθ.trans (hmono _ _ hn (survivors_nested T c ω n))
    exact ⟨ih hprev hpass, hpass⟩

theorem survivors_update_eq_of_nonempty (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (ω : Ω) (hmono : NonemptyMonotone (c ω)) (n : ℕ)
    (hn : (survivors T c ω n).Nonempty) :
    survivors T c ω (n + 1) = {θ | T ω θ ≤ c ω (survivors T c ω n)} :=
  Set.inter_eq_right.mpr (threshold_subset_survivors T c ω hmono n hn)

/-- The ordinary recurrence agrees up to and including its first empty stage. -/
theorem survivors_eq_stages_of_previous_nonempty (T : Ω → Θ → V)
    (c : Ω → Set Θ → V) (ω : Ω) (hmono : NonemptyMonotone (c ω)) :
    ∀ n, (∀ k < n, (survivors T c ω k).Nonempty) →
      survivors T c ω n = stages T c (fun _ => Set.univ) ω n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [survivors_update_eq_of_nonempty T c ω hmono n (h n (Nat.lt_succ_self n))]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    rfl

/-- Intersection equivalence does not require an empty-set critical-value convention. -/
theorem finalRegion_eq_iInter_survivors (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (ω : Ω) (hmono : NonemptyMonotone (c ω)) :
    finalRegion T c (fun _ => Set.univ) ω = ⋂ n, survivors T c ω n := by
  apply Set.ext
  intro θ
  constructor
  · intro h
    apply Set.mem_iInter.mpr
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rw [survivors_eq_stages_of_previous_nonempty T c ω hmono n
        (fun k hk => ⟨θ, ih k hk⟩)]
      exact Set.mem_iInter.mp h n
  · intro h
    apply Set.mem_iInter.mpr
    intro n
    rw [← survivors_eq_stages_of_previous_nonempty T c ω hmono n
      (fun k _ => ⟨θ, Set.mem_iInter.mp h k⟩)]
    exact Set.mem_iInter.mp h n

/-- Equality of consecutive deleting updates is equivalent to accepting every
remaining parameter, including the vacuous empty-set case. -/
theorem survivors_stop_iff (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω) (n : ℕ) :
    survivors T c ω (n + 1) = survivors T c ω n ↔
      ∀ θ ∈ survivors T c ω n, T ω θ ≤ c ω (survivors T c ω n) := by
  constructor
  · intro h θ hθ
    exact (show θ ∈ survivors T c ω (n + 1) from by rw [h]; exact hθ).2
  · intro h
    exact Set.Subset.antisymm (survivors_nested T c ω n) (fun θ hθ => ⟨hθ, h θ hθ⟩)

theorem survivors_eq_of_stop (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω) (n : ℕ)
    (hstop : survivors T c ω (n + 1) = survivors T c ω n) :
    ∀ k, survivors T c ω (n + k) = survivors T c ω n := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change survivors T c ω (n + k) ∩
      {θ | T ω θ ≤ c ω (survivors T c ω (n + k))} = _
    rw [ih]
    exact hstop

/-- Finite parameter spaces require at most `card Θ` strict deletion steps.
No critical-value monotonicity is needed for this combinatorial bound. -/
theorem survivors_exists_stop_le_card [Fintype Θ]
    (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω) :
    ∃ n ≤ Fintype.card Θ, survivors T c ω (n + 1) = survivors T c ω n := by
  classical
  by_contra h
  have hne : ∀ n ≤ Fintype.card Θ, survivors T c ω (n + 1) ≠ survivors T c ω n := by
    intro n hn heq
    exact h ⟨n, hn, heq⟩
  have hbound : ∀ n ≤ Fintype.card Θ + 1,
      (survivors T c ω n).ncard + n ≤ Fintype.card Θ := by
    intro n
    induction n with
    | zero => intro _; simp [survivors, Nat.card_eq_fintype_card]
    | succ n ih =>
      intro hn
      have hncard : n ≤ Fintype.card Θ := by omega
      have hi := ih (by omega)
      have hlt := Set.ncard_lt_ncard
        (Set.ssubset_iff_subset_ne.mpr ⟨survivors_nested T c ω n, hne n hncard⟩)
      omega
  have := hbound (Fintype.card Θ + 1) le_rfl
  omega

/-- The reported region at a deleting fixed point equals the full intersection. -/
theorem finalRegion_eq_survivors_of_stop (T : Ω → Θ → V) (c : Ω → Set Θ → V)
    (ω : Ω) (hmono : NonemptyMonotone (c ω)) (n : ℕ)
    (hstop : survivors T c ω (n + 1) = survivors T c ω n) :
    finalRegion T c (fun _ => Set.univ) ω = survivors T c ω n := by
  rw [finalRegion_eq_iInter_survivors T c ω hmono]
  apply Set.Subset.antisymm (Set.iInter_subset _ n)
  intro θ hθ
  apply Set.mem_iInter.mpr
  intro k
  by_cases hk : k ≤ n
  · exact survivors_antitone T c ω hk hθ
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hk)
    rw [survivors_eq_of_stop T c ω n hstop j]
    exact hθ

/-- In a finite parameter space, the original algorithm reaches its acceptance
condition within `card Θ` updates, and its reported set is the intersection.
The first deleting fixed point is used, so no empty-set update is performed. -/
theorem exists_algorithm_stop_le_card [Fintype Θ]
    (T : Ω → Θ → V) (c : Ω → Set Θ → V) (ω : Ω)
    (hmono : NonemptyMonotone (c ω)) :
    ∃ n ≤ Fintype.card Θ,
      (∀ θ ∈ stages T c (fun _ => Set.univ) ω n,
        T ω θ ≤ c ω (stages T c (fun _ => Set.univ) ω n)) ∧
      finalRegion T c (fun _ => Set.univ) ω = stages T c (fun _ => Set.univ) ω n := by
  classical
  obtain ⟨m, hm, hstopm⟩ := survivors_exists_stop_le_card T c ω
  have hex : ∃ n, survivors T c ω (n + 1) = survivors T c ω n := ⟨m, hstopm⟩
  let n := Nat.find hex
  have hstop : survivors T c ω (n + 1) = survivors T c ω n := Nat.find_spec hex
  have hn : n ≤ Fintype.card Θ := (Nat.find_min' hex hstopm).trans hm
  have hprior : ∀ k < n, (survivors T c ω k).Nonempty := by
    intro k hk
    by_contra he
    have heq := Set.not_nonempty_iff_eq_empty.mp he
    have hstopk : survivors T c ω (k + 1) = survivors T c ω k := by
      simp only [survivors, heq, Set.empty_inter]
    exact Nat.find_min hex hk hstopk
  have heq := survivors_eq_stages_of_previous_nonempty T c ω hmono n hprior
  refine ⟨n, hn, ?_, ?_⟩
  · rw [← heq]
    exact (survivors_stop_iff T c ω n).mp hstop
  · exact (finalRegion_eq_survivors_of_stop T c ω hmono n hstop).trans heq

end MathEconLib.Statistics.RomanoShaikh
