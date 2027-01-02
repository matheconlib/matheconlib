/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.Choice.Conditions

/-!
# Withdrawal tests for choice functions

For a path-independent rule, one-element extensions detect the largest menu
giving a specified choice. Withdrawing a chosen alternative preserves this
property in the new choice class. Separately, for substitutable choice satisfying
the law of aggregate demand, one can test whether withdrawing a chosen applicant
brings in a replacement by inspecting self-chosen subrosters.

Only the applicant pool in the last test must be finite, not the ambient type.
No market, reporting rule or assumption of strict preferences is needed.
-/

public section

namespace MathEconLib.Choice.ChoiceFunction

variable {α : Type*} {C : ChoiceFunction α} {M : Set α}

/-- A one-point test for being the largest menu in a choice fibre. -/
theorem PathIndependent.greatest_menu_iff_insert (h : C.PathIndependent) :
    (∀ S, C S = C M → S ⊆ M) ↔
    ∀ y, C (insert y M) = C M → y ∈ M := by
  constructor
  · exact fun a y e ↦ a _ e (Set.mem_insert _ _)
  · intro a S same y hy
    have u := h.union_congr_left same M
    rw [Set.union_self] at u
    have sub : C (S ∪ M) ⊆ insert y M := by
      rw [u]
      exact (C.choose_subset M).trans (Set.subset_insert _ _)
    have incl : insert y M ⊆ S ∪ M := Set.insert_subset (Or.inl hy) Set.subset_union_right
    exact a y ((h.consistent sub incl).trans u)

/-- Deleting a selected alternative preserves maximality in the new fibre. -/
theorem PathIndependent.greatest_menu_sdiff_singleton (h : C.PathIndependent)
    (maxM : ∀ S, C S = C M → S ⊆ M) {x : α} (hx : x ∈ C M) :
    ∀ S, C S = C (M \ {x}) → S ⊆ M \ {x} := by
  intro S same
  have g := h.union_congr_left same M
  rw [Set.union_eq_self_of_subset_left Set.sdiff_subset] at g
  have sm : S ⊆ M := Set.subset_union_left.trans (maxM _ g)
  intro y hy
  refine ⟨sm hy, ?_⟩
  intro eq
  change y = x at eq
  subst y
  have a := h.substitutable.mem_of_subset sm hx hy
  rw [same] at a
  exact (C.choose_subset _ a).2 rfl

/-- Across two largest menus, withdrawal rosters identify the residual menus. -/
theorem PathIndependent.withdrawal_eq_iff (h : C.PathIndependent) {N : Set α}
    (maxM : ∀ S, C S = C M → S ⊆ M) (maxN : ∀ S, C S = C N → S ⊆ N)
    {x y : α} (hx : x ∈ C M) (hy : y ∈ C N) :
    C (M \ {x}) = C (N \ {y}) ↔ M \ {x} = N \ {y} := by
  exact ⟨fun e ↦ Set.Subset.antisymm (h.greatest_menu_sdiff_singleton maxN hy _ e)
    (h.greatest_menu_sdiff_singleton maxM hx _ e.symm), congrArg C⟩

variable {D : Set α} {x : α}

/-- Removing x brings nobody new into the roster iff every equally large
self-chosen subroster of the applicant pool needs x. No finite ambient type. -/
theorem Substitutable.withdrawal_subset_iff (hs : C.Substitutable) (hl : C.SizeMonotone)
    (hd : D.Finite) (hx : x ∈ C D) :
    C (D \ {x}) ⊆ C D ↔
      ∀ T ⊆ D, C T = T → (C D).ncard ≤ T.ncard → x ∈ T := by
  constructor
  · intro h T ht fixed big
    by_contra hnot
    have sub : T ⊆ D \ {x} :=
      fun y hy ↦ ⟨ht hy, fun he ↦ hnot ((Set.mem_singleton_iff.mp he) ▸ hy)⟩
    have le := hl.ncard_le_of_finite (hd.subset Set.sdiff_subset) sub
    rw [fixed] at le
    have eq := Set.eq_of_subset_of_ncard_le h (big.trans le) (hd.subset (C.choose_subset D))
    have mem : x ∈ C (D \ {x}) := eq.symm ▸ hx
    exact (C.choose_subset _ mem).2 rfl
  · intro h
    have sub : C D \ {x} ⊆ C (D \ {x}) :=
      fun _ hy ↦ hs.mem_of_subset Set.sdiff_subset hy.1 ⟨C.choose_subset _ hy.1, hy.2⟩
    have small : (C (D \ {x})).ncard < (C D).ncard := by
      by_contra! large
      have mem := h _ ((C.choose_subset _).trans Set.sdiff_subset) (hs.idempotent _) large
      exact (C.choose_subset _ mem).2 rfl
    have fin' := hd.subset ((C.choose_subset (D \ {x})).trans Set.sdiff_subset)
    have count := Set.ncard_sdiff_singleton_of_mem hx
    have eq := Set.eq_of_subset_of_ncard_le sub (by omega) fin'
    exact eq ▸ Set.sdiff_subset

end MathEconLib.Choice.ChoiceFunction
