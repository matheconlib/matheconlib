/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.Stochastic.Menus
public import MathEconLib.Choice.Maximizers
public import Mathlib.Data.Fintype.List

/-!
# Finite strict rankings and their deterministic menu choices

A complete duplicate-free list ranks alternatives from best to worst.
The chosen alternative maximizes the negative list index on its menu.
-/

@[expose] public section

set_option autoImplicit false

open BigOperators MathEconLib.Probability
namespace MathEconLib.Choice.Stochastic.Ranking
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A ranking represented by a list containing each alternative exactly once. -/
abbrev Order (X : Type*) [Fintype X] [DecidableEq X] :=
  {l : List X // l.Nodup ∧ l.toFinset = Finset.univ}

noncomputable instance : Fintype (Order X) :=
  Fintype.ofInjective (fun r : Order X => (⟨r.val, r.property.1⟩ : {l : List X // l.Nodup}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {l : List X // l.Nodup} => z.val) h))

instance : Nonempty (Order X) :=
  ⟨⟨Finset.univ.toList, Finset.nodup_toList _, Finset.toList_toFinset _⟩⟩

/-- The best alternative is the one with smallest list index. -/
noncomputable def choose (r : Order X) (A : Menus.Menu X) : ↥A.val :=
  let h := Finset.exists_min_image A.val r.val.idxOf A.property
  ⟨h.choose, h.choose_spec.1⟩

lemma choose_spec (r : Order X) (A : Menus.Menu X) (x : X) (hx : x ∈ A.val) :
    r.val.idxOf (choose r A : X) ≤ r.val.idxOf x :=
  (Finset.exists_min_image A.val r.val.idxOf A.property).choose_spec.2 x hx

lemma mem_list (r : Order X) (x : X) : x ∈ r.val := by
  apply List.mem_toFinset.mp
  rw [r.property.2]
  exact Finset.mem_univ x

lemma utility_injective (r : Order X) :
    Function.Injective (fun x => -(r.val.idxOf x : ℤ)) := by
  intro x y h
  have he : r.val.idxOf x = r.val.idxOf y := by
    exact_mod_cast neg_injective h
  exact (List.idxOf_inj (mem_list r x)).mp he

lemma choose_mem_maximizers (r : Order X) (A : Menus.Menu X) :
    (choose r A : X) ∈ MathEconLib.Choice.maximizers
      (MathEconLib.Preferences.Preference.ofUtility (fun x => -(r.val.idxOf x : ℤ)))
      (↑A.val : Set X) := by
  rw [MathEconLib.Choice.mem_maximizers_ofUtility]
  refine ⟨(choose r A).property, fun x hx => ?_⟩
  exact neg_le_neg (Int.ofNat_le.mpr (choose_spec r A x hx))

end MathEconLib.Choice.Stochastic.Ranking
