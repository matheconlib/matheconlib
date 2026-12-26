/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.Basic

/-!
# Local availability of three-alternative profiles

`TripleRich D` asks only for comparisons on three distinct alternatives. The first pair
may contain ties if its pattern is already observable in the domain. The third alternative
must be strictly ranked relative to both. Every strict pattern is required.

This condition isolates the profile constructions used in the decisive-coalition proof.
The strict domain uses linear extensions. The complete domain can realize scores directly.
No preference comparison involving a fourth alternative is prescribed.
-/

@[expose] public section

namespace MathEconLib.SocialChoice
open MathEconLib.Preferences

variable {N X : Type*} {D : Set (Profile N fun _ => X)}

/-- Each voter compares the two alternatives exactly as they compare their two scores. -/
def RanksPair (P : Profile N fun _ => X) (x y : X) (u v : N → ℕ) : Prop :=
  ∀ i, (x ≼[P i] y ↔ u i ≤ v i) ∧ (y ≼[P i] x ↔ v i ≤ u i)

/-- Local richness for strict triples, also allowing an admissible pattern of ties on
the first pair. The scores only encode comparisons, with larger scores preferred. -/
class TripleRich (D : Set (Profile N fun _ => X)) : Prop where
  /-- Realize three scores per voter while leaving all other comparisons free. -/
  realize : ∀ {x y z : X}, x ≠ y → x ≠ z → y ≠ z → ∀ u v w : N → ℕ,
    ((∀ i, u i ≠ v i) ∨ ∃ P ∈ D, RanksPair P x y u v) →
    (∀ i, u i ≠ w i) → (∀ i, w i ≠ v i) →
    ∃ P ∈ D, RanksPair P x y u v ∧ RanksPair P x z u w ∧ RanksPair P z y w v

variable {P : Profile N fun _ => X} {x y : X} {u v : N → ℕ}

/-- Strict rankings can be read directly from a realized pair. -/
theorem RanksPair.lt_iff (h : RanksPair P x y u v) (i : N) :
    x ≺[P i] y ↔ u i < v i :=
  (and_congr (h i).1 (not_congr (h i).2)).trans (lt_iff_le_not_ge).symm

/-- Reversing the pair reverses its scores. -/
theorem RanksPair.flip (h : RanksPair P x y u v) : RanksPair P y x v u :=
  fun i => (h i).symm

open Classical in
/-- Two low scores encode a tie. Otherwise the higher score identifies the preferred option. -/
theorem ranksPair_of_comparisons (P : Profile N fun _ => X) (x y : X) :
    RanksPair P x y (fun i => if x ≼[P i] y then 1 else 3)
      (fun i => if y ≼[P i] x then 1 else 3) := by
  intro i
  rcases (P i).total x y with h | h
  · by_cases h' : y ≼[P i] x <;> simp [h, h']
  · by_cases h' : x ≼[P i] y <;> simp [h, h']

/-- Three named alternatives provide a spare one for every pair. -/
theorem exists_third_of_ne {a b c : X} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y : X) : ∃ z, x ≠ z ∧ y ≠ z := by
  by_cases ha : x ≠ a ∧ y ≠ a
  · exact ⟨a, ha⟩
  by_cases hb : x ≠ b ∧ y ≠ b
  · exact ⟨b, hb⟩
  exact ⟨c, by grind⟩

/-- A property of ordered pairs propagates to every distinct pair if a third
alternative can replace either endpoint. This argument uses no voting axioms. -/
theorem of_pair_expansion {R : X → X → Prop}
    (third : ∀ u v : X, ∃ w, u ≠ w ∧ v ≠ w)
    (right : ∀ {x y z}, x ≠ y → x ≠ z → y ≠ z → R x y → R x z)
    (left : ∀ {x y z}, x ≠ y → x ≠ z → y ≠ z → R x y → R z y)
    {x y : X} (hxy : x ≠ y) (h : R x y) {a b : X} (hab : a ≠ b) : R a b := by
  have step (w : X) (hw : x ≠ w) : R x w := by
    by_cases hyw : y = w
    · exact hyw ▸ h
    exact right hxy hw hyw h
  by_cases hax : a = x
  · subst a
    exact step b hab
  by_cases hbx : b = x
  · subst b
    obtain ⟨z, haz, hxz⟩ := third a x
    exact right haz hab hxz.symm (left hxz (Ne.symm hax) haz.symm (step z hxz))
  exact left (Ne.symm hbx) (Ne.symm hax) hab.symm (step b (Ne.symm hbx))

private theorem scores {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (u v w : N → ℕ) : ∃ r : N → X → ℕ,
      (∀ i, r i x = u i) ∧ (∀ i, r i y = v i) ∧ (∀ i, r i z = w i) := by
  classical
  exact ⟨fun i a => if a = x then u i else if a = y then v i else w i,
    by simp, by simp [hxy.symm], by simp [hxz.symm, hyz.symm]⟩

instance tripleRich_univ : TripleRich (Set.univ : Set (Profile N fun _ => X)) where
  realize hxy hxz hyz u v w _ _ _ := by
    obtain ⟨r, hx, hy, hz⟩ := scores hxy hxz hyz u v w
    refine ⟨Profile.ofUtility r, Set.mem_univ _, ?_, ?_, ?_⟩ <;>
      intro i <;> simp [hx, hy, hz]

private theorem ranks_of_refinement {r : N → X → ℕ}
    (refines : ∀ i a b, r i b < r i a → b ≺[P i] a)
    (hx : ∀ i, r i x = u i) (hy : ∀ i, r i y = v i)
    (hne : ∀ i, u i ≠ v i) : RanksPair P x y u v := by
  intro i
  rcases lt_or_gt_of_ne (hne i) with h | h
  · have hlt := refines i y x (by rwa [hx, hy])
    exact ⟨iff_of_true hlt.1 h.le, iff_of_false hlt.2 h.not_ge⟩
  · have hlt := refines i x y (by rwa [hx, hy])
    exact ⟨iff_of_false hlt.2 h.not_ge, iff_of_true hlt.1 h.le⟩

instance tripleRich_linearProfiles : TripleRich (linearProfiles N X) where
  realize {x y z} hxy hxz hyz u v w h huv hwv := by
    have hne : ∀ i, u i ≠ v i := by
      rcases h with h | ⟨P, hP, hp⟩
      · exact h
      intro i he
      exact hxy ((hP i).antisymm x y ((hp i).1.mpr he.le) ((hp i).2.mpr he.ge))
    obtain ⟨r, hx, hy, hz⟩ := scores hxy hxz hyz u v w
    obtain ⟨P, hP, hr⟩ := exists_mem_linearProfiles_lt_of_lt r
    exact ⟨P, hP, ranks_of_refinement hr hx hy hne,
      ranks_of_refinement hr hx hz huv, ranks_of_refinement hr hz hy hwv⟩

end MathEconLib.SocialChoice
