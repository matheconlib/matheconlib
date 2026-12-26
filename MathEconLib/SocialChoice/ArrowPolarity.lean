/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.ArrowUltrafilter

/-!
# Nonimposition and the polarity of an Arrovian rule

On a domain satisfying `TripleRich`, IIA and pairwise nonimposition imply
Pareto or reverse Pareto. With finitely many agents and three distinct alternatives,
Arrow's theorem then gives a dictator or an inverse dictator. The nonimposition
hypothesis is strict, in the sense discussed by Holliday and Kelley (2020) for
Murakami's results. See also Wilson (1972) for a related theorem without Pareto.
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences

universe u v
variable {N : Type u} {X : Type v} {D : Set (Profile N fun _ => X)}

/-- Every ordered pair of distinct alternatives is strictly socially ranked in that direction
at some admissible profile. -/
def IsPairwiseNonimposed (F : SocialWelfareFunction D) : Prop :=
  ∀ x y : X, x ≠ y → ∃ P, x ≺[F P] y

/-- Reverse every social comparison, leaving the individual profile unchanged. -/
def reverseSocialWelfare (F : SocialWelfareFunction D) : SocialWelfareFunction D := fun P =>
  { le := fun x y => y ≼[F P] x
    isPreorder :=
      { refl := fun x => (F P).le_refl x
        trans := fun _ _ _ h₁ h₂ => (F P).le_trans h₂ h₁ }
    isTotal := ⟨fun x y => (F P).total y x⟩ }

/-- An inverse dictator has every strict comparison reversed by society. -/
def IsInverseDictator (F : SocialWelfareFunction D) (i : N) : Prop :=
  ∀ (P : {P // P ∈ D}) (x y : X), x ≺[P.1 i] y → y ≺[F P] x

/-- Some agent is an inverse dictator. -/
def IsInverselyDictatorial (F : SocialWelfareFunction D) : Prop :=
  ∃ i, IsInverseDictator F i

@[simp] theorem reverseSocialWelfare_lt (F : SocialWelfareFunction D) (P) (x y : X) :
    x ≺[reverseSocialWelfare F P] y ↔ y ≺[F P] x := Iff.rfl

theorem IsIIA.reverseSocialWelfare {F : SocialWelfareFunction D} (h : IsIIA F) :
    IsIIA (reverseSocialWelfare F) := fun P Q x y hPQ =>
  h P Q y x fun i => ⟨(hPQ i).2, (hPQ i).1⟩

theorem IsPairwiseNonimposed.reverseSocialWelfare {F : SocialWelfareFunction D}
    (h : IsPairwiseNonimposed F) : IsPairwiseNonimposed (reverseSocialWelfare F) :=
  fun x y hxy => h y x hxy.symm

private def Unanimous (F : SocialWelfareFunction D) (x y : X) : Prop :=
  ∀ P, (∀ i, x ≺[P.1 i] y) → x ≺[F P] y

private theorem social_lt_congr {F : SocialWelfareFunction D} (hIIA : IsIIA F)
    (P Q : {P // P ∈ D}) {x y : X}
    (h : ∀ i, (x ≼[P.1 i] y ↔ x ≼[Q.1 i] y) ∧
      (y ≼[P.1 i] x ↔ y ≼[Q.1 i] x)) : x ≺[F P] y ↔ x ≺[F Q] y :=
  and_congr (hIIA P Q y x h)
    (not_congr (hIIA P Q x y fun i => ⟨(h i).2, (h i).1⟩))

private theorem unanimous_of_profile {F : SocialWelfareFunction D}
    (hIIA : IsIIA F) {x y : X} (P)
    (hP : ∀ i, x ≺[P.1 i] y) (hs : x ≺[F P] y) : Unanimous F x y := by
  intro Q hQ
  exact (social_lt_congr hIIA P Q fun i =>
    ⟨iff_of_true (hP i).1 (hQ i).1, iff_of_false (hP i).2 (hQ i).2⟩).1 hs

/-- Insert `c` at the bottom or top while preserving the individual comparison of `a,b`. -/
private theorem exists_extreme_profile [TripleRich D] (P : {P // P ∈ D})
    {a b c : X} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (bottom : Bool) :
    ∃ Q : {P // P ∈ D},
      (∀ i, (a ≼[P.1 i] b ↔ a ≼[Q.1 i] b) ∧
        (b ≼[P.1 i] a ↔ b ≼[Q.1 i] a)) ∧
      (∀ i, if bottom then c ≺[Q.1 i] a ∧ c ≺[Q.1 i] b
        else a ≺[Q.1 i] c ∧ b ≺[Q.1 i] c) := by
  classical
  let u : N → ℕ := fun i => if a ≼[P.1 i] b then 1 else 3
  let v : N → ℕ := fun i => if b ≼[P.1 i] a then 1 else 3
  let w : N → ℕ := fun _ => if bottom then 0 else 4
  have hp : RanksPair P.1 a b u v := ranksPair_of_comparisons P.1 a b
  have huw : ∀ i, u i ≠ w i := fun i => by dsimp [u, w]; split_ifs <;> decide
  have hwv : ∀ i, w i ≠ v i := fun i => by dsimp [v, w]; split_ifs <;> decide
  obtain ⟨Q, hQ, habQ, hacQ, hcbQ⟩ :=
    TripleRich.realize hab hca.symm hcb.symm u v w (Or.inr ⟨P.1, P.2, hp⟩) huw hwv
  refine ⟨⟨Q, hQ⟩, fun i => ⟨(hp i).1.trans (habQ i).1.symm,
    (hp i).2.trans (habQ i).2.symm⟩, ?_⟩
  intro i
  cases bottom
  · change a ≺[Q i] c ∧ b ≺[Q i] c
    exact ⟨(hacQ.lt_iff i).2 (by dsimp [u, w]; split_ifs <;> decide),
      (hcbQ.flip.lt_iff i).2 (by dsimp [v, w]; split_ifs <;> decide)⟩
  · change c ≺[Q i] a ∧ c ≺[Q i] b
    exact ⟨(hacQ.flip.lt_iff i).2 (by dsimp [u, w]; split_ifs <;> decide),
      (hcbQ.lt_iff i).2 (by dsimp [v, w]; split_ifs <;> decide)⟩

private theorem unanimous_expand_right [TripleRich D] {F : SocialWelfareFunction D}
    (hIIA : IsIIA F) (hNI : IsPairwiseNonimposed F)
    {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hU : Unanimous F x y) : Unanimous F x z := by
  obtain ⟨P, hP⟩ := hNI y z hyz
  obtain ⟨Q, hPQ, hQ⟩ := exists_extreme_profile P hyz hxy hxz true
  have hyzQ : y ≺[F Q] z :=
    (social_lt_congr hIIA P Q hPQ).1 hP
  exact unanimous_of_profile hIIA Q (fun i => (hQ i).2)
    ((F Q).lt_trans (hU Q fun i => (hQ i).1) hyzQ)

private theorem unanimous_expand_left [TripleRich D] {F : SocialWelfareFunction D}
    (hIIA : IsIIA F) (hNI : IsPairwiseNonimposed F)
    {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hU : Unanimous F x y) : Unanimous F z y := by
  obtain ⟨P, hP⟩ := hNI z x hxz.symm
  obtain ⟨Q, hPQ, hQ⟩ := exists_extreme_profile P hxz.symm hyz hxy.symm false
  have hzxQ : z ≺[F Q] x :=
    (social_lt_congr hIIA P Q hPQ).1 hP
  exact unanimous_of_profile hIIA Q (fun i => (hQ i).1)
    ((F Q).lt_trans hzxQ (hU Q fun i => (hQ i).2))

private theorem unanimous_all [TripleRich D] {F : SocialWelfareFunction D}
    (hIIA : IsIIA F) (hNI : IsPairwiseNonimposed F)
    (hX : ∀ u v : X, ∃ w, u ≠ w ∧ v ≠ w)
    {x y : X} (hxy : x ≠ y) (hU : Unanimous F x y)
    {a b : X} (hab : a ≠ b) : Unanimous F a b :=
  of_pair_expansion hX (unanimous_expand_right hIIA hNI)
    (unanimous_expand_left hIIA hNI) hxy hU hab

/-- IIA and pairwise nonimposition force a common sign for all unanimous strict comparisons.
This conclusion does not require finitely many agents. -/
theorem isPareto_or_reverse_isPareto_of_isIIA_of_pairwiseNonimposed
    [TripleRich D] {F : SocialWelfareFunction D} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hIIA : IsIIA F) (hNI : IsPairwiseNonimposed F) :
    IsPareto F ∨ IsPareto (reverseSocialWelfare F) := by
  classical
  have hX := exists_third_of_ne hab hac hbc
  have finish {G : SocialWelfareFunction D}
      (hI : IsIIA G) (hN : IsPairwiseNonimposed G)
      {x y : X} (hxy : x ≠ y) (hU : Unanimous G x y) : IsPareto G := by
    intro P v u hP
    by_cases huv : u = v
    · subst v
      obtain ⟨Q, hQ⟩ := hN x y hxy
      let hEmpty : IsEmpty N := ⟨fun i => (P.1 i).lt_irrefl u (hP i)⟩
      have hRev := unanimous_all hI hN hX hxy hU hxy.symm Q (fun i => isEmptyElim i)
      exact ((G Q).lt_asymm hQ hRev).elim
    · exact unanimous_all hI hN hX hxy hU huv P hP
  obtain ⟨P, hs⟩ := hNI a b hab
  obtain ⟨Q, hPQ, hQ⟩ := exists_extreme_profile P hab hac.symm hbc.symm true
  have habQ : a ≺[F Q] b :=
    (social_lt_congr hIIA P Q hPQ).1 hs
  by_cases hcb : c ≺[F Q] b
  · exact Or.inl (finish hIIA hNI hbc.symm
      (unanimous_of_profile hIIA Q (fun i => (hQ i).2) hcb))
  · have hacQ : a ≺[F Q] c := (F Q).lt_of_lt_of_le habQ ((F Q).not_lt.1 hcb)
    exact Or.inr (finish hIIA.reverseSocialWelfare hNI.reverseSocialWelfare hac.symm
      (unanimous_of_profile hIIA.reverseSocialWelfare Q
        (fun i => (hQ i).1) hacQ))

/-- The strict nonimposition alternative. Every ordered pair must be strictly attainable.
No Pareto assumption is needed, but the sign of the dictator is then undetermined. -/
theorem isDictatorial_or_isInverselyDictatorial_of_isIIA_of_pairwiseNonimposed
    [TripleRich D] [Finite N] {F : SocialWelfareFunction D} {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hIIA : IsIIA F) (hNI : IsPairwiseNonimposed F) :
    IsDictatorial F ∨ IsInverselyDictatorial F := by
  rcases isPareto_or_reverse_isPareto_of_isIIA_of_pairwiseNonimposed hab hac hbc hIIA hNI
    with h | h
  · exact Or.inl (TripleRich.isDictatorial hab hac hbc h hIIA)
  · exact Or.inr (TripleRich.isDictatorial hab hac hbc h hIIA.reverseSocialWelfare)

end MathEconLib.SocialChoice
