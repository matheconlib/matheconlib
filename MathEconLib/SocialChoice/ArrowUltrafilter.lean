/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.SocialChoice.TripleRich
public import MathEconLib.SocialChoice.Dictatorship
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Decisive coalitions and the electorate in Arrow's theorem

A coalition is decisive if its unanimous strict rankings prevail regardless of the other
voters. Under Pareto and independence, a single weak social victory in a completely split
vote already gives this power. Three-alternative comparisons suffice for the proof.

The decisive coalitions form an ultrafilter, even for an infinite electorate. A finite
decisive coalition forces a dictator. When voters can be indifferent, the ultrafilter
determines strict comparisons on split votes but need not settle the remaining ties.

## References

* A. P. Kirman and D. Sondermann, “Arrow's theorem, many agents, and invisible dictators,”
  Journal of Economic Theory 5 (1972), 267–277.
-/

@[expose] public section

namespace MathEconLib.SocialChoice

open MathEconLib.Preferences

variable {N X : Type*} {D : Set (Profile N fun _ => X)} {F : SocialWelfareFunction D}
  {S T : Set N} {a b c x y z : X}

/-- A decisive coalition can enforce each strict ranking its members share. -/
def IsDecisiveCoalition (F : SocialWelfareFunction D) (S : Set N) : Prop :=
  ∀ (P : {P // P ∈ D}) (x y : X), x ≠ y → (∀ i ∈ S, x ≺[P.1 i] y) → x ≺[F P] y

/-- A split vote with exactly the voters in `S` ranking `y` strictly above `x`. -/
def SplitVote (P : Profile N fun _ => X) (S : Set N) (x y : X) : Prop :=
  (∀ i ∈ S, x ≺[P i] y) ∧ (∀ i ∉ S, y ≺[P i] x)

/-- A singleton is decisive precisely when its member is a dictator. -/
theorem isDecisiveCoalition_singleton_iff {i : N} :
    IsDecisiveCoalition F {i} ↔ IsDictator F i := by
  constructor
  · intro h P x y hi
    exact h P x y (fun e => hi.2 (e ▸ (P.1 i).le_refl x)) (by simpa using hi)
  · exact fun h P x y _ hs => h P x y (hs i rfl)

theorem IsDecisiveCoalition.mono (h : IsDecisiveCoalition F S) (hst : S ⊆ T) :
    IsDecisiveCoalition F T :=
  fun P x y hxy ht => h P x y hxy fun i hi => ht i (hst hi)

private def Wins (F : SocialWelfareFunction D) (S : Set N) (x y : X) : Prop :=
  ∃ P : {P // P ∈ D}, SplitVote P.1 S x y ∧ x ≼[F P] y

private theorem Wins.apply (h : Wins F S x y) (hI : IsIIA F)
    (Q : {P // P ∈ D}) (hQ : SplitVote Q.1 S x y) : x ≼[F Q] y := by
  obtain ⟨P, hP, hp⟩ := h
  apply (hI P Q y x ?_).mp hp
  intro i
  by_cases hi : i ∈ S
  · exact ⟨iff_of_true (hP.1 i hi).1 (hQ.1 i hi).1,
      iff_of_false (hP.1 i hi).2 (hQ.1 i hi).2⟩
  · exact ⟨iff_of_false (hP.2 i hi).2 (hQ.2 i hi).2,
      iff_of_true (hP.2 i hi).1 (hQ.2 i hi).1⟩

variable [TripleRich D]

/-- Local richness permits every split of any distinct pair. -/
theorem TripleRich.exists_splitVote (D : Set (Profile N fun _ => X)) [TripleRich D]
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (S : Set N) :
    ∃ P ∈ D, SplitVote P S x y := by
  classical
  obtain ⟨P, hP, hp, _, _⟩ := TripleRich.realize (D := D) hxy hxz hyz
    (fun i => if i ∈ S then 0 else 2) (fun _ => 1) (fun _ => 3)
    (.inl (by intro; split <;> decide)) (by intro; split <;> decide) (fun _ => by decide)
  exact ⟨P, hP, fun i hi => (hp.lt_iff i).2 (by simp [hi]),
    fun i hi => (hp.flip.lt_iff i).2 (by simp [hi])⟩

private theorem Wins.right (h : Wins F S x y) (hP : IsPareto F) (hI : IsIIA F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Wins F S x z := by
  classical
  obtain ⟨Q, hQ, hxy', hxz', hzy'⟩ := TripleRich.realize (D := D) hxy hxz hyz
    (fun i => if i ∈ S then 0 else 3) (fun _ => 1) (fun _ => 2)
    (.inl (by intro; split <;> decide)) (by intro; split <;> decide) (fun _ => by decide)
  have h₁ := h.apply hI ⟨Q, hQ⟩ ⟨fun i hi => (hxy'.lt_iff i).2 (by simp [hi]),
    fun i hi => (hxy'.flip.lt_iff i).2 (by simp [hi])⟩
  have h₂ := hP ⟨Q, hQ⟩ z y fun i => (hzy'.flip.lt_iff i).2 (by decide)
  exact ⟨⟨Q, hQ⟩, ⟨fun i hi => (hxz'.lt_iff i).2 (by simp [hi]),
    fun i hi => (hxz'.flip.lt_iff i).2 (by simp [hi])⟩, (F ⟨Q, hQ⟩).le_trans h₁ h₂.1⟩

private theorem Wins.left (h : Wins F S x y) (hP : IsPareto F) (hI : IsIIA F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Wins F S z y := by
  classical
  obtain ⟨Q, hQ, hxy', hxz', hzy'⟩ := TripleRich.realize (D := D) hxy hxz hyz
    (fun _ => 2) (fun i => if i ∈ S then 3 else 0) (fun _ => 1)
    (.inl (by intro; split <;> decide)) (fun _ => by decide) (by intro; split <;> decide)
  have h₁ := hP ⟨Q, hQ⟩ x z fun i => (hxz'.flip.lt_iff i).2 (by decide)
  have h₂ := h.apply hI ⟨Q, hQ⟩ ⟨fun i hi => (hxy'.lt_iff i).2 (by simp [hi]),
    fun i hi => (hxy'.flip.lt_iff i).2 (by simp [hi])⟩
  exact ⟨⟨Q, hQ⟩, ⟨fun i hi => (hzy'.lt_iff i).2 (by simp [hi]),
    fun i hi => (hzy'.flip.lt_iff i).2 (by simp [hi])⟩, (F ⟨Q, hQ⟩).le_trans h₁.1 h₂⟩

private theorem Wins.decisive (h : Wins F S x y) (hP : IsPareto F) (hI : IsIIA F)
    (third : ∀ u v : X, ∃ w, u ≠ w ∧ v ≠ w) (hxy : x ≠ y) :
    IsDecisiveCoalition F S := by
  classical
  intro P a b hab hs
  obtain ⟨c, hac, hbc⟩ := third a b
  have hw : Wins F S a c := of_pair_expansion (R := Wins F S) third
    (fun h₁ h₂ h₃ h₄ => h₄.right hP hI h₁ h₂ h₃)
    (fun h₁ h₂ h₃ h₄ => h₄.left hP hI h₁ h₂ h₃) hxy h hac
  -- Insert c between a and b in S, below both elsewhere. Retain any outsider ties.
  have hp := ranksPair_of_comparisons P.1 a b
  obtain ⟨Q, hQ, h₁, h₂, h₃⟩ := TripleRich.realize (D := D) hab hac hbc _ _
    (fun i => if i ∈ S then 2 else 0) (.inr ⟨_, P.2, hp⟩)
    (by intro; split_ifs <;> decide) (by intro; split_ifs <;> decide)
  have hac' := hw.apply hI ⟨Q, hQ⟩ ⟨fun i hi =>
    (h₂.lt_iff i).2 (by simp [hi, (hs i hi).1]), fun i hi =>
    (h₂.flip.lt_iff i).2 (by simp only [ite_eq_right hi]; split <;> decide)⟩
  have hcb' := hP ⟨Q, hQ⟩ b c fun i => (h₃.lt_iff i).2 (by
    by_cases hi : i ∈ S
    · simp [hi, (hs i hi).2]
    · simp only [ite_eq_right hi]; split <;> decide)
  have ht := (F ⟨Q, hQ⟩).lt_of_le_of_lt hac' hcb'
  exact ⟨(hI ⟨Q, hQ⟩ P b a fun i => ⟨(h₁ i).1.trans (hp i).1.symm,
    (h₁ i).2.trans (hp i).2.symm⟩).mp ht.1, fun he => ht.2
    ((hI P ⟨Q, hQ⟩ a b fun i => ⟨(hp i).2.trans (h₁ i).2.symm,
      (hp i).1.trans (h₁ i).1.symm⟩).mp he)⟩

/-- A completely split vote is a test of decisiveness. Even a weak social
victory suffices, and the conclusion applies also when outsiders tie. -/
theorem SplitVote.isDecisiveCoalition_iff {P : {P // P ∈ D}} (hs : SplitVote P.1 S a b)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) :
    IsDecisiveCoalition F S ↔ a ≼[F P] b :=
  ⟨fun hd => (hd P a b hab hs.1).1, fun h =>
    Wins.decisive ⟨P, hs, h⟩ hP hI (exists_third_of_ne hab hac hbc) hab⟩

/-- Two decisive coalitions have a decisive intersection. Assign the endpoints of a
three-way comparison so that only the intersection supports both steps of the chain. -/
theorem IsDecisiveCoalition.inter (hS : IsDecisiveCoalition F S) (hT : IsDecisiveCoalition F T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) : IsDecisiveCoalition F (S ∩ T) := by
  classical
  obtain ⟨P, hp, h₁, h₂, h₃⟩ := TripleRich.realize (D := D) hab hac hbc
    (fun i => if i ∈ S then 1 else 4) (fun i => if i ∈ T then 3 else 0) (fun _ => 2)
    (.inl (by intro; split_ifs <;> decide)) (by intro; split <;> decide)
    (by intro; split <;> decide)
  have hs := hS ⟨P, hp⟩ a c hac fun i hi => (h₂.lt_iff i).2 (by simp [hi])
  have ht := hT ⟨P, hp⟩ c b hbc.symm fun i hi => (h₃.lt_iff i).2 (by simp [hi])
  have split : SplitVote P (S ∩ T) a b := by
    refine ⟨fun i hi => (h₁.lt_iff i).2 (by simp [hi.1, hi.2]), fun i hi => ?_⟩
    apply (h₁.flip.lt_iff i).2
    simp only [Set.mem_inter_iff] at hi
    split_ifs <;> first | decide | tauto
  exact (split.isDecisiveCoalition_iff (P := ⟨P, hp⟩) hab hac hbc hP hI).2
    ((F ⟨P, hp⟩).lt_trans hs ht).1

/-- Exactly one side of every partition of the electorate is decisive. -/
theorem not_isDecisiveCoalition_compl_iff (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) (S : Set N) :
    ¬ IsDecisiveCoalition F Sᶜ ↔ IsDecisiveCoalition F S := by
  obtain ⟨P, hp, hs⟩ := TripleRich.exists_splitVote D hab hac hbc S
  let Q : {P // P ∈ D} := ⟨P, hp⟩
  have ht : SplitVote Q.1 Sᶜ b a :=
    ⟨hs.2, fun i hi => hs.1 i (not_not.mp hi)⟩
  constructor
  · intro hn
    exact (hs.isDecisiveCoalition_iff (P := Q) hab hac hbc hP hI).2
      (((F Q).total a b).resolve_right
        fun h => hn ((ht.isDecisiveCoalition_iff (P := Q) hab.symm hbc hac hP hI).2 h))
  · intro hd hd'
    exact (hd Q a b hab hs.1).2 (hd' Q b a hab.symm ht.1).1

/-- The Kirman–Sondermann ultrafilter of decisive coalitions. Constructed directly
from the social welfare function, without choosing an extension of a filter. -/
def decisiveUltrafilter (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) : Ultrafilter N :=
  Ultrafilter.ofComplNotMemIff
    { sets := {S | IsDecisiveCoalition F S}
      univ_sets := fun P x y _ h => hP P y x fun i => h i (Set.mem_univ i)
      sets_of_superset := fun h h' => IsDecisiveCoalition.mono h h'
      inter_sets := fun h h' => IsDecisiveCoalition.inter h h' hab hac hbc hP hI }
    (not_isDecisiveCoalition_compl_iff hab hac hbc hP hI)

/-- Membership is exactly decisiveness, including off the strict-profile subdomain. -/
@[simp]
theorem mem_decisiveUltrafilter (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) :
    S ∈ decisiveUltrafilter hab hac hbc hP hI ↔ IsDecisiveCoalition F S := Iff.rfl

/-- On any electorate, the rule has a dictator precisely when some finite coalition
is decisive. The coalition need not be fixed in advance. -/
theorem isDictatorial_iff_finite_decisive (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) :
    IsDictatorial F ↔ ∃ S : Set N, S.Finite ∧ IsDecisiveCoalition F S := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨{i}, Set.finite_singleton i, isDecisiveCoalition_singleton_iff.2 hi⟩
  · rintro ⟨S, hfin, hd⟩
    let U := decisiveUltrafilter hab hac hbc hP hI
    obtain ⟨i, _, he⟩ := Ultrafilter.eq_pure_of_finite_mem (f := U) hfin hd
    refine ⟨i, isDecisiveCoalition_singleton_iff.1 ?_⟩
    change {i} ∈ U
    rw [he]
    exact Set.mem_singleton i

/-- Arrow for any domain satisfying the local three-alternative condition. -/
theorem TripleRich.isDictatorial [Finite N] (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : IsPareto F) (hI : IsIIA F) : IsDictatorial F :=
  (isDictatorial_iff_finite_decisive hab hac hbc hP hI).2
    ⟨Set.univ, Set.finite_univ, fun P x y _ h => hP P y x fun i => h i (Set.mem_univ i)⟩

end MathEconLib.SocialChoice
