/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Choice.Conditions
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Fewest blocking contracts is a minimum vertex cover

One firm, one incumbent contract `none`, and contracts `some v` (`v : V`)
whose workers always accept, so `some v` blocks the incumbent outcome
exactly when the firm chooses it from the menu `{none, some v}`.
The analyst observes individually rational pair outcomes: for each observed
pair `e = {u, v}`, the firm accepts both contracts together, i.e. chooses
both from the menu `some '' e`.

**Theorem.** If the firm's choice function is substitutable and satisfies
the law of aggregate demand and is consistent with the observed pairs, then
its set of blocking contracts is a vertex cover of the observed pairs.
Conversely, every vertex cover `K` is realized exactly as the blocking set
of such a choice function: the incumbent has priority over contracts
outside `K`, contracts in `K` are always chosen, and when the incumbent is
absent the least contract outside `K` is also chosen (this last clause is
what the law of aggregate demand forces).

Hence the set of achievable blocking-set cardinalities equals the set of
vertex-cover cardinalities; in particular the fewest possible blocking
contracts is a minimum vertex cover. Three observed pairs forming a
triangle force two blockers, although each pair alone forces only one.

The complexity consequence is *written*, not formalized in Lean: deciding
whether some consistent choice function has at most `k` blocking contracts
is NP-hard (identity reduction from vertex cover), even with one firm, one
incumbent contract, and workers who always accept. See
`docs/BlockingVertexCover.md`.

## References and status

Lehmann, *Revealed Preferences for Matching with Contracts*,
arXiv:1908.08823 (2019, rev. 2020), studies stable agreements in a
revealed-preference framework; it does not ask what individually rational
pair observations alone force about blocking contracts. No statement of
this vertex-cover equivalence was found in audits on 2026-12-13 and
2026-12-15 (`docs/EconPriorityAudit.md`).
Label: candidate-novel, priority not independently refereed.
-/

@[expose] public section

namespace MathEconLib.Matching.BlockingVertexCover

open MathEconLib.Choice

variable {V : Type*} [LinearOrder V] [Finite V]

/-- The observed pairs: a family of two-element sets of contracts. -/
def IsObservedPairs (E : Set (Set V)) : Prop :=
  ∀ e ∈ E, ∃ u v : V, u ≠ v ∧ e = {u, v}

/-- `K` is a vertex cover of the observed pairs `E`. -/
def IsVertexCover (E : Set (Set V)) (K : Set V) : Prop :=
  ∀ e ∈ E, ∃ v ∈ e, v ∈ K

/-- Contracts that block the incumbent outcome `{none}`: the firm chooses
`some v` from `{none, some v}` (workers always accept). -/
def blockingSet (C : ChoiceFunction (Option V)) : Set V :=
  {v | some v ∈ C {none, some v}}

/-- Consistency with the observations: substitutability, the law of
aggregate demand, and both contracts of every observed pair are chosen
together. -/
def Consistent (E : Set (Set V)) (C : ChoiceFunction (Option V)) : Prop :=
  C.Substitutable ∧ C.SizeMonotone ∧
    ∀ e ∈ E, ∀ v ∈ e, some v ∈ C (some '' e)

omit [LinearOrder V] in
/-- **Necessity.** The blocking set of a consistent choice function is a
vertex cover of the observed pairs.

If neither contract of an observed pair `{u, v}` blocked, substitutability
would keep both unchosen from `{none, some u, some v}`, so at most one
contract is chosen there; but the law of aggregate demand and acceptance
of the pair together force at least two. -/
theorem isVertexCover_blockingSet {E : Set (Set V)} (hE : IsObservedPairs E)
    {C : ChoiceFunction (Option V)} (hC : Consistent E C) :
    IsVertexCover E (blockingSet C) := by
  obtain ⟨hsub, hload, hobs⟩ := hC
  intro e he
  obtain ⟨u, v, huv, rfl⟩ := hE e he
  by_contra hcon
  push Not at hcon
  have hu : some u ∉ C {none, some u} := hcon u (by simp)
  have hv : some v ∉ C {none, some v} := hcon v (by simp)
  -- Substitutability: both stay unchosen from the triple menu.
  have hu3 : some u ∉ C {none, some u, some v} := by
    have h := hsub (Y := {none}) (Z := {none, some v})
      (by intro x hx; simp at hx ⊢; tauto) (x := some u) ?_
    · have hset : ({none, some u, some v} : Set (Option V)) =
          insert (some u) {none, some v} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset]; exact h
    · have hset : ({none, some u} : Set (Option V)) =
          insert (some u) {none} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset] at hu; exact hu
  have hv3 : some v ∉ C {none, some u, some v} := by
    have h := hsub (Y := {none}) (Z := {none, some u})
      (by intro x hx; simp at hx ⊢; tauto) (x := some v) ?_
    · have hset : ({none, some u, some v} : Set (Option V)) =
          insert (some v) {none, some u} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset]; exact h
    · have hset : ({none, some v} : Set (Option V)) =
          insert (some v) {none} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset] at hv; exact hv
  -- So at most one contract is chosen from the triple.
  have hle1 : (C {none, some u, some v}).ncard ≤ 1 := by
    have hsub1 : C {none, some u, some v} ⊆ {none} := by
      intro x hx
      have hxmem := C.choose_subset _ hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxmem ⊢
      rcases hxmem with rfl | rfl | rfl
      · rfl
      · exact absurd hx hu3
      · exact absurd hx hv3
    calc (C {none, some u, some v}).ncard
        ≤ ({none} : Set (Option V)).ncard :=
          Set.ncard_le_ncard hsub1 (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  -- But the pair is accepted together, and aggregate demand applies.
  have hpair : C (some '' {u, v}) = some '' {u, v} := by
    apply Set.Subset.antisymm (C.choose_subset _)
    rintro _ ⟨w, hw, rfl⟩
    exact hobs {u, v} he w hw
  have hge2 : 2 ≤ (C {none, some u, some v}).ncard := by
    have h := hload.ncard_le_of_finite (Z := {none, some u, some v})
      (by exact Set.toFinite _) (Y := some '' {u, v}) (by
        rintro _ ⟨w, hw, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
        rcases hw with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
    rw [hpair] at h
    have hcard : (some '' {u, v} : Set (Option V)).ncard = 2 := by
      rw [Set.ncard_image_of_injective _ (Option.some_injective V)]
      exact Set.ncard_pair huv
    omega
  omega

/-- The realizing choice function for a vertex cover `K`: contracts in `K`
and the incumbent are always chosen; a contract outside `K` is chosen only
when the incumbent is absent and it is the least outside contract on the
menu. The incumbent thus has priority over contracts outside the cover. -/
def coverChoice (K : Set V) : ChoiceFunction (Option V) where
  toFun S := {x ∈ S | x = none ∨ (∃ v ∈ K, x = some v) ∨
    (none ∉ S ∧ ∃ v : V, x = some v ∧ v ∉ K ∧
      ∀ w : V, some w ∈ S → w ∉ K → v ≤ w)}
  choose_subset _ := Set.sep_subset _ _

omit [Finite V] in
theorem mem_coverChoice {K : Set V} {S : Set (Option V)} {x : Option V} :
    x ∈ coverChoice K S ↔ x ∈ S ∧ (x = none ∨ (∃ v ∈ K, x = some v) ∨
      (none ∉ S ∧ ∃ v : V, x = some v ∧ v ∉ K ∧
        ∀ w : V, some w ∈ S → w ∉ K → v ≤ w)) :=
  Iff.rfl

omit [Finite V] in
/-- The blocking set of `coverChoice K` is exactly `K`. -/
theorem blockingSet_coverChoice (K : Set V) :
    blockingSet (coverChoice K) = K := by
  ext v
  constructor
  · intro hv
    have hv' : some v ∈ coverChoice K {none, some v} := hv
    rw [mem_coverChoice] at hv'
    rcases hv'.2 with h | ⟨w, hwK, hw⟩ | ⟨hnone, -⟩
    · simp at h
    · exact Option.some_inj.mp hw ▸ hwK
    · exact absurd (by simp) hnone
  · intro hvK
    change some v ∈ coverChoice K {none, some v}
    rw [mem_coverChoice]
    exact ⟨by simp, Or.inr (Or.inl ⟨v, hvK, rfl⟩)⟩

omit [Finite V] in
theorem coverChoice_substitutable (K : Set V) :
    (coverChoice K).Substitutable := by
  intro x Y Z hYZ hx hxZ
  rw [mem_coverChoice] at hxZ
  apply hx
  rw [mem_coverChoice]
  refine ⟨Set.mem_insert x Y, ?_⟩
  rcases hxZ.2 with rfl | hK | ⟨hnone, v, rfl, hvK, hmin⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hK)
  · refine Or.inr (Or.inr ⟨?_, v, rfl, hvK, ?_⟩)
    · intro hmem
      apply hnone
      rcases hmem with hmem | hmem
      · rw [hmem]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hYZ hmem)
    · intro w hw hwK
      apply hmin w _ hwK
      rcases hw with hw | hw
      · rw [hw]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hYZ hw)

open Classical in
/-- Cardinality of the cover choice: the always-chosen part of the menu,
plus one exactly when the incumbent is absent but an outside contract is
present. -/
theorem ncard_coverChoice (K : Set V) (S : Set (Option V)) :
    (coverChoice K S).ncard =
      (S ∩ ({none} ∪ some '' K)).ncard +
        (if none ∉ S ∧ ∃ v ∉ K, some v ∈ S then 1 else 0) := by
  classical
  by_cases hcase : none ∉ S ∧ ∃ v ∉ K, some v ∈ S
  · have hcase' := hcase
    obtain ⟨hnone, v₀, hv₀K, hv₀S⟩ := hcase
    -- Least outside contract on the menu.
    obtain ⟨m, hmS, hmK, hmin⟩ :
        ∃ m : V, some m ∈ S ∧ m ∉ K ∧
          ∀ w : V, some w ∈ S → w ∉ K → m ≤ w := by
      obtain ⟨m, hm, hmin⟩ := Set.exists_min_image
        {v : V | some v ∈ S ∧ v ∉ K} id (Set.toFinite _) ⟨v₀, hv₀S, hv₀K⟩
      exact ⟨m, hm.1, hm.2, fun w hwS hwK => hmin w ⟨hwS, hwK⟩⟩
    have hdecomp : coverChoice K S =
        (S ∩ ({none} ∪ some '' K)) ∪ {some m} := by
      ext x
      rw [mem_coverChoice]
      constructor
      · rintro ⟨hxS, rfl | ⟨v, hvK, rfl⟩ | ⟨-, v, rfl, hvK, hvmin⟩⟩
        · exact Or.inl ⟨hxS, Or.inl rfl⟩
        · exact Or.inl ⟨hxS, Or.inr ⟨v, hvK, rfl⟩⟩
        · have hvm : v = m :=
            le_antisymm (hvmin m hmS hmK) (hmin v hxS hvK)
          exact Or.inr (by simp [hvm])
      · rintro (⟨hxS, rfl | ⟨v, hvK, rfl⟩⟩ | rfl)
        · exact ⟨hxS, Or.inl rfl⟩
        · exact ⟨hxS, Or.inr (Or.inl ⟨v, hvK, rfl⟩)⟩
        · exact ⟨hmS, Or.inr (Or.inr ⟨hnone, m, rfl, hmK, hmin⟩)⟩
    rw [hdecomp]; simp only [hcase', not_false_eq_true, true_and, ↓reduceIte]
    have hdisj : Disjoint (S ∩ ({none} ∪ some '' K)) {some m} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨-, h | ⟨v, hvK, hv⟩⟩
      · simp at h
      · exact hmK (Option.some_inj.mp hv ▸ hvK)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.finite_singleton _),
      Set.ncard_singleton]
  · simp only [hcase, ↓reduceIte, add_zero]
    have hdecomp : coverChoice K S = S ∩ ({none} ∪ some '' K) := by
      ext x
      rw [mem_coverChoice]
      constructor
      · rintro ⟨hxS, rfl | ⟨v, hvK, rfl⟩ | ⟨hnone, v, rfl, hvK, -⟩⟩
        · exact ⟨hxS, Or.inl rfl⟩
        · exact ⟨hxS, Or.inr ⟨v, hvK, rfl⟩⟩
        · exact absurd ⟨hnone, v, hvK, hxS⟩ hcase
      · rintro ⟨hxS, rfl | ⟨v, hvK, rfl⟩⟩
        · exact ⟨hxS, Or.inl rfl⟩
        · exact ⟨hxS, Or.inr (Or.inl ⟨v, hvK, rfl⟩)⟩
    rw [hdecomp]

theorem coverChoice_sizeMonotone (K : Set V) :
    (coverChoice K).SizeMonotone := by
  intro Y Z _ hYZ
  rw [ncard_coverChoice, ncard_coverChoice]
  have hinter : (Y ∩ ({none} ∪ some '' K)).ncard ≤
      (Z ∩ ({none} ∪ some '' K)).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_left _ hYZ) (Set.toFinite _)
  by_cases hY : none ∉ Y ∧ ∃ v ∉ K, some v ∈ Y
  · simp only [hY, not_false_eq_true, true_and, ↓reduceIte]
    by_cases hZ : none ∉ Z ∧ ∃ v ∉ K, some v ∈ Z
    · simp only [hZ, not_false_eq_true, true_and, ↓reduceIte]; omega
    · simp only [hZ, ↓reduceIte]
      -- The incumbent must be in `Z`, contributing the extra count.
      have hnoneZ : none ∈ Z := by
        by_contra hnone
        obtain ⟨v, hvK, hvY⟩ := hY.2
        exact hZ ⟨hnone, v, hvK, hYZ hvY⟩
      have hlt : (Y ∩ ({none} ∪ some '' K)).ncard <
          (Z ∩ ({none} ∪ some '' K)).ncard := by
        apply Set.ncard_lt_ncard _ (Set.toFinite _)
        refine ⟨Set.inter_subset_inter_left _ hYZ, ?_⟩
        intro hsub
        have : none ∈ Y ∩ ({none} ∪ some '' K) :=
          hsub ⟨hnoneZ, Or.inl rfl⟩
        exact hY.1 this.1
      omega
  · simp only [hY, ↓reduceIte]
    by_cases hZ : none ∉ Z ∧ ∃ v ∉ K, some v ∈ Z
    · simp only [hZ, not_false_eq_true, true_and, ↓reduceIte]; omega
    · simp only [hZ, ↓reduceIte]; omega

/-- **Sufficiency.** Every vertex cover is realized exactly as the blocking
set of a consistent choice function. -/
theorem exists_consistent_blockingSet_eq {E : Set (Set V)}
    (hE : IsObservedPairs E) {K : Set V} (hK : IsVertexCover E K) :
    ∃ C : ChoiceFunction (Option V), Consistent E C ∧ blockingSet C = K := by
  refine ⟨coverChoice K, ⟨coverChoice_substitutable K,
    coverChoice_sizeMonotone K, ?_⟩, blockingSet_coverChoice K⟩
  intro e he v hv
  obtain ⟨u, w, huw, rfl⟩ := hE e he
  rw [mem_coverChoice]
  refine ⟨⟨v, hv, rfl⟩, ?_⟩
  by_cases hvK : v ∈ K
  · exact Or.inr (Or.inl ⟨v, hvK, rfl⟩)
  · -- The other endpoint is in the cover, so `v` is the least (only)
    -- outside contract on the pair menu.
    refine Or.inr (Or.inr ⟨?_, v, rfl, hvK, ?_⟩)
    · rintro ⟨x, -, hx⟩
      simp at hx
    · intro x hx hxK
      obtain ⟨y, hy, hyx⟩ := hx
      have hyx' : y = x := Option.some_inj.mp hyx
      subst hyx'
      by_cases hvx : v = y
      · exact le_of_eq hvx
      · exfalso
        obtain ⟨z, hz, hzK⟩ := hK {u, w} he
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hy hv
        have hzx : z = v ∨ z = y := by
          rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;>
            rcases hv with rfl | rfl <;> simp_all
        rcases hzx with rfl | rfl
        · exact hvK hzK
        · exact hxK hzK

/-- **Equivalence.** A set of contracts is the blocking set of a consistent
choice function if and only if it is a vertex cover of the observed pairs. -/
theorem exists_consistent_blockingSet_eq_iff {E : Set (Set V)}
    (hE : IsObservedPairs E) {K : Set V} :
    (∃ C : ChoiceFunction (Option V), Consistent E C ∧ blockingSet C = K) ↔
      IsVertexCover E K := by
  constructor
  · rintro ⟨C, hC, rfl⟩
    exact isVertexCover_blockingSet hE hC
  · exact exists_consistent_blockingSet_eq hE

/-- **Fewest blockers = minimum vertex cover**, as an equality of achievable
cardinalities. -/
theorem achievable_blocking_cardinalities {E : Set (Set V)}
    (hE : IsObservedPairs E) :
    {n : ℕ | ∃ C : ChoiceFunction (Option V),
        Consistent E C ∧ (blockingSet C).ncard = n} =
      {n : ℕ | ∃ K : Set V, IsVertexCover E K ∧ K.ncard = n} := by
  ext n
  constructor
  · rintro ⟨C, hC, hn⟩
    exact ⟨blockingSet C, isVertexCover_blockingSet hE hC, hn⟩
  · rintro ⟨K, hK, hn⟩
    obtain ⟨C, hC, hCK⟩ := exists_consistent_blockingSet_eq hE hK
    exact ⟨C, hC, by rw [hCK]; exact hn⟩

/-- Decision interface, blocking side: some consistent choice function has
at most `k` blocking contracts. -/
def HasBlockingAtMost (E : Set (Set V)) (k : ℕ) : Prop :=
  ∃ C : ChoiceFunction (Option V), Consistent E C ∧ (blockingSet C).ncard ≤ k

/-- Decision interface, cover side: some vertex cover has at most `k`
vertices. -/
def HasVertexCoverAtMost (E : Set (Set V)) (k : ℕ) : Prop :=
  ∃ K : Set V, IsVertexCover E K ∧ K.ncard ≤ k

/-- **Exact complexity reduction interface.** The map `(E, k) ↦ (E, k)` is
an identity reduction from vertex cover to fewest-blocking-contracts:
the two decision problems have exactly the same yes-instances. The
NP-hardness consequence (vertex cover is NP-hard, Karp 1972; the identity
map is polynomial-time) is written in `docs/BlockingVertexCover.md`, not
formalized in Lean. No NP-membership claim is made: a choice function has
no canonical succinct encoding, so membership depends on the certificate
representation and is left open. -/
theorem hasBlockingAtMost_iff_hasVertexCoverAtMost {E : Set (Set V)}
    (hE : IsObservedPairs E) (k : ℕ) :
    HasBlockingAtMost E k ↔ HasVertexCoverAtMost E k := by
  constructor
  · rintro ⟨C, hC, hk⟩
    exact ⟨blockingSet C, isVertexCover_blockingSet hE hC, hk⟩
  · rintro ⟨K, hK, hk⟩
    obtain ⟨C, hC, hCK⟩ := exists_consistent_blockingSet_eq hE hK
    exact ⟨C, hC, hCK ▸ hk⟩

/-- Triangle falsifier: three observed pairs forming a triangle force two
blockers, although each pair alone forces only one. One blocker does not
suffice; two do. -/
theorem triangle_forces_two_blockers :
    ¬ HasBlockingAtMost (V := Fin 3) {{0, 1}, {1, 2}, {0, 2}} 1 ∧
      HasBlockingAtMost (V := Fin 3) {{0, 1}, {1, 2}, {0, 2}} 2 := by
  have hE : IsObservedPairs (V := Fin 3) {{0, 1}, {1, 2}, {0, 2}} := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
  rw [hasBlockingAtMost_iff_hasVertexCoverAtMost hE,
    hasBlockingAtMost_iff_hasVertexCoverAtMost hE]
  constructor
  · rintro ⟨K, hK, hk⟩
    by_cases h0 : (0 : Fin 3) ∈ K <;> by_cases h1 : (1 : Fin 3) ∈ K <;>
      by_cases h2 : (2 : Fin 3) ∈ K
    · have h := (Set.one_lt_ncard_iff).mpr ⟨0, 1, h0, h1, by decide⟩; omega
    · have h := (Set.one_lt_ncard_iff).mpr ⟨0, 1, h0, h1, by decide⟩; omega
    · have h := (Set.one_lt_ncard_iff).mpr ⟨0, 2, h0, h2, by decide⟩; omega
    · obtain ⟨a, ha, haK⟩ := hK {1, 2} (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> contradiction
    · have h := (Set.one_lt_ncard_iff).mpr ⟨1, 2, h1, h2, by decide⟩; omega
    · obtain ⟨a, ha, haK⟩ := hK {0, 2} (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> contradiction
    · obtain ⟨a, ha, haK⟩ := hK {0, 1} (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> contradiction
    · obtain ⟨a, ha, haK⟩ := hK {0, 1} (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> contradiction
  · refine ⟨{0, 1}, ?_, by rw [Set.ncard_pair (by decide)]⟩
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩


end MathEconLib.Matching.BlockingVertexCover
