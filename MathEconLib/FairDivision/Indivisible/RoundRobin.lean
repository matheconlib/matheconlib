/-
Copyright (c) 2026 tonerio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import MathEconLib.Choice.Maximizers
public import MathEconLib.FairDivision.Indivisible.Fairness
public import MathEconLib.FairDivision.Indivisible.PickingSequence

/-!
# Greedy picking sequences and round-robin EF1

A picking sequence assigns each position `t` of `Fin G.card` to an agent `turn t`. A greedy trace
records which good is picked at each position: every available good is picked exactly once, and
the current agent picks a most valuable good among those still available. Ties are resolved
arbitrarily, so results about all greedy traces hold for every tie-breaking rule. The trace has a
single derived allocation, `GreedyTrace.alloc`.

A prefix-balanced order (`IsPrefixBalanced`) keeps the pick counts of any two agents within one
at every prefix. Under nonnegative additive valuations, greedy picking in such an order is EF1.

In the round-robin order through `n > 0` agents, listed by `e : Fin n ≃ I`, position `t` belongs
to agent `e (t % n)`. Agent `j`'s pick in one round can be matched with agent `i`'s pick in the
round before it. That earlier pick is at least as valuable to `i`, so after removing `j`'s first
pick, agent `i` does not envy `j`. Partial final rounds, an empty set of goods and more agents
than goods need no separate treatment.

The results concern sincere greedy picking. They make no claim about strategic behaviour,
Pareto efficiency, envy-freeness, or envy-freeness up to any good.

## Main definitions

* `GreedyTrace G w turn`: a complete greedy run of the picking sequence `turn`.
* `GreedyTrace.alloc`: the allocation that gives each good to the agent who picked it.
* `GreedyTrace.remaining`: the goods still available at a position.
* `roundRobinTurn e hn`: the round-robin picking order.

## Main statements

* `nonempty_greedyTrace`: every picking sequence has a greedy run.
* `GreedyTrace.pick_mem_maximizers`: each pick is a maximizer on the remaining goods.
* `GreedyTrace.isEF1_of_isPrefixBalanced`: greedy picking in a prefix-balanced order is EF1.
* `roundRobinTurn_isPrefixBalanced`: the round-robin order is prefix-balanced.
* `GreedyTrace.isEF1`: every greedy round-robin run is envy-free up to one good.
* `GreedyTrace.card_bundle_le_add_one`: round-robin bundle sizes differ by at most one.
* `exists_isEF1`: an EF1 allocation exists for every finite nonempty set of agents.

## References

Ioannis Caragiannis, David Kurokawa, Hervé Moulin, Ariel D. Procaccia, Nisarg Shah, and Junxing
Wang (2019), *The unreasonable fairness of maximum Nash welfare*, *ACM Transactions on Economics
and Computation* **7**(3), article 12, pages 1–32.
[DOI: 10.1145/3355902](https://doi.org/10.1145/3355902). Section 3 explains why round-robin
allocation is EF1 under additive valuations over goods.

## Tags

round-robin, picking sequence, EF1, fair division
-/

@[expose] public section

namespace MathEconLib.FairDivision

open Preferences

variable {I Good : Type*} {G : Finset Good} {w : I → Good → ℝ}

/-- A complete greedy run of the picking sequence `turn` over the goods `G`: the agent at each
position picks a good that it values at least as highly as every good picked later. -/
structure GreedyTrace (G : Finset Good) (w : I → Good → ℝ) (turn : Fin G.card → I) where
  /-- The good picked at each position. Every available good is picked exactly once. -/
  pick : Fin G.card ≃ ↥G
  /-- The current agent weakly prefers its pick to every good picked at a later position. -/
  greedy : ∀ ⦃s t : Fin G.card⦄, s ≤ t → w (turn s) (pick t) ≤ w (turn s) (pick s)

/-- Greedy choices from a finite set of goods, built one position at a time by finite
maximizer attainment. -/
private theorem exists_greedy_sequence (w : I → Good → ℝ) (m : ℕ) (turn : Fin m → I)
    (H : Finset Good) (hH : H.card = m) :
    ∃ f : Fin m → Good, Function.Injective f ∧ (∀ s, f s ∈ H) ∧
      ∀ s t, s ≤ t → w (turn s) (f t) ≤ w (turn s) (f s) := by
  classical
  induction m generalizing H with
  | zero => exact ⟨Fin.elim0, fun a ↦ a.elim0, fun s ↦ s.elim0, fun s ↦ s.elim0⟩
  | succ m ih =>
    have hne : H.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨g, hg⟩ := Choice.maximizers_nonempty_of_finite
      (CompletePreference.ofUtility (w (turn 0))) H.finite_toSet (Finset.coe_nonempty.2 hne)
    obtain ⟨hgH, hmax⟩ := hg
    obtain ⟨f, hf, hfH, hgreedy⟩ :=
      ih (turn ∘ Fin.succ) (H.erase g) (by rw [Finset.card_erase_of_mem hgH, hH]; rfl)
    refine ⟨Fin.cons g f, ?_, ?_, ?_⟩
    · exact Fin.cons_injective_iff.2 ⟨fun ⟨s, hs⟩ ↦ (Finset.mem_erase.1 (hfH s)).1 hs, hf⟩
    · exact Fin.cases hgH fun s ↦ Finset.mem_of_mem_erase (hfH s)
    · intro s t hst
      induction s using Fin.cases with
      | zero =>
        induction t using Fin.cases with
        | zero => exact le_rfl
        | succ t => exact hmax (Finset.mem_of_mem_erase (hfH t))
      | succ s =>
        induction t using Fin.cases with
        | zero => exact absurd hst (not_le.2 s.succ_pos)
        | succ t => exact hgreedy s t (Fin.succ_le_succ_iff.1 hst)

/-- Every picking sequence admits a greedy run. -/
theorem nonempty_greedyTrace (G : Finset Good) (w : I → Good → ℝ) (turn : Fin G.card → I) :
    Nonempty (GreedyTrace G w turn) := by
  obtain ⟨f, hf, hfG, hgreedy⟩ := exists_greedy_sequence w G.card turn G rfl
  have hbij : Function.Bijective fun s ↦ (⟨f s, hfG s⟩ : ↥G) :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), by simp⟩
  exact ⟨⟨Equiv.ofBijective _ hbij, hgreedy⟩⟩

namespace GreedyTrace

variable {turn : Fin G.card → I} (τ : GreedyTrace G w turn)

/-- The goods still available when position `s` picks. -/
def remaining (s : Fin G.card) : Finset Good :=
  (Finset.univ.filter fun t ↦ s ≤ t).map
    (τ.pick.toEmbedding.trans (Function.Embedding.subtype _))

theorem mem_remaining {s : Fin G.card} {g : Good} :
    g ∈ τ.remaining s ↔ ∃ t, s ≤ t ∧ (τ.pick t : Good) = g := by
  simp [remaining]

/-- The available goods at a position are those not picked at an earlier one. -/
theorem remaining_eq_sdiff [DecidableEq Good] (s : Fin G.card) :
    τ.remaining s = G \ (Finset.univ.filter fun t ↦ t < s).map
      (τ.pick.toEmbedding.trans (Function.Embedding.subtype _)) := by
  ext g
  simp only [mem_remaining, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, hst, rfl⟩
    refine ⟨(τ.pick t).2, fun ⟨u, hus, hu⟩ ↦ ?_⟩
    have hut : u = t := τ.pick.injective (Subtype.ext hu)
    exact (hut ▸ hus).not_ge hst
  · rintro ⟨hg, hnot⟩
    refine ⟨τ.pick.symm ⟨g, hg⟩, le_of_not_gt fun h ↦ hnot ⟨_, h, ?_⟩, ?_⟩ <;> simp

/-- Each pick is a greatest remaining good for the agent whose turn it is. -/
theorem pick_mem_maximizers (s : Fin G.card) :
    (τ.pick s : Good) ∈
      Choice.maximizers (Preference.ofUtility (w (turn s))) (τ.remaining s) := by
  refine ⟨τ.mem_remaining.2 ⟨s, le_rfl, rfl⟩, fun g hg ↦ ?_⟩
  obtain ⟨t, hst, rfl⟩ := τ.mem_remaining.1 hg
  exact τ.greedy hst

variable [DecidableEq I]

/-- The allocation that gives each good to the agent who picked it. -/
def alloc : Alloc G I :=
  fun g ↦ turn (τ.pick.symm g)

omit [DecidableEq I] in
@[simp]
theorem alloc_pick (t : Fin G.card) : τ.alloc (τ.pick t) = turn t := by
  simp [alloc]

/-- An agent's bundle consists of the goods picked at its positions. -/
theorem bundle_alloc (i : I) :
    bundle τ.alloc i = (Finset.univ.filter fun t ↦ turn t = i).map
      (τ.pick.toEmbedding.trans (Function.Embedding.subtype _)) := by
  ext g
  simp only [mem_bundle, alloc, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hg, hi⟩
    exact ⟨τ.pick.symm ⟨g, hg⟩, hi, by simp⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(τ.pick t).2, by simpa using ht⟩

/-- Suppose every position of `j` other than `t₀` is matched injectively with a position of `i`
that does not come later. Then `i` values its own bundle at least as highly as the bundle of `j`
without the good picked at `t₀`. -/
theorem bundleValue_erase_le [DecidableEq Good] (hw : NonnegOn G w) {i j : I} (t₀ : Fin G.card)
    (f : Fin G.card → Fin G.card)
    (hf : ∀ t, turn t = j → t ≠ t₀ → turn (f t) = i ∧ f t ≤ t)
    (hinj : Set.InjOn f {t | turn t = j ∧ t ≠ t₀}) :
    bundleValue w i ((bundle τ.alloc j).erase (τ.pick t₀)) ≤
      bundleValue w i (bundle τ.alloc i) := by
  set v := τ.pick.toEmbedding.trans (Function.Embedding.subtype (· ∈ G)) with hv
  have ht₀ : (τ.pick t₀ : Good) = v t₀ := rfl
  rw [bundle_alloc, bundle_alloc, ← hv, ht₀, ← Finset.map_erase, bundleValue, bundleValue,
    Finset.sum_map, Finset.sum_map]
  set J := (Finset.univ.filter fun t ↦ turn t = j).erase t₀ with hJdef
  have hJ : ∀ t ∈ J, turn t = j ∧ t ≠ t₀ := by simp [hJdef, and_comm]
  calc ∑ t ∈ J, w i (v t) ≤ ∑ t ∈ J, w i (v (f t)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        obtain ⟨hturn, hle⟩ := hf t (hJ t ht).1 (hJ t ht).2
        exact hturn ▸ τ.greedy hle
    _ = ∑ s ∈ J.image f, w i (v s) :=
        (Finset.sum_image (f := fun s ↦ w i (v s)) fun a ha b hb h ↦
          hinj (hJ a ha) (hJ b hb) h).symm
    _ ≤ ∑ s ∈ Finset.univ.filter fun s ↦ turn s = i, w i (v s) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_)
          fun s _ _ ↦ hw i _ (τ.pick s).2
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
        simpa using (hf t (hJ t ht).1 (hJ t ht).2).1

/-- Greedy picking in a prefix-balanced order is envy-free up to one good for nonnegative
additive valuations. -/
theorem isEF1_of_isPrefixBalanced [DecidableEq Good] (hw : NonnegOn G w)
    (hturn : IsPrefixBalanced turn) : IsEF1 G w τ.alloc := by
  intro i j hj
  have hj' : ∃ t, turn t = j := by
    obtain ⟨g, hg⟩ := hj
    rw [τ.bundle_alloc] at hg
    obtain ⟨t, ht, -⟩ := Finset.mem_map.1 hg
    exact ⟨t, (Finset.mem_filter.1 ht).2⟩
  obtain ⟨t₀, ht₀, f, hf, hinj⟩ := hturn.exists_injOn_turn_le i j hj'
  refine ⟨τ.pick t₀, ?_, τ.bundleValue_erase_le hw t₀ f hf hinj⟩
  rw [coe_mem_bundle, alloc_pick, ht₀]

end GreedyTrace

/-- The round-robin picking order through the agents listed by `e`: position `t` belongs to the
agent `e (t % n)`. -/
def roundRobinTurn {n m : ℕ} (e : Fin n ≃ I) (hn : 0 < n) : Fin m → I :=
  fun t ↦ e ⟨t % n, Nat.mod_lt _ hn⟩

/-- Match every round-robin turn of `j` after its first with the turn of `i` one round earlier. -/
private theorem exists_previousRound {n m : ℕ} (e : Fin n ≃ I) (hn : 0 < n) (i j : I)
    (t₀ : Fin m) (ht₀ : (t₀ : ℕ) = e.symm j) :
    ∃ f : Fin m → Fin m,
      (∀ t, roundRobinTurn e hn t = j → t ≠ t₀ → roundRobinTurn e hn (f t) = i ∧ f t ≤ t) ∧
      Set.InjOn f {t | roundRobinTurn e hn t = j ∧ t ≠ t₀} := by
  have hmod : ∀ t : Fin m, roundRobinTurn e hn t = j → (t : ℕ) % n = e.symm j := fun t ht ↦ by
    simpa [roundRobinTurn] using congrArg (fun k ↦ (e.symm k : ℕ)) ht
  have hlate : ∀ t : Fin m, roundRobinTurn e hn t = j → t ≠ t₀ → n ≤ (t : ℕ) := by
    intro t ht hne
    by_contra h
    refine hne (Fin.ext ?_)
    rw [ht₀, ← hmod t ht, Nat.mod_eq_of_lt (not_le.1 h)]
  have hprev : ∀ t : ℕ, n ≤ t → (t / n - 1) * n + e.symm i < t / n * n := by
    intro t ht
    have h1 : 1 ≤ t / n := (Nat.one_le_div_iff hn).2 ht
    calc (t / n - 1) * n + e.symm i < (t / n - 1) * n + n := Nat.add_lt_add_left (e.symm i).2 _
      _ = t / n * n := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
  refine ⟨fun t ↦ if h : n ≤ (t : ℕ) then ⟨(t / n - 1) * n + e.symm i,
    (hprev t h).trans_le ((Nat.div_mul_le_self _ _).trans t.2.le)⟩ else t, ?_, ?_⟩
  · intro t ht hne
    have h := hlate t ht hne
    simp only [dite_eq_left h]
    refine ⟨?_, Fin.le_def.2 ((hprev t h).le.trans (Nat.div_mul_le_self _ _))⟩
    simp [roundRobinTurn, Nat.mod_eq_of_lt (e.symm i).2]
  · rintro a ⟨ha, hane⟩ b ⟨hb, hbne⟩ hab
    have h1 := hlate a ha hane
    have h2 := hlate b hb hbne
    simp only [dite_eq_left h1, dite_eq_left h2, Fin.mk.injEq] at hab
    have hdiv : (a : ℕ) / n = b / n := by
      have h := Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel hab)
      have ha1 : 1 ≤ (a : ℕ) / n := (Nat.one_le_div_iff hn).2 h1
      have hb1 : 1 ≤ (b : ℕ) / n := (Nat.one_le_div_iff hn).2 h2
      omega
    apply Fin.ext
    rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, hdiv, hmod a ha, hmod b hb]

/-- In every round-robin prefix, the numbers of turns of any two agents differ by at most one. -/
theorem roundRobinTurn_isPrefixBalanced [DecidableEq I] {n m : ℕ}
    (e : Fin n ≃ I) (hn : 0 < n) : IsPrefixBalanced (roundRobinTurn (m := m) e hn) := by
  intro t i j
  let turnsJ := Finset.univ.filter (fun s ↦ s ≤ t ∧ roundRobinTurn e hn s = j)
  let turnsI := Finset.univ.filter (fun s ↦ s ≤ t ∧ roundRobinTurn e hn s = i)
  change turnsJ.card ≤ turnsI.card + 1
  obtain hJ | ⟨s, hs⟩ := turnsJ.eq_empty_or_nonempty
  · simp [hJ]
  have hsj : roundRobinTurn e hn s = j := (Finset.mem_filter.1 hs).2.2
  have hmod : (s : ℕ) % n = e.symm j := by
    simpa [roundRobinTurn] using congrArg (fun k ↦ (e.symm k : ℕ)) hsj
  let t₀ : Fin m := ⟨e.symm j, hmod ▸ (Nat.mod_le _ _).trans_lt s.2⟩
  obtain ⟨f, hf, hinj⟩ := exists_previousRound e hn i j t₀ rfl
  have hmem {u : Fin m} (hu : u ∈ turnsJ.erase t₀) :
      u ≤ t ∧ roundRobinTurn e hn u = j ∧ u ≠ t₀ := by
    simp only [turnsJ, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨hu.2.1, hu.2.2, hu.1⟩
  have hcard : (turnsJ.erase t₀).card ≤ turnsI.card := by
    refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun a ha b hb hab ↦ ?_)
    · obtain ⟨hut, huj, hune⟩ := hmem hu
      obtain ⟨hfi, hfu⟩ := hf u huj hune
      simp [turnsI, hfu.trans hut, hfi]
    · exact hinj (hmem ha).2 (hmem hb).2 hab
  exact Nat.le_add_of_sub_le (Finset.pred_card_le_card_erase.trans hcard)

namespace GreedyTrace

variable [DecidableEq I] {n : ℕ} {e : Fin n ≃ I} {hn : 0 < n}
  (τ : GreedyTrace G w (roundRobinTurn e hn))

/-- Every greedy round-robin run is envy-free up to one good, whatever the tie-breaking. -/
theorem isEF1 [DecidableEq Good] (hw : NonnegOn G w) : IsEF1 G w τ.alloc :=
  τ.isEF1_of_isPrefixBalanced hw (roundRobinTurn_isPrefixBalanced e hn)

/-- In a round-robin run no agent receives more than one good beyond any other agent. -/
theorem card_bundle_le_add_one (i j : I) :
    (bundle τ.alloc j).card ≤ (bundle τ.alloc i).card + 1 := by
  rw [τ.bundle_alloc, τ.bundle_alloc, Finset.card_map, Finset.card_map]
  obtain hu | ⟨s, -⟩ := (Finset.univ : Finset (Fin G.card)).eq_empty_or_nonempty
  · simp [hu]
  have hpos : 0 < G.card := Nat.zero_lt_of_lt s.isLt
  let t : Fin G.card := ⟨G.card - 1, by omega⟩
  have ht (u : Fin G.card) : u ≤ t := Fin.le_def.2 (Nat.le_sub_one_of_lt u.isLt)
  simpa only [ht, true_and] using roundRobinTurn_isPrefixBalanced e hn t i j

end GreedyTrace

/-- An EF1 allocation of indivisible goods exists for every finite nonempty set of agents with
additive valuations that are nonnegative on the available goods. -/
theorem exists_isEF1 [DecidableEq I] [DecidableEq Good] [Finite I] [Nonempty I]
    (hw : NonnegOn G w) : ∃ A : Alloc G I, IsEF1 G w A := by
  have := Fintype.ofFinite I
  obtain ⟨τ⟩ :=
    nonempty_greedyTrace G w (roundRobinTurn (Fintype.equivFin I).symm Fintype.card_pos)
  exact ⟨τ.alloc, τ.isEF1 hw⟩

end MathEconLib.FairDivision
