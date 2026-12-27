/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Matching.HousingMarket.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Top trading cycles

Gale's top trading cycles procedure, presented by Shapley and Scarf (1974), finds an allocation in
the strict core of a housing market with finitely many agents. In each round every remaining agent
points to the owner of their favorite remaining house. Following these pointers from any agent
eventually runs around a cycle. The agents on that cycle trade: each receives the house they
pointed to, and all of them leave with their houses.

## Main definitions

* `HousingMarket.favoriteHouse`, `HousingMarket.pointsTo`: an agent's best house among those owned
  by the agents in `A`, and its owner.
* `HousingMarket.tradingCycle`: the pointer cycle reached from a chosen agent in `A`.
* `HousingMarket.remainingAgents k`: the agents still in the market after `k` rounds.
* `HousingMarket.exitRound i`: the number of rounds completed before the one in which `i` trades.
* `HousingMarket.ttcAllocation`: each agent receives their favorite among the houses remaining at
  the start of the round in which they trade.

## Main statements

* `HousingMarket.remainingAgents_eq_empty`: the market is empty after at most `Fintype.card I`
  rounds.
* `HousingMarket.exitRound_lt_of_ttcAllocation_lt`: a house that an agent strictly prefers to their
  assigned house leaves in a strictly earlier round.
* `HousingMarket.isInStrictCore_ttcAllocation`: the allocation is in the strict core.
* `HousingMarket.isInCore_ttcAllocation`, `HousingMarket.isParetoEfficient_ttcAllocation`,
  `HousingMarket.individuallyRational_ttcAllocation`: the consequences of strict-core membership.

## Implementation notes

One cycle is removed per round, as in the source formalization, whereas the usual description
clears all current cycles at once. The starting agent of each round is chosen with
`Classical.choice`, so the definitions are noncomputable. The allocation is nevertheless
characterized without them, as the only one in the strict core (Roth and Postlewaite, 1977). That
result is in `MathEconLib.Matching.HousingMarket.StrictCoreUniqueness`. Strategy-proofness (Roth,
1982) is in `MathEconLib.Matching.HousingMarket.StrategyProofness`.

## References

* Lloyd Shapley and Herbert Scarf (1974), *On cores and indivisibility*, *Journal of Mathematical
  Economics* **1**(1), 23–37. The paper attributes the procedure to David Gale.
  [DOI: 10.1016/0304-4068(74)90033-0](https://doi.org/10.1016/0304-4068%2874%2990033-0).
* Alvin E. Roth and Andrew Postlewaite (1977), *Weak versus strong domination in a market with
  indivisible goods*, *Journal of Mathematical Economics* **4**(2), 131–137.
  [DOI: 10.1016/0304-4068(77)90004-0](https://doi.org/10.1016/0304-4068%2877%2990004-0).
* Alvin E. Roth (1982), *Incentive compatibility in a market with indivisible goods*, *Economics
  Letters* **9**(2), 127–132.
  [DOI: 10.1016/0165-1765(82)90003-9](https://doi.org/10.1016/0165-1765%2882%2990003-9).

## Provenance

Ported from
[top-trading-cycles-lean](https://github.com/Arthur742Ramos/top-trading-cycles-lean/tree/9fc2a2130983b494831f95b831b9cf28620cf556)
by the same authors, under the BSD 3-Clause License reproduced in
`MathEconLib/Matching/HousingMarket/LICENSE.top-trading-cycles-lean`. The source updates a pair of
remaining agents and partial assignment. Here the assignment is read off from the round in which
each agent leaves, and cycles use Mathlib's `Function.periodicPts`.

## Tags

top trading cycles, housing market, core, strict core, Pareto efficiency
-/

@[expose] public section

namespace MathEconLib.Matching.HousingMarket

open Function

universe u v

variable {I : Type u} {H : Type v} (mkt : HousingMarket I H)

/-! ## One round -/

section Round

variable (A : Finset I) (hA : A.Nonempty)

/-- Agent `i`'s favorite among the houses owned by the agents in `A`. Agent `i` need not belong
to `A`. -/
def favoriteHouse (i : I) : H :=
  letI := mkt.pref i
  (A.map mkt.endow.toEmbedding).max' (hA.map)

/-- The agent in `A` who owns agent `i`'s favorite among the houses owned by agents in `A`. -/
def pointsTo (i : I) : I :=
  mkt.endow.symm (mkt.favoriteHouse A hA i)

open scoped Classical in
/-- The cycle traded when the agents in `A` remain. Start at a chosen agent in `A` and follow the
pointers `mkt.pointsTo A hA`; the cycle consists of the agents reached who return to themselves. -/
noncomputable def tradingCycle : Finset I :=
  {i ∈ A | i ∈ periodicPts (mkt.pointsTo A hA) ∧ ∃ k, (mkt.pointsTo A hA)^[k] hA.choose = i}

@[simp]
theorem endow_pointsTo (i : I) : mkt.endow (mkt.pointsTo A hA i) = mkt.favoriteHouse A hA i :=
  mkt.endow.apply_symm_apply _

/-- Every agent points to an agent in `A`. -/
theorem pointsTo_mem (i : I) : mkt.pointsTo A hA i ∈ A := by
  let := mkt.pref i
  have hmem : mkt.favoriteHouse A hA i ∈ A.map mkt.endow.toEmbedding := Finset.max'_mem _ _
  obtain ⟨j, hj, h⟩ := Finset.mem_map.mp hmem
  have : mkt.pointsTo A hA i = j := mkt.endow.symm_apply_eq.mpr h.symm
  exact this ▸ hj

/-- An agent weakly prefers their favorite house to the house of any agent in `A`. -/
theorem le_favoriteHouse (i : I) {j : I} (hj : j ∈ A) :
    mkt.le i (mkt.endow j) (mkt.favoriteHouse A hA i) := by
  let := mkt.pref i
  exact (A.map mkt.endow.toEmbedding).le_max' _ (Finset.mem_map_of_mem _ hj)

/-- The trading cycle consists of the agents in `A` who lie on a pointer cycle and are reached by
following pointers from the chosen agent. -/
theorem mem_tradingCycle {i : I} :
    i ∈ mkt.tradingCycle A hA ↔ i ∈ A ∧ i ∈ periodicPts (mkt.pointsTo A hA) ∧
      ∃ k, (mkt.pointsTo A hA)^[k] hA.choose = i := by
  classical
  exact Finset.mem_filter

theorem tradingCycle_subset : mkt.tradingCycle A hA ⊆ A :=
  fun _ hi ↦ ((mkt.mem_tradingCycle A hA).mp hi).1

/-- Following pointers from the chosen agent reaches a cycle, so some agent trades. -/
theorem tradingCycle_nonempty : (mkt.tradingCycle A hA).Nonempty := by
  set f := mkt.pointsTo A hA with hf
  have hmem (k : ℕ) : f^[k] hA.choose ∈ A := by
    cases k with
    | zero => exact hA.choose_spec
    | succ k => rw [iterate_succ_apply']; exact mkt.pointsTo_mem A hA _
  obtain ⟨m, -, n, -, hne, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (fun k _ ↦ Finset.mem_coe.mpr (hmem k)) A.finite_toSet
  wlog hmn : m < n generalizing m n
  · exact this n m hne.symm heq.symm (by omega)
  refine ⟨f^[m] hA.choose, (mkt.mem_tradingCycle A hA).mpr ⟨hmem m, ?_, m, rfl⟩⟩
  refine mk_mem_periodicPts (n := n - m) (by omega) ?_
  rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hmn.le]
  exact heq.symm

/-- Pointers permute the trading cycle, so its members can all receive the houses they point
to. -/
theorem bijOn_pointsTo_tradingCycle :
    Set.BijOn (mkt.pointsTo A hA) (mkt.tradingCycle A hA) (mkt.tradingCycle A hA) := by
  set f := mkt.pointsTo A hA with hf
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨-, hp, k, hk⟩ := (mkt.mem_tradingCycle A hA).mp hi
    exact (mkt.mem_tradingCycle A hA).mpr ⟨mkt.pointsTo_mem A hA i, (bijOn_periodicPts f).mapsTo hp,
      k + 1, by rw [iterate_succ_apply', hk]⟩
  · exact (bijOn_periodicPts f).injOn.mono fun i hi ↦ ((mkt.mem_tradingCycle A hA).mp hi).2.1
  · intro i hi
    obtain ⟨hiA, ⟨n, hn, hp⟩, k, hk⟩ := (mkt.mem_tradingCycle A hA).mp hi
    have hfix : f (f^[n - 1] i) = i := by
      rw [← iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      exact hp
    refine ⟨f^[n - 1] i, (mkt.mem_tradingCycle A hA).mpr ⟨?_, ⟨n, hn, hp.apply_iterate _⟩,
      n - 1 + k, by rw [iterate_add_apply, hk]⟩, hfix⟩
    cases n - 1 with
    | zero => exact hiA
    | succ m => rw [iterate_succ_apply']; exact mkt.pointsTo_mem A hA _

/-- The trading cycle is a single cycle: following pointers from any member reaches every other
member. -/
theorem exists_iterate_pointsTo_eq {i j : I} (hi : i ∈ mkt.tradingCycle A hA)
    (hj : j ∈ mkt.tradingCycle A hA) : ∃ k, (mkt.pointsTo A hA)^[k] i = j := by
  obtain ⟨-, -, m, hm⟩ := (mkt.mem_tradingCycle A hA).mp hi
  obtain ⟨-, ⟨p, hp, hper⟩, n, hn⟩ := (mkt.mem_tradingCycle A hA).mp hj
  refine ⟨n + m * p - m, ?_⟩
  have hle : m ≤ n + m * p := (Nat.le_mul_of_pos_right m hp).trans (Nat.le_add_left _ _)
  rw [← hm, ← iterate_add_apply, Nat.sub_add_cancel hle, Nat.add_comm, iterate_add_apply, hn]
  exact hper.const_mul m

end Round

/-! ## Rounds and termination -/

variable [Fintype I]

open scoped Classical in
/-- The agents still in the market after `k` rounds. Each round removes one trading cycle, until
nobody remains. -/
noncomputable def remainingAgents : ℕ → Finset I
  | 0 => Finset.univ
  | k + 1 =>
    if h : (remainingAgents k).Nonempty then
      remainingAgents k \ mkt.tradingCycle (remainingAgents k) h
    else ∅

@[simp]
theorem remainingAgents_zero : mkt.remainingAgents 0 = Finset.univ := rfl

/-- An agent remains after round `k + 1` exactly when they remained before it and did not trade
in it. -/
theorem mem_remainingAgents_succ {k : ℕ} {i : I} :
    i ∈ mkt.remainingAgents (k + 1) ↔
      ∃ h : i ∈ mkt.remainingAgents k, i ∉ mkt.tradingCycle (mkt.remainingAgents k) ⟨i, h⟩ := by
  classical
  rw [remainingAgents]
  split_ifs with h
  · exact Finset.mem_sdiff.trans exists_prop.symm
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Agents who have left do not come back. -/
theorem antitone_remainingAgents : Antitone mkt.remainingAgents :=
  antitone_nat_of_succ_le fun _ _ hi ↦ (mkt.mem_remainingAgents_succ.mp hi).1

/-- At least one agent leaves in every round until the market is empty. -/
theorem card_remainingAgents_le (k : ℕ) :
    (mkt.remainingAgents k).card ≤ Fintype.card I - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases (mkt.remainingAgents k).eq_empty_or_nonempty with h | h
    · have : mkt.remainingAgents (k + 1) = ∅ :=
        Finset.subset_empty.mp (h ▸ mkt.antitone_remainingAgents k.le_succ)
      simp [this]
    · obtain ⟨i, hi⟩ := mkt.tradingCycle_nonempty _ h
      have hlt : (mkt.remainingAgents (k + 1)).card < (mkt.remainingAgents k).card :=
        Finset.card_lt_card <| Finset.ssubset_iff_of_subset
          (mkt.antitone_remainingAgents k.le_succ) |>.mpr
          ⟨i, mkt.tradingCycle_subset _ h hi, fun hi' ↦
            (mkt.mem_remainingAgents_succ.mp hi').2 hi⟩
      omega

/-- Termination: nobody remains after `Fintype.card I` rounds, or after any larger number. -/
theorem remainingAgents_eq_empty {k : ℕ} (hk : Fintype.card I ≤ k) :
    mkt.remainingAgents k = ∅ := by
  have := mkt.card_remainingAgents_le k
  exact Finset.card_eq_zero.mp (by omega)

private theorem exists_notMem_remainingAgents_succ (i : I) :
    {k | i ∉ mkt.remainingAgents (k + 1)}.Nonempty :=
  ⟨Fintype.card I, by simp [mkt.remainingAgents_eq_empty (Nat.le_succ _)]⟩

/-- The number of rounds completed before the one in which agent `i` trades. Agents who trade in
the first round have exit round `0`. -/
noncomputable def exitRound (i : I) : ℕ :=
  sInf {k | i ∉ mkt.remainingAgents (k + 1)}

/-- An agent remains after `k` rounds exactly when `k` is at most their exit round. -/
theorem mem_remainingAgents_iff {k : ℕ} {i : I} :
    i ∈ mkt.remainingAgents k ↔ k ≤ mkt.exitRound i := by
  constructor
  · intro hi
    by_contra! h
    exact Nat.sInf_mem (mkt.exists_notMem_remainingAgents_succ i)
      (mkt.antitone_remainingAgents h hi)
  · intro hk
    cases k with
    | zero => simp
    | succ k => exact not_not.mp (Nat.notMem_of_lt_sInf (Nat.lt_of_succ_le hk))

theorem mem_remainingAgents_exitRound (i : I) : i ∈ mkt.remainingAgents (mkt.exitRound i) :=
  mkt.mem_remainingAgents_iff.mpr le_rfl

/-- Every agent trades before `Fintype.card I` rounds are completed. -/
theorem exitRound_lt_card (i : I) : mkt.exitRound i < Fintype.card I := by
  by_contra! h
  simpa [mkt.remainingAgents_eq_empty le_rfl] using mkt.mem_remainingAgents_iff.mpr h

/-- The members of the cycle traded after `k` rounds are exactly the agents with exit round
`k`. -/
theorem mem_tradingCycle_remainingAgents_iff {k : ℕ} (h : (mkt.remainingAgents k).Nonempty)
    {i : I} : i ∈ mkt.tradingCycle (mkt.remainingAgents k) h ↔ mkt.exitRound i = k := by
  have hsucc := mkt.mem_remainingAgents_succ (k := k) (i := i)
  rw [mkt.mem_remainingAgents_iff] at hsucc
  constructor
  · intro hi
    have hk := mkt.mem_remainingAgents_iff.mp (mkt.tradingCycle_subset _ h hi)
    by_contra hne
    exact (hsucc.mp (by omega)).2 hi
  · rintro rfl
    by_contra hi
    have := hsucc.mpr ⟨mkt.mem_remainingAgents_exitRound i, hi⟩
    omega

/-! ## The allocation -/

/-- The agent whose house `i` receives: the one `i` points to in the round in which `i` trades. -/
noncomputable def ttcOwner (i : I) : I :=
  mkt.pointsTo (mkt.remainingAgents (mkt.exitRound i)) ⟨i, mkt.mem_remainingAgents_exitRound i⟩ i

/-- An agent trades in the same round as the agent whose house they receive. -/
theorem exitRound_ttcOwner (i : I) : mkt.exitRound (mkt.ttcOwner i) = mkt.exitRound i := by
  have h : (mkt.remainingAgents (mkt.exitRound i)).Nonempty :=
    ⟨i, mkt.mem_remainingAgents_exitRound i⟩
  rw [← mkt.mem_tradingCycle_remainingAgents_iff h]
  exact (mkt.bijOn_pointsTo_tradingCycle _ h).mapsTo
    ((mkt.mem_tradingCycle_remainingAgents_iff h).mpr rfl)

/-- No two agents receive the same agent's house. -/
theorem ttcOwner_injective : Injective mkt.ttcOwner := by
  intro i j hij
  have hround : mkt.exitRound i = mkt.exitRound j := by
    rw [← mkt.exitRound_ttcOwner i, hij, mkt.exitRound_ttcOwner]
  have h : (mkt.remainingAgents (mkt.exitRound i)).Nonempty :=
    ⟨i, mkt.mem_remainingAgents_exitRound i⟩
  refine (mkt.bijOn_pointsTo_tradingCycle _ h).injOn
    ((mkt.mem_tradingCycle_remainingAgents_iff h).mpr rfl)
    ((mkt.mem_tradingCycle_remainingAgents_iff h).mpr hround.symm) ?_
  simpa only [ttcOwner, ← hround] using hij

/-- The top trading cycles allocation. Each agent receives their favorite among the houses that
remain at the start of the round in which they trade. -/
noncomputable def ttcAllocation : I ≃ H :=
  (Equiv.ofBijective mkt.ttcOwner (Finite.injective_iff_bijective.mp mkt.ttcOwner_injective)).trans
    mkt.endow

theorem ttcAllocation_apply (i : I) : mkt.ttcAllocation i = mkt.endow (mkt.ttcOwner i) := rfl

/-- Each agent receives their favorite among the houses remaining in their exit round. -/
theorem ttcAllocation_eq_favoriteHouse (i : I) :
    mkt.ttcAllocation i = mkt.favoriteHouse (mkt.remainingAgents (mkt.exitRound i))
      ⟨i, mkt.mem_remainingAgents_exitRound i⟩ i :=
  mkt.endow_pointsTo _ _ i

/-- An agent weakly prefers their assigned house to the house of any agent who trades in the same
round or later. -/
theorem le_ttcAllocation {i j : I} (h : mkt.exitRound i ≤ mkt.exitRound j) :
    mkt.le i (mkt.endow j) (mkt.ttcAllocation i) := by
  rw [ttcAllocation_eq_favoriteHouse]
  exact mkt.le_favoriteHouse _ _ i (mkt.mem_remainingAgents_iff.mpr h)

/-- Removal order: if an agent strictly prefers `j`'s house to their assigned house, then `j`
trades, and that house leaves, in a strictly earlier round. -/
theorem exitRound_lt_of_ttcAllocation_lt {i j : I}
    (h : mkt.lt i (mkt.ttcAllocation i) (mkt.endow j)) : mkt.exitRound j < mkt.exitRound i := by
  by_contra! hij
  exact mkt.not_lt_iff_le.mpr (mkt.le_ttcAllocation hij) h

/-! ## Strict-core membership and its consequences -/

/-- With finitely many agents, the top trading cycles allocation is in the strict core. In a
reassignment that hurts no member of a coalition, each member receives their top trading cycles
house; this follows by induction on exit rounds. -/
theorem isInStrictCore_ttcAllocation : mkt.IsInStrictCore mkt.ttcAllocation := by
  rintro S - y hy ⟨hle, j, hj, hlt⟩
  have key (k : ℕ) : ∀ i ∈ S, mkt.exitRound i = k → y i = mkt.ttcAllocation i := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi hik
      obtain ⟨s, hs, hsy⟩ := hy.mapsTo hi
      rcases le_or_gt (mkt.exitRound i) (mkt.exitRound s) with h | h
      · let := mkt.pref i
        exact le_antisymm (hsy ▸ mkt.le_ttcAllocation h) (hle i hi)
      -- Otherwise `s` left earlier, and an earlier trader in `S` already receives its house.
      · exfalso
        let T : Set I := {t | t ∈ S ∧ mkt.exitRound t < k}
        have hyT (t : I) (ht : t ∈ T) : y t = mkt.endow (mkt.ttcOwner t) := ih _ ht.2 t ht.1 rfl
        have hT : Set.MapsTo mkt.ttcOwner T T := by
          intro t ht
          obtain ⟨r, hr, hrt⟩ := hy.mapsTo ht.1
          have hrt : r = mkt.ttcOwner t := mkt.endow.injective (hrt.trans (hyT t ht))
          exact ⟨hrt ▸ hr, (mkt.exitRound_ttcOwner t).trans_lt ht.2⟩
        obtain ⟨t, ht, hts⟩ := ((T.toFinite.injOn_iff_bijOn_of_mapsTo hT).mp
          mkt.ttcOwner_injective.injOn).surjOn ⟨hs, hik ▸ h⟩
        have hti : t = i := hy.injOn ht.1 hi (by rw [hyT t ht, hts, hsy])
        exact absurd ht.2 (by rw [hti, hik]; exact lt_irrefl k)
  let := mkt.pref j
  exact lt_irrefl (mkt.ttcAllocation j) (key _ j hj rfl ▸ hlt)

/-- With finitely many agents, the top trading cycles allocation is in the core. -/
theorem isInCore_ttcAllocation : mkt.IsInCore mkt.ttcAllocation :=
  mkt.isInStrictCore_ttcAllocation.isInCore

/-- With finitely many agents, the top trading cycles allocation is Pareto efficient. -/
theorem isParetoEfficient_ttcAllocation : mkt.IsParetoEfficient mkt.ttcAllocation :=
  mkt.isInStrictCore_ttcAllocation.isParetoEfficient

/-- With finitely many agents, every agent weakly prefers their top trading cycles house to their
endowment. -/
theorem individuallyRational_ttcAllocation : mkt.IndividuallyRational mkt.ttcAllocation :=
  mkt.isInStrictCore_ttcAllocation.individuallyRational

end MathEconLib.Matching.HousingMarket
