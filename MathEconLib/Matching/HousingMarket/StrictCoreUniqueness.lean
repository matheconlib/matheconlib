/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Matching.HousingMarket.TopTradingCycles

/-!
# Uniqueness of the strict core

In a housing market with finitely many agents and strict preferences, the strict core contains
exactly one allocation, the one found by top trading cycles (Roth and Postlewaite, 1977).

The proof follows the rounds of the procedure. Suppose a strict-core allocation `x` agrees with
top trading cycles for everyone who trades before round `k`. The houses of those agents are then
taken, so an agent who trades in round `k` cannot receive a better house under `x` than under top
trading cycles. The agents who trade in round `k` can also bring about their top trading cycles
houses on their own. They would weakly block `x` unless `x` gave each of them that house.

## Main statements

* `HousingMarket.isInStrictCore_iff_eq_ttcAllocation`: with finitely many agents, an allocation is
  in the strict core exactly when it is the top trading cycles allocation.
* `HousingMarket.existsUnique_isInStrictCore`: with finitely many agents, exactly one allocation is
  in the strict core.
* `HousingMarket.IsInStrictCore.eq_ttcAllocation_of_exitRound_lt`: the same conclusion for the
  agents who trade in the first `n` rounds, when only their preferences are known.

## Implementation notes

`HousingMarket.ttcAllocation` fixes the starting agent of each round by a classical choice. The
defining property of the strict core does not mention that choice, so the characterization
identifies the allocation without reference to it.

## References

* Alvin E. Roth and Andrew Postlewaite (1977), *Weak versus strong domination in a market with
  indivisible goods*, *Journal of Mathematical Economics* **4**(2), 131–137.
  [DOI: 10.1016/0304-4068(77)90004-0](https://doi.org/10.1016/0304-4068%2877%2990004-0).
* Lloyd Shapley and Herbert Scarf (1974), *On cores and indivisibility*, *Journal of Mathematical
  Economics* **1**(1), 23–37. The paper attributes the procedure to David Gale.
  [DOI: 10.1016/0304-4068(74)90033-0](https://doi.org/10.1016/0304-4068%2874%2990033-0).

## Provenance

Adapted from `ttcUniqueStrictCore` in
[top-trading-cycles-lean](https://github.com/Arthur742Ramos/top-trading-cycles-lean/tree/9fc2a2130983b494831f95b831b9cf28620cf556)
by the same authors, under the BSD 3-Clause License reproduced in
`MathEconLib/Matching/HousingMarket/LICENSE.top-trading-cycles-lean`. The source states the
result for bijections of `Fin n`. The version for a second market that agrees on the early traders
is added here, because strategy-proofness uses it.

## Tags

strict core, uniqueness, top trading cycles, housing market
-/

@[expose] public section

namespace MathEconLib.Matching.HousingMarket

universe u v

variable {I : Type u} {H : Type v} [Fintype I] (mkt : HousingMarket I H)

/-- The agents who trade in the round with index `k` obtain their top trading cycles houses by
reallocating the houses they own. The statement also holds for a round in which nobody trades. -/
theorem isReassignment_ttcAllocation (k : ℕ) :
    mkt.IsReassignment {i | mkt.exitRound i = k} mkt.ttcAllocation := by
  have hmaps : Set.MapsTo mkt.ttcOwner {i | mkt.exitRound i = k} {i | mkt.exitRound i = k} :=
    fun i hi ↦ (mkt.exitRound_ttcOwner i).trans hi
  have hbij := ((Set.toFinite {i | mkt.exitRound i = k}).injOn_iff_bijOn_of_mapsTo hmaps).mp
    mkt.ttcOwner_injective.injOn
  exact (mkt.endow.injective.injOn.bijOn_image).comp hbij

variable {mkt}

/-- Suppose `mkt'` has the same endowment as `mkt`, and the same preferences for every agent who
trades in the first `n` rounds of top trading cycles in `mkt`. With finitely many agents, every
strict-core allocation of `mkt'` gives those agents their top trading cycles houses in `mkt`. The
preferences of the other agents in `mkt'` are arbitrary. -/
theorem IsInStrictCore.eq_ttcAllocation_of_exitRound_lt {mkt' : HousingMarket I H} {x : I ≃ H}
    (hx : mkt'.IsInStrictCore x) (hendow : mkt'.endow = mkt.endow) {n : ℕ}
    (hpref : ∀ i, mkt.exitRound i < n → mkt'.pref i = mkt.pref i) {i : I}
    (hi : mkt.exitRound i < n) : x i = mkt.ttcAllocation i := by
  induction hk : mkt.exitRound i using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    have hle (j : I) (hj : mkt.exitRound j = mkt.exitRound i) :
        mkt.le j (x j) (mkt.ttcAllocation j) := by
      obtain ⟨s, hs⟩ := mkt.endow.surjective (x j)
      rw [← hs]
      refine mkt.le_ttcAllocation (not_lt.mp fun hlt ↦ ?_)
      obtain ⟨t, ht⟩ := mkt.ttcAllocation.surjective (x j)
      have hts : mkt.ttcOwner t = s := mkt.endow.injective (ht.trans hs.symm)
      have hround : mkt.exitRound t < mkt.exitRound j := by
        rwa [← mkt.exitRound_ttcOwner t, hts]
      have hxt : x t = x j := (ih _ (hj ▸ hround) (by omega) rfl).trans ht
      exact hround.ne (congrArg mkt.exitRound (x.injective hxt))
    by_contra hne
    refine hx {j | mkt.exitRound j = mkt.exitRound i} ⟨i, rfl⟩ mkt.ttcAllocation ?_
      ⟨fun j hj ↦ ?_, i, rfl, ?_⟩
    · rw [IsReassignment, hendow]
      exact mkt.isReassignment_ttcAllocation _
    · rw [HousingMarket.le, hpref j (hj.trans_lt hi)]
      exact hle j hj
    · rw [HousingMarket.lt, hpref i hi]
      let := mkt.pref i
      exact lt_of_le_of_ne (hle i rfl) hne

/-- With finitely many agents, every strict-core allocation is the top trading cycles
allocation. -/
theorem IsInStrictCore.eq_ttcAllocation {x : I ≃ H} (hx : mkt.IsInStrictCore x) :
    x = mkt.ttcAllocation :=
  Equiv.ext fun i ↦ hx.eq_ttcAllocation_of_exitRound_lt rfl (fun _ _ ↦ rfl)
    (mkt.exitRound_lt_card i)

variable (mkt)

/-- With finitely many agents, an allocation is in the strict core exactly when it is the top
trading cycles allocation. -/
theorem isInStrictCore_iff_eq_ttcAllocation {x : I ≃ H} :
    mkt.IsInStrictCore x ↔ x = mkt.ttcAllocation :=
  ⟨IsInStrictCore.eq_ttcAllocation, fun h ↦ h ▸ mkt.isInStrictCore_ttcAllocation⟩

omit [Fintype I] in
/-- With finitely many agents, exactly one allocation is in the strict core. -/
theorem existsUnique_isInStrictCore [Finite I] : ∃! x : I ≃ H, mkt.IsInStrictCore x := by
  have := Fintype.ofFinite I
  exact ⟨mkt.ttcAllocation, mkt.isInStrictCore_ttcAllocation, fun _ hx ↦ hx.eq_ttcAllocation⟩

end MathEconLib.Matching.HousingMarket
