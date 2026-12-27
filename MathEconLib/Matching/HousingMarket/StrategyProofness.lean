/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.Matching.HousingMarket.TopTradingCycles
public import MathEconLib.Mechanism.Core.DeterministicIC
import MathEconLib.Matching.HousingMarket.StrictCoreUniqueness

/-!
# Top trading cycles is strategy-proof

Fix the endowment and let every agent report a strict ranking of houses. Run top trading cycles on
the reports. With finitely many agents, truthful reporting is a dominant strategy (Roth, 1982):
whatever the others report, no agent receives a house they truly prefer by misreporting.

Suppose agent `i` gained from a misreport. When `i` is truthful, the better house leaves in a
strictly earlier round than `i`, so another agent who trades in that round receives it. After the
misreport the allocation is in the strict core of the reported market, where the agents who trade
that early have the same preferences as before. By the uniqueness argument they still receive the
same houses, so the better house does not go to `i`.

## Main definitions

* `HousingMarket.ttcMechanism`: top trading cycles as a direct mechanism with a fixed endowment,
  strict rankings as reports, and zero transfers.

## Main statements

* `HousingMarket.ttcAllocation_le_of_pref_eq`: changing one agent's preferences does not lead top
  trading cycles to a house that this agent strictly preferred under the original ones.
* `HousingMarket.isDSICWith_ttcMechanism`: truthful reporting is dominant in the sense of
  `Mechanism.IsDSICWith`, when each agent compares the houses received by their true ranking.

## Scope

Only unilateral misreports are covered, not joint misreports by a coalition.

## References

* Alvin E. Roth (1982), *Incentive compatibility in a market with indivisible goods*, *Economics
  Letters* **9**(2), 127–132.
  [DOI: 10.1016/0165-1765(82)90003-9](https://doi.org/10.1016/0165-1765%2882%2990003-9).
* Lloyd Shapley and Herbert Scarf (1974), *On cores and indivisibility*, *Journal of Mathematical
  Economics* **1**(1), 23–37. The paper attributes the procedure to David Gale.
  [DOI: 10.1016/0304-4068(74)90033-0](https://doi.org/10.1016/0304-4068%2874%2990033-0).

## Provenance

Adapted from `ttcStrategyproof` in
[top-trading-cycles-lean](https://github.com/Arthur742Ramos/top-trading-cycles-lean/tree/9fc2a2130983b494831f95b831b9cf28620cf556)
by the same authors, under the BSD 3-Clause License reproduced in
`MathEconLib/Matching/HousingMarket/LICENSE.top-trading-cycles-lean`. The source states the
result for `Fin n`, with its own strategy-proofness predicate. Here it uses the library's
mechanisms.

## Tags

strategy-proofness, dominant strategies, top trading cycles, housing market
-/

@[expose] public section

namespace MathEconLib.Matching.HousingMarket

open Mechanism (Profile)

universe u v

variable {I : Type u} {H : Type v} [Fintype I]

/-- Suppose `mkt` and `mkt'` have finitely many agents and the same endowment, and differ at most in
the preferences of agent `i`. Under the preferences in `mkt`, agent `i` weakly prefers their top
trading cycles house in `mkt` to the one in `mkt'`. -/
theorem ttcAllocation_le_of_pref_eq {mkt mkt' : HousingMarket I H}
    (hendow : mkt'.endow = mkt.endow) {i : I} (hpref : ∀ j, j ≠ i → mkt'.pref j = mkt.pref j) :
    mkt.le i (mkt'.ttcAllocation i) (mkt.ttcAllocation i) := by
  rw [← mkt.not_lt_iff_le]
  intro hlt
  obtain ⟨t, ht⟩ := mkt.ttcAllocation.surjective (mkt'.ttcAllocation i)
  have hround : mkt.exitRound t < mkt.exitRound i := by
    rw [← mkt.exitRound_ttcOwner t]
    exact mkt.exitRound_lt_of_ttcAllocation_lt (by rwa [← mkt.ttcAllocation_apply, ht])
  have hsame : mkt'.ttcAllocation t = mkt.ttcAllocation t :=
    mkt'.isInStrictCore_ttcAllocation.eq_ttcAllocation_of_exitRound_lt hendow
      (fun j hj ↦ hpref j (by rintro rfl; exact hj.false)) hround
  exact hround.ne (congrArg _ (mkt'.ttcAllocation.injective (hsame.trans ht)))

/-- Top trading cycles as a direct mechanism among finitely many agents. The endowment is fixed,
each agent reports a strict ranking of houses, and no money changes hands. -/
noncomputable def ttcMechanism (endow : I ≃ H) :
    Mechanism.DirectMechanism I (fun _ ↦ LinearOrder H) (I ≃ H) where
  outcome reports := (⟨endow, reports⟩ : HousingMarket I H).ttcAllocation
  transfer _ _ := 0

@[simp]
theorem ttcMechanism_outcome (endow : I ≃ H) (reports : Profile fun _ : I ↦ LinearOrder H) :
    (ttcMechanism endow).outcome reports =
      (⟨endow, reports⟩ : HousingMarket I H).ttcAllocation := rfl

@[simp]
theorem ttcMechanism_transfer (endow : I ≃ H) (i : I)
    (reports : Profile fun _ : I ↦ LinearOrder H) :
    (ttcMechanism endow).transfer i reports = 0 := rfl

/-- With finitely many agents, truthful reporting is a dominant strategy in top trading cycles. For
any reports by the others, agent `i` weakly prefers, by their true ranking `θ i`, the house received
when reporting `θ i` to the house received under any other report. -/
theorem isDSICWith_ttcMechanism [DecidableEq I] (endow : I ≃ H) :
    (ttcMechanism endow).IsDSICWith
      (fun i θ c d ↦ (⟨endow, θ⟩ : HousingMarket I H).le i (c.1 i) (d.1 i))
      (fun _ ↦ id) := by
  rw [Mechanism.isDSICWith_iff]
  intro θ i reports
  have h := ttcAllocation_le_of_pref_eq (mkt := ⟨endow, Function.update reports i (θ i)⟩)
    (mkt' := ⟨endow, reports⟩) rfl (i := i)
    fun j hj ↦ (Function.update_of_ne hj _ _).symm
  change (Function.update reports i (θ i) i).le _ _ at h
  rwa [Function.update_self] at h

end MathEconLib.Matching.HousingMarket
