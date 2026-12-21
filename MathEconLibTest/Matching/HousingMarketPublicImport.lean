/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Matching

/-!
# Public housing market interface

Import only the matching umbrella. The definitions and the relations between solution concepts are
pinned for arbitrary agent and house types. The top trading cycles statements add only `Fintype I`.
-/

@[expose] public section

namespace MathEconLibTest.Matching.HousingMarketPublicImport

open MathEconLib.Matching MathEconLib.Preferences MathEconLib.Welfare Function

universe u v

variable {I : Type u} {H : Type v} (mkt : HousingMarket I H) (x y : I ≃ H)

section Definitions

example (endow : I ≃ H) (pref : I → LinearOrder H) : HousingMarket I H := ⟨endow, pref⟩

example (i : I) (a b : H) : mkt.lt i a b ↔ (mkt.pref i).lt a b := Iff.rfl

example (i : I) (a b : H) : mkt.le i a b ↔ (mkt.pref i).le a b := Iff.rfl

example (i : I) (a b : H) : ¬mkt.lt i b a ↔ mkt.le i a b := mkt.not_lt_iff_le

example (i : I) (a b : H) (h : mkt.lt i a b) : mkt.le i a b := h.le

example (S : Set I) (z : I → H) :
    mkt.IsReassignment S z ↔ Set.BijOn z S (mkt.endow '' S) := Iff.rfl

example : mkt.IsInCore x ↔ ∀ S : Set I, S.Nonempty → ∀ z : I → H,
    Set.BijOn z S (mkt.endow '' S) → ¬∀ i ∈ S, mkt.lt i (x i) (z i) := Iff.rfl

example : mkt.IsInStrictCore x ↔ ∀ S : Set I, S.Nonempty → ∀ z : I → H,
    Set.BijOn z S (mkt.endow '' S) →
      ¬((∀ i ∈ S, mkt.le i (x i) (z i)) ∧ ∃ i ∈ S, mkt.lt i (x i) (z i)) := Iff.rfl

example : mkt.IndividuallyRational x ↔ ∀ i, mkt.le i (mkt.endow i) (x i) := Iff.rfl

example (i : I) : CompletePreference (I ≃ H) := mkt.allocationPreference i

example (i : I) : (mkt.allocationPreference i).le x y ↔ mkt.le i (x i) (y i) :=
  mkt.allocationPreference_le i x y

example (i : I) : (mkt.allocationPreference i).lt x y ↔ mkt.lt i (x i) (y i) :=
  mkt.allocationPreference_lt i x y

example : mkt.IsParetoEfficient x ↔
    IsParetoEfficient (fun i ↦ (mkt.allocationPreference i).toPreference) Set.univ x := Iff.rfl

example : mkt.IsParetoEfficient x ↔
    ∀ z : I ≃ H, ¬((∀ i, mkt.le i (x i) (z i)) ∧ ∃ i, mkt.lt i (x i) (z i)) :=
  mkt.isParetoEfficient_iff x

end Definitions

section Relations

example (hx : mkt.IsInStrictCore x) : mkt.IsInCore x := hx.isInCore

example (hx : mkt.IsInCore x) : mkt.IndividuallyRational x := hx.individuallyRational

example (hx : mkt.IsInStrictCore x) : mkt.IndividuallyRational x := hx.individuallyRational

example (hx : mkt.IsInStrictCore x) : mkt.IsParetoEfficient x := hx.isParetoEfficient

end Relations

section Round

variable (A : Finset I) (hA : A.Nonempty) (i j : I)

example : H := mkt.favoriteHouse A hA i

example : mkt.endow (mkt.pointsTo A hA i) = mkt.favoriteHouse A hA i := mkt.endow_pointsTo A hA i

example : mkt.pointsTo A hA i ∈ A := mkt.pointsTo_mem A hA i

example (hj : j ∈ A) : mkt.le i (mkt.endow j) (mkt.favoriteHouse A hA i) :=
  mkt.le_favoriteHouse A hA i hj

example : i ∈ mkt.tradingCycle A hA ↔ i ∈ A ∧ i ∈ periodicPts (mkt.pointsTo A hA) ∧
    ∃ k, (mkt.pointsTo A hA)^[k] hA.choose = i :=
  mkt.mem_tradingCycle A hA

example : mkt.tradingCycle A hA ⊆ A := mkt.tradingCycle_subset A hA

example : (mkt.tradingCycle A hA).Nonempty := mkt.tradingCycle_nonempty A hA

example : Set.BijOn (mkt.pointsTo A hA) (mkt.tradingCycle A hA) (mkt.tradingCycle A hA) :=
  mkt.bijOn_pointsTo_tradingCycle A hA

example (hi : i ∈ mkt.tradingCycle A hA) (hj : j ∈ mkt.tradingCycle A hA) :
    ∃ k, (mkt.pointsTo A hA)^[k] i = j :=
  mkt.exists_iterate_pointsTo_eq A hA hi hj

end Round

section TopTradingCycles

variable [Fintype I] (i j : I) (k : ℕ)

example : mkt.remainingAgents 0 = Finset.univ := mkt.remainingAgents_zero

example : i ∈ mkt.remainingAgents (k + 1) ↔
    ∃ h : i ∈ mkt.remainingAgents k, i ∉ mkt.tradingCycle (mkt.remainingAgents k) ⟨i, h⟩ :=
  mkt.mem_remainingAgents_succ

example : Antitone mkt.remainingAgents := mkt.antitone_remainingAgents

example : (mkt.remainingAgents k).card ≤ Fintype.card I - k := mkt.card_remainingAgents_le k

example (hk : Fintype.card I ≤ k) : mkt.remainingAgents k = ∅ := mkt.remainingAgents_eq_empty hk

example : i ∈ mkt.remainingAgents k ↔ k ≤ mkt.exitRound i := mkt.mem_remainingAgents_iff

example : i ∈ mkt.remainingAgents (mkt.exitRound i) := mkt.mem_remainingAgents_exitRound i

example : mkt.exitRound i < Fintype.card I := mkt.exitRound_lt_card i

example (h : (mkt.remainingAgents k).Nonempty) :
    i ∈ mkt.tradingCycle (mkt.remainingAgents k) h ↔ mkt.exitRound i = k :=
  mkt.mem_tradingCycle_remainingAgents_iff h

example : mkt.exitRound (mkt.ttcOwner i) = mkt.exitRound i := mkt.exitRound_ttcOwner i

example : Injective mkt.ttcOwner := mkt.ttcOwner_injective

noncomputable example : I ≃ H := mkt.ttcAllocation

example : mkt.ttcAllocation i = mkt.endow (mkt.ttcOwner i) := mkt.ttcAllocation_apply i

example : mkt.ttcAllocation i = mkt.favoriteHouse (mkt.remainingAgents (mkt.exitRound i))
    ⟨i, mkt.mem_remainingAgents_exitRound i⟩ i :=
  mkt.ttcAllocation_eq_favoriteHouse i

example (h : mkt.exitRound i ≤ mkt.exitRound j) :
    mkt.le i (mkt.endow j) (mkt.ttcAllocation i) :=
  mkt.le_ttcAllocation h

example : mkt.IsInStrictCore mkt.ttcAllocation := mkt.isInStrictCore_ttcAllocation

example : mkt.IsInCore mkt.ttcAllocation := mkt.isInCore_ttcAllocation

example : mkt.IsParetoEfficient mkt.ttcAllocation := mkt.isParetoEfficient_ttcAllocation

example : mkt.IndividuallyRational mkt.ttcAllocation := mkt.individuallyRational_ttcAllocation

end TopTradingCycles

end MathEconLibTest.Matching.HousingMarketPublicImport
