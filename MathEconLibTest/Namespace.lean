/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
import MathEconLib
import Lean

/-!
Compile-time checks for the intended public namespace.

The environment check covers declarations from the imported `MathEconLib` modules, including future
modules added to the generated root import. Lean's internal and reserved generated names are
excluded, and `ForMathlib` declarations retain their Mathlib-style names. The explicit checks below
also pin representative public names.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for moduleIdx in [:env.header.modules.size] do
    let moduleName := env.header.modules[moduleIdx]!.module
    if moduleName.getRoot != `MathEconLib ||
        (`MathEconLib.ForMathlib).isPrefixOf moduleName then
      continue
    for name in env.header.moduleData[moduleIdx]!.constNames do
      unless name.isInternal || isReservedName env name || name.getRoot == `MathEconLib do
        logError m!"Declaration {name} from {moduleName} must be in the MathEconLib namespace."

#check MathEconLib.Mechanism
#check MathEconLib.Mechanism.DirectMechanism
#check MathEconLib.Mechanism.Auctions.AllPurchaseSpec
#check MathEconLib.Auction
#check MathEconLib.Auction.Affiliation.Affiliated
#check MathEconLib.BidderProblem
#check MathEconLib.SingleParameterProblem
#check MathEconLib.SingleParameterProblem.revelation_principle
#check MathEconLib.ValueDistribution
#check MathEconLib.ValueDistribution.uniformInterval
#check MathEconLib.ValueDistribution.uniformOptimalPrice
#check MathEconLib.GameTheory.StrategicGame
#check MathEconLib.GameTheory.OutcomeGame
#check MathEconLib.AllPurchase.welfare_decomposition
#check MathEconLib.LinearScarcityAuction
#check MathEconLib.QuadraticCostProblem
#check MathEconLib.LinearCostProblem
#check MathEconLib.InteriorRegimeProblem
#check MathEconLib.orderStatistics
#check MathEconLib.OrderStatisticsSetup

-- Exercise the public block theorem and its singleton specialization from the root import.
open MathEconLib.Auction.Affiliation in
example {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ))) (hg : Monotone g)
    (i : Fin n) {s t : ℝ} (hst : s ≤ t)
    (hs : (S.filter fun x ↦ x i = s).Nonempty) (ht : (S.filter fun x ↦ x i = t).Nonempty) :
    condExpSlice f g S i s ≤ condExpSlice f g S i t := by
  have hs' : (signalBlockSlice S {i} (fun _ ↦ s)).Nonempty := by simpa using hs
  have ht' : (signalBlockSlice S {i} (fun _ ↦ t)).Nonempty := by simpa using ht
  simpa only [condExpSlice, signalBlockSlice_singleton] using
    (monotoneOn_condExpOn_signalBlockSlice_of_affiliated hf hpos hsub hg (I := {i}))
      hs' ht' (fun _ ↦ hst)
