/-
Copyright (c) 2026 Scott Duke Kominers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Duke Kominers
-/
module

import MathEconLib.Choice
import Lean

/-!
Public choice interfaces must remain usable on their own. The environment check
catches transitive imports of matching theory and revealed preference.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for entry in env.header.modules do
    if (`MathEconLib.Matching).isPrefixOf entry.module then
      logError m!"Choice imports the matching layer through {entry.module}."
    if (`MathEconLib.Choice.RevealedPreference).isPrefixOf entry.module ||
        (`MathEconLib.RevealedPreference).isPrefixOf entry.module then
      logError m!"Choice imports revealed preference through {entry.module}."

namespace MathEconLibTest.Choice

open MathEconLib.Choice

example {α : Type*} (C : ChoiceFunction α) :
    ChoiceFunction.substituteHullClosure C = C.substituteHull := rfl

example {α : Type*} (C : ChoiceFunction α) :
    ChoiceFunction.substituteHullClosure.IsClosed C ↔ C.Substitutable := Iff.rfl

example {α β : Type*} (e : α ↪ β) :
    ChoiceFunction α ↪o ChoiceFunction β := ChoiceFunction.mapOrderEmbedding e

example {α : Type*} [DecidableEq α] (pref : LinearOrder (Option α)) (A : Finset α) :
    letI := pref
    IsGreatest (ChoiceFunction.optionMenu A : Set (Option α))
      (ChoiceFunction.bestOption pref A) :=
  ChoiceFunction.isGreatest_bestOption pref A

end MathEconLibTest.Choice
