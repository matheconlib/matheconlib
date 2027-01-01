/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

import MathEconLib.Pricing.SingleParameter
import Lean

/-!
# Standalone import of single-parameter problems

The deterministic API can be used without loading the value-distribution layer.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for entry in env.header.modules do
    if (`MathEconLib.Pricing.ValueDistribution).isPrefixOf entry.module ||
        (`MathEconLib.ValueDistribution).isPrefixOf entry.module then
      logError m!"SingleParameter imports value distributions through {entry.module}."

example {Action : Type*} (P : MathEconLib.SingleParameterProblem Action) :
    P.reduce.HasIdentityStrategy :=
  P.reduce_hasIdentityStrategy
