/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ScoringRule.Basic
public import MathEconLib.ScoringRule.Affine
public import MathEconLib.ScoringRule.Brier
public import MathEconLib.ScoringRule.Finite
public import MathEconLib.ScoringRule.Market

/-!
# Real-valued scoring rules

Integrable expected reward, propriety, strict propriety, and regret. On finite discrete outcome
spaces, weighted sums characterize propriety, and the Brier reward is strictly proper.
-/
