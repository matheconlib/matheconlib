/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
  Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module  -- shake: keep-all

public import MathEconLib.ComparativeStatics.ContingencyReserve
public import MathEconLib.ComparativeStatics.FlexibleProtection
public import MathEconLib.ComparativeStatics.IndustrialResilience
public import MathEconLib.ComparativeStatics.MilgromShannon
public import MathEconLib.ComparativeStatics.ProtectionTiming
public import MathEconLib.ComparativeStatics.RobustResilience
public import MathEconLib.ComparativeStatics.StrategicProtection
public import MathEconLib.ComparativeStatics.ThresholdCascade
public import MathEconLib.ComparativeStatics.Topkis

/-!
# Monotone comparative statics

`MilgromShannon` characterizes when the maximizers of a parameterized preference rise in the
strong set order as the parameter and the feasible set rise (Milgrom and Shannon, 1994,
Theorem 4). `Topkis` derives its ordinal conditions from the cardinal conditions of
supermodularity and increasing differences. `ThresholdCascade` characterizes full adoption
under monotone participation incentives in a finite market.
-/
