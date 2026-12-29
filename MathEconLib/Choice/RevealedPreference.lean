/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RevealedPreference.Afriat
public import MathEconLib.Choice.RevealedPreference.AfriatGeometry
public import MathEconLib.Choice.RevealedPreference.Basic
public import MathEconLib.Choice.RevealedPreference.Choice
public import MathEconLib.Choice.RevealedPreference.Equilibrium
public import MathEconLib.Choice.RevealedPreference.EquilibriumAlternative
public import MathEconLib.Choice.RevealedPreference.EquilibriumAxiom
public import MathEconLib.Choice.RevealedPreference.EquilibriumBounds
public import MathEconLib.Choice.RevealedPreference.EquilibriumElimination
public import MathEconLib.Choice.RevealedPreference.EquilibriumWelfare
public import MathEconLib.Choice.RevealedPreference.GARP
public import MathEconLib.Choice.RevealedPreference.LocalNonsatiation
public import MathEconLib.Choice.RevealedPreference.WGARP

/-!
# Finite revealed preference

Afriat's theorem connects GARP, positive-multiplier Afriat inequalities, and a continuous,
concave, strictly increasing utility rationalization of finite observations. The rationalizing
utility is an explicit finite lower envelope of affine functions. The choice interface embeds
observed utility maximization in the library's existing `ChoiceFunction` API.

`AfriatGeometry` contains the certificate definitions and affine-envelope construction,
independently of GARP. `GARP` constructs certificates from the revealed-preference graph;
`Afriat` combines these ingredients into the economic equivalences.

`Equilibrium` applies finite Afriat consumer by consumer to latent market-clearing
allocations, characterizing exchange-equilibrium rationalization by joint certificates.
`LocalNonsatiation` supplies ordinary utility-maximization necessity and budget exhaustion.
`EquilibriumElimination` characterizes the same market observations by a finite ordinal
disjunction of fully eliminated observable inequalities, using the generic mixed
weak/strict elimination in `ForMathlib.LinearInequalities`. `EquilibriumWelfare`
retains the certified allocation and proves the classical reciprocal-multiplier
welfare maximization and Pareto-efficiency implication.
`WGARP` reuses finite Afriat on each pair of observations to characterize WGARP by
continuous, strictly increasing, sign-asymmetric numerical preferences and finite
coherent coalitional multi-utility. Its choice interface accommodates cyclic preferences.

See the leaf modules for hypotheses, sources, and proof provenance, and
`MathEconLibExamples.Choice.RevealedPreference` for checked applications.
-/
