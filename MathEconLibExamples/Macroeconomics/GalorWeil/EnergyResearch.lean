/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A licensed energy innovation with costly research and deployment

One laboratory can undertake one project. Effort is the discovery probability.
Conditional on discovery, a fraction `pass` of designs qualify for deployment.
An accepted design can replace a share of a fixed electricity service. Its
two-period license earns the second rent only if a rival has yet to displace it.
Obsolescence ends exclusivity, leaving technical knowledge available.

We use a finite-horizon variant of the research-rent mechanism in
[Aghion and Howitt (1992)](https://doi.org/10.2307/2951599).
The qualification procedure, technology menu and physical pressure are additions.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy

structure Project where
  saving : ℝ
  avoided : ℝ
  installation : ℝ
  pass : ℝ
  labor : ℝ
  productivity : ℝ
  footprint : ℝ

structure Market where
  price : ℝ
  discount : ℝ
  displacement : ℝ

structure Admissible (m : Market) (j : Project) : Prop where
  price : 0 ≤ m.price
  discount : UnitChoice m.discount
  displacement : UnitChoice m.displacement
  avoided : 0 ≤ j.avoided
  installation : 0 < j.installation
  pass : UnitChoice j.pass
  labor : 0 < j.labor
  productivity : 0 < j.productivity
  footprint : 0 ≤ j.footprint

def horizon (m : Market) := 1 + m.discount * (1 - m.displacement)
def margin (m : Market) (j : Project) := j.saving + m.price * j.avoided
def profit (m : Market) (j : Project) (x : ℝ) := reward (margin m j) j.installation x
def deploy (m : Market) (j : Project) := choose (margin m j) j.installation
def prize (m : Market) (j : Project) := horizon m * profit m j (deploy m j)
def cost (m : Market) (j : Project) :=
  j.labor / j.productivity + (1 + m.discount) * m.price * j.footprint
def effort (m : Market) (j : Project) := choose (j.pass * prize m j) (cost m j)
def score (m : Market) (j : Project) :=
  reward (j.pass * prize m j) (cost m j) (effort m j)
def chance (m : Market) (j : Project) := effort m j * j.pass
def computing (j : Project) (e : ℝ) := j.footprint * e ^ 2 / 2
def forgone (j : Project) (e : ℝ) := (j.labor / j.productivity) * e ^ 2 / 2
def payoff (m : Market) (j : Project) (e x : ℝ) :=
  e * j.pass * (horizon m * profit m j x) - forgone j e -
    (1 + m.discount) * m.price * computing j e

/-- Demand for the stock in either of the two contracted periods. -/
def draw (m : Market) (j : Project) (dirty : ℝ) (success : Bool) :=
  dirty + computing j (effort m j) - if success then j.avoided * deploy m j else 0
end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy
end
