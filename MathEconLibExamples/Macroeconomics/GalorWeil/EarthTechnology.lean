/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Regeneration
public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyChoice
public import Mathlib.Analysis.Real.Sqrt

/-!
# A finite renewable flow, two producers and an essential household claim

A unit of activity x in sector i supplies A times its productivity times x
quality-adjusted services. It uses x²/2 units of the renewable flow plus an
irreducible amount μ per service. The conventional sector has productivity one.
An innovation sector has productivity a. Its activity also raises next period's
common knowledge, a spillover outside the firm's one-period payoff.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

def output (A k x : ℝ) := A * k * x
def load (A μ k x : ℝ) := x ^ 2 / 2 + μ * output A k x
def profit (A μ p k x : ℝ) := output A k x - p * load A μ k x

def weight (a : ℝ) := 1 + a ^ 2
def useAt (A μ a z : ℝ) := weight a * (z ^ 2 / 2 + μ * A * z)
def activity (A μ a S : ℝ) :=
  Real.sqrt ((μ * A) ^ 2 + 2 * S / weight a) - μ * A
def rent (A μ a S : ℝ) := A / (activity A μ a S + μ * A)
def services (A μ a S : ℝ) := A * weight a * activity A μ a S

/-- Aggregate household demand includes essential direct uses. -/
structure Allocation where
  ordinary : ℝ
  research : ℝ
  direct : ℝ
  service : ℝ
  price : ℝ

def allocation (A μ a N b B : ℝ) : Allocation :=
  let z := activity A μ a (B - b * N)
  ⟨z, a * z, b * N, services A μ a (B - b * N), rent A μ a (B - b * N)⟩

def nextKnowledge (μ a S g A : ℝ) := A * (1 + g * (a * activity A μ a S))
def knowledge (μ a S g A₀ : ℝ) (t : ℕ) := (nextKnowledge μ a S g)^[t] A₀

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
