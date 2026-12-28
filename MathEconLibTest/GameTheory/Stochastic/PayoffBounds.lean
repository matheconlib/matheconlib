/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Stochastic.PayoffBounds

/-! # Signature pins for stochastic-game reward bounds -/

open MathEconLib.GameTheory.Stochastic

universe u v w

variable {I : Type u} {S : Type v} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type w} [∀ s i, Fintype (A s i)] (G : Game A)

example {B : ℝ} (hB : ∀ s i (a : JointAction A s), |(G.stageGame s).payoff i a| ≤ B)
    (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S) :
    |G.stage σ i t h s| ≤ B :=
  G.abs_stage_le_of_forall hB σ i t h s

example : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S), |G.stage σ i t h s| ≤ B :=
  G.stage_bound
