/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Stochastic.Abel

/-! # Signature pins for the average-to-discounted comparison -/

open MathEconLib.GameTheory.Stochastic

example (c : ℝ) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) :
    discounted (fun _ ↦ c) l = c :=
  discounted_const c hl hl'

example {x : ℕ → ℝ} {B l : ℝ} (hx : ∀ t, |x t| ≤ B) (hl : 0 < l) (hl' : l ≤ 1) :
    HasSum (fun t : ℕ ↦ l * (1 - l)^t * x t) (discounted x l) :=
  hasSum_discounted_of_abs_le hx hl hl'

example {u v : ℕ → ℝ} {B ε l : ℝ} {N : ℕ}
    (hu : ∀ t, |u t| ≤ B) (hv : ∀ t, |v t| ≤ B) (hε : 0 ≤ ε)
    (havg : ∀ n ≥ N, average u n ≤ average v n + ε) (hl : 0 < l) (hl' : l ≤ 1) :
    discounted u l ≤ discounted v l + (ε + 2 * B * N * l) :=
  discounted_le_add_of_average_le_add hu hv hε havg hl hl'
