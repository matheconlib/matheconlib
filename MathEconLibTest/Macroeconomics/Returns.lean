/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnStationary

/-!
# Economic conditions for re-entry

The tests use the public interface of the example module directly.
-/

-- Private regression tests only.
set_option linter.privateModule false

open MathEconLibExamples.Macroeconomics.GalorWeil

namespace MathEconLibTest.Macroeconomics.GalorWeil.Returns

variable {P : Model} {s : State} {b : ℝ}

example (hr : P.Regular) (hc : SchoolCutoff P b) (hv : viable P s) :
    AtMalthusianCorner P (step P s) ↔
      rate P s ≤ b ∧
      returnFertilityCutoff P s (frontier P) ≤ births P s ∧
      births P s < returnFertilityCutoff P s P.c ∧
      P.innov 0 (births P s * s.L) ≤ b :=
  corner_next_iff hr hc hv

/-- Even if consumption returns to the floor, A3 precludes a joint return. -/
example {a : State} (hr : P.Regular) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hA3 : ∀ e L K : ℝ, 0 ≤ e → 0 < L → 0 < K → P.innov e L = P.innov e K)
    (va : viable P a) (he : a.e = 0) (hi : 0 < school P a) :
    ¬ AtMalthusianCorner P s := by
  intro h
  exact (schooling_irreversible_A3 hr hc ho hA3 va h.1 he hi).ne' h.2.2.2

/-- The first A4 inequality and the schooling cutoff bound the preceding contraction. -/
example (hr : P.Regular) (hc : SchoolCutoff P b)
    (ho : InnovationOrder P) (hb : 0 < b) (ha4 : b < P.γ / P.q - 1)
    (hv : viable P s) (he : s.e = 0) (hs : AboveBoth P (step P s))
    (hd : AtMalthusianCorner P (step P (step P s))) :
    births P s < 1 / (1 + b) := by
  obtain ⟨h₁, h₂, _⟩ := fast_return hr hc ho hb ha4 hv he hs hd
  exact h₁.trans h₂

end MathEconLibTest.Macroeconomics.GalorWeil.Returns
