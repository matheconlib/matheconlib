/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.Mechanism.Auctions.FirstAndSecondPay
public import MathEconLib.Mechanism.Choice

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unrestricted efficiency in the scalar auction environment

With at least one bidder, the unrestricted real allocation space has no total-value maximizer
at the all-ones truthful profile. Increasing one bidder's quantity strictly improves total
value. This obstruction applies to every mechanism in the scalar valuation environment.
-/

@[expose] public section

namespace MathEconLib.Mechanism.Auctions.FirstAndSecondPay

variable {n : ℕ}

/-- With at least one bidder, no mechanism on unrestricted scalar allocations is efficient.
At the all-ones profile, adding one unit to a single bidder strictly raises total value. -/
theorem not_isEfficient_unrestricted (hn : 0 < n)
    (M : DirectMechanism (Fin n) (fun _ ↦ ℝ) (Fin n → ℝ)) :
    ¬ DirectMechanism.IsEfficient (privateValues n) M := by
  let θ : Fin n → ℝ := fun _ ↦ 1
  let x := M.outcome θ
  let i : Fin n := ⟨0, hn⟩
  let y := Function.update x i (x i + 1)
  have hsum : (∑ j, x j) < ∑ j, y j := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j
        simp [y]
      · simp [y, Function.update_of_ne hj]
    · exact ⟨i, Finset.mem_univ i, by simp [y]⟩
  have hbetter : (privateValues n).totalValue θ x < (privateValues n).totalValue θ y := by
    simpa [θ, privateValues, QuasilinearEnvironment.totalValue,
      QuasilinearEnvironment.ofPrivate] using hsum
  intro h
  exact (not_lt_of_ge ((DirectMechanism.isEfficient_iff _ _).mp h θ y)) hbetter

/-- The same obstruction holds when the whole outcome space is the feasible set. -/
theorem not_isTotalValueMaximizingOn_univ (hn : 0 < n)
    (M : DirectMechanism (Fin n) (fun _ ↦ ℝ) (Fin n → ℝ)) :
    ¬ DirectMechanism.IsTotalValueMaximizingOn (privateValues n) M Set.univ :=
  fun h ↦ not_isEfficient_unrestricted hn M
    ((DirectMechanism.isTotalValueMaximizingOn_univ_iff_isEfficient _ _).mp h)

end MathEconLib.Mechanism.Auctions.FirstAndSecondPay

end
