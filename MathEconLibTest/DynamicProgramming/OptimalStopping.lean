/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-! Public contracts for stationary stopping, IID offers and the absorbing state. -/

set_option linter.privateModule false

open MathEconLib.DynamicProgramming MathEconLib.DynamicProgramming.OptimalStopping
open MathEconLib.Probability NNReal

variable {S : Type*} [Fintype S] (M : Model S) (β : ℝ≥0) (hβ : β < 1) (π : S → Bool)

example : bellman M β (valueFunction M β hβ) = valueFunction M β hβ :=
  fixed M β hβ

example : policyStep M β π (policyValue M β hβ π) = policyValue M β hβ π :=
  policy_fixed M β hβ π

example : policyValue M β hβ π ≤ valueFunction M β hβ :=
  policyValue_le_valueFunction M β hβ π

example : policyValue M β hβ π = valueFunction M β hβ ↔ IsGreedy M β π (valueFunction M β hβ) :=
  policyValue_eq_valueFunction_iff_isGreedy M β hβ π

example : IsOptimal M β hβ π ↔ IsGreedy M β π (valueFunction M β hβ) :=
  isOptimal_iff_isGreedy M β hβ π

example : IsOptimal M β hβ (stopOnTies M β (valueFunction M β hβ)) :=
  stopOnTies_isOptimal M β hβ

example (σ : S → Bool) (hg : IsGreedy M β σ (policyValue M β hβ π)) :
    policyValue M β hβ π ≤ bellman M β (policyValue M β hβ π) ∧
      bellman M β (policyValue M β hβ π) ≤ policyValue M β hβ σ :=
  howard_improvement M β hβ hg

example (σ : S → Bool) (hg : IsGreedy M β σ (policyValue M β hβ π)) :
    policyValue M β hβ σ = policyValue M β hβ π ↔ IsOptimal M β hβ π :=
  howard_eq_iff_isOptimal M β hβ hg

example [Preorder S] (d : FinDist S) (c : ℝ) {e : S → ℝ} (he : Monotone e) (v : S → ℝ) :
    IsUpperSet {s | stopOnTies (iid d c e) β v s = true} :=
  isUpperSet_stopOnTies β d c he v

example [LinearOrder S] (d : FinDist S) (c : ℝ) {e : S → ℝ} (he : Monotone e) (v : S → ℝ)
    (hne : {s | stopOnTies (iid d c e) β v s = true}.Nonempty) :
    ∃ r, ∀ s, stopOnTies (iid d c e) β v s = true ↔ r ≤ s :=
  exists_cutoff β d c he v hne

example (σ : Option S → Bool) (v : S → ℝ) :
    StochasticBellman.policyStep (asStochastic M) β σ (extend v) =
      extend (policyStep M β (fun s ↦ σ (some s)) v) :=
  policyStep_asStochastic M β σ v

example (v : S → ℝ) :
    StochasticBellman.bellman (asStochastic M) β (extend v) = extend (bellman M β v) :=
  bellman_asStochastic M β v

example : StochasticBellman.valueFunction (asStochastic M) β hβ =
    extend (valueFunction M β hβ) :=
  valueFunction_asStochastic M β hβ
