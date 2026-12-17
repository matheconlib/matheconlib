/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

import MathEconLib.Mechanism

/-!
# Public quasilinear Groves and Clarke pivot interface

The mechanism umbrella exposes the two constructions, their payment and incentive theorems, and
the removal-market witness used for nonnegative payments and no deficit.
-/

open MathEconLib MathEconLib.Mechanism MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I : Type*} {T : I → Type*} {O : Type*} [Fintype I] [DecidableEq I]
variable (E : QuasilinearEnvironment I T O) (f : Profile T → O) (h : I → Profile T → ℝ)
variable (c : I → Profile T → O) (F : Set O) (C : I → Set O)

example (i : I) (r : Profile T) :
    (groves E f h).transfer i r = E.welfareExcl i r (f r) - h i r := rfl

example (i : I) (r : Profile T) :
    (groves E f h).payment i r = h i r - E.welfareExcl i r (f r) := payment_groves E f h i r

example (hpriv : E.IsPrivateValues)
    (hmax : DirectMechanism.IsTotalValueMaximizingOn E (groves E f h) F)
    (hoff : ∀ i r (t : T i), h i (Function.update r i t) = h i r) :
    DirectMechanism.IsDSIC E (groves E f h) := isDSIC_groves E f h F hpriv hmax hoff

example (i : I) (r : Profile T) :
    (clarkePivot E f c).payment i r = E.welfareExcl i r (c i r) - E.welfareExcl i r (f r) :=
  payment_clarkePivot E f c i r

example (hpriv : E.IsPrivateValues)
    (hmax : DirectMechanism.IsTotalValueMaximizingOn E (clarkePivot E f c) F)
    (hc : ∀ i r, c i r ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (E.welfareExcl i r)) (C i)) : DirectMechanism.IsDSIC E (clarkePivot E f c) :=
  isDSIC_clarkePivot E f c F C hpriv hmax hc

example (i : I) (r : Profile T)
    (hc : c i r ∈ Choice.maximizers (Preferences.Preference.ofUtility (E.welfareExcl i r)) (C i))
    (hcover : ∃ o ∈ C i, E.welfareExcl i r (f r) ≤ E.welfareExcl i r o) :
    0 ≤ (clarkePivot E f c).payment i r := payment_clarkePivot_nonneg E f c (C i) i r hc hcover

example (hc : ∀ i r, c i r ∈ Choice.maximizers (Preferences.Preference.ofUtility
      (E.welfareExcl i r)) (C i))
    (hcover : ∀ i r, ∃ o ∈ C i, E.welfareExcl i r (f r) ≤ E.welfareExcl i r o) :
    (clarkePivot E f c).IsNoDeficit := isNoDeficit_clarkePivot E f c C hc hcover
