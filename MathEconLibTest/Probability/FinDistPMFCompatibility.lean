/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Public finite distribution / PMF compatibility

Pin the two inverse directions, faithfulness, and preservation of the PMF operations.
The last three examples recover the finite mixture laws via Mathlib's monad laws,
without depending on the pending finite composition PR.
-/

open MathEconLib.Probability

-- This module contains regression checks only.
set_option linter.privateModule false

namespace MathEconLibTest.FinDistPMFCompatibility

example {α : Type*} [Fintype α] (p : PMF α) :
    (FinDist.ofPMF p).toPMF = p := FinDist.toPMF_ofPMF p

example {α : Type*} [Fintype α] (d : FinDist α) :
    FinDist.ofPMF d.toPMF = d := FinDist.ofPMF_toPMF d

example {α : Type*} [Fintype α] :
    Function.Injective (FinDist.toPMF : FinDist α → PMF α) :=
  FinDist.toPMF_injective

example {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (FinDist.pure a).toPMF = PMF.pure a := FinDist.toPMF_pure a

example {α β : Type*} [Fintype α] [Fintype β]
    (d : FinDist α) (P : α → FinDist β) :
    (FinDist.finMixture d P).toPMF = d.toPMF.bind (fun a ↦ (P a).toPMF) :=
  FinDist.toPMF_finMixture d P

-- The same finite laws as #473, recovered through the compatibility bridge.
example {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) (P : α → FinDist β) :
    FinDist.finMixture (FinDist.pure a) P = P a := by
  apply FinDist.toPMF_injective
  rw [FinDist.toPMF_finMixture, FinDist.toPMF_pure, PMF.pure_bind]

example {α : Type*} [Fintype α] [DecidableEq α] (d : FinDist α) :
    FinDist.finMixture d FinDist.pure = d := by
  apply FinDist.toPMF_injective
  simp only [FinDist.toPMF_finMixture, FinDist.toPMF_pure, PMF.bind_pure]

example {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (d : FinDist α) (P : α → FinDist β) (Q : β → FinDist γ) :
    FinDist.finMixture (FinDist.finMixture d P) Q =
      FinDist.finMixture d (fun a ↦ FinDist.finMixture (P a) Q) := by
  apply FinDist.toPMF_injective
  simp only [FinDist.toPMF_finMixture, PMF.bind_bind]

end MathEconLibTest.FinDistPMFCompatibility
