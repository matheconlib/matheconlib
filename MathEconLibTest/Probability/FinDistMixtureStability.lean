/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

import MathEconLib

/-!
# Finite mixture stability regression checks

Check the two public error bounds with different source and target types,
and the exact boundary in which all transition rows agree.
-/

set_option linter.privateModule false

open BigOperators MathEconLib.Probability

example {S T : Type*} [Fintype S] [Fintype T]
    (μ ν : FinDist S) (P : S → FinDist T) :
    (∑ t, |(FinDist.finMixture μ P).pmf t - (FinDist.finMixture ν P).pmf t|) ≤
      ∑ s, |μ.pmf s - ν.pmf s| :=
  FinDist.sum_abs_finMixture_sub_le μ ν P

example {S T : Type*} [Fintype S] [Fintype T]
    (μ : FinDist S) (P Q : S → FinDist T) :
    (∑ t, |(FinDist.finMixture μ P).pmf t - (FinDist.finMixture μ Q).pmf t|) ≤
      ∑ s, μ.pmf s * (∑ t, |(P s).pmf t - (Q s).pmf t|) :=
  FinDist.sum_abs_finMixture_sub_le_weighted μ P Q

/-- Identical rows erase all initial-law differences in one step. -/
example (μ ν : FinDist Bool) (q : FinDist (Fin 2)) :
    (∑ t, |(FinDist.finMixture μ (fun _ => q)).pmf t -
      (FinDist.finMixture ν (fun _ => q)).pmf t|) = 0 := by
  simp only [FinDist.finMixture_pmf, ← Finset.sum_mul, μ.sum_one, ν.sum_one,
    one_mul, sub_self, abs_zero, Finset.sum_const_zero]
