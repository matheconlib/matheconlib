/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

import MathEconLib

/-!
# Public-import pins for level-NLS profiling

The identity and exact minimizing pair are available from the library umbrella.
The strict-profile theorem only needs a positive dot product at the proposed minimizer.
-/

set_option linter.privateModule false

open MathEconLib.Statistics.ProfiledLevelNLS

variable {I Θ : Type*} [Fintype I]

example (y : I → ℝ) (m : Θ → I → ℝ) (p : Θ × ℝ)
    (hn : levelShapeNormSq m p.1 ≠ 0) :
    levelRSS y m p = profiledLevelRSS y m p.1 +
      levelShapeNormSq m p.1 * (p.2 - levelOptimalScale y m p.1) ^ 2 :=
  levelRSS_profile_identity y m p hn

example (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : ∀ η, 0 < levelShapeNormSq m η)
    (hd : 0 < levelDataShapeDot y m θ)
    (hstrict : ∀ η, η ≠ θ → profiledLevelRSS y m θ < profiledLevelRSS y m η)
    (p : Θ × ℝ) :
    (0 < p.2 ∧ ∀ q : Θ × ℝ, 0 < q.2 → levelRSS y m p ≤ levelRSS y m q) ↔
      p = (θ, levelOptimalScale y m θ) :=
  levelEstimator_eq_iff_of_strict_profile y m θ hn hd hstrict p

example (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : 0 < levelShapeNormSq m θ) :
    0 < levelOptimalScale y m θ ↔ 0 < levelDataShapeDot y m θ :=
  levelOptimalScale_pos_iff y m θ hn

example (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hn : 0 < levelShapeNormSq m θ) (hd : levelDataShapeDot y m θ ≤ 0)
    (a : ℝ) (ha : 0 < a) :
    levelRSS y m (θ, a / 2) < levelRSS y m (θ, a) :=
  levelRSS_halve_lt_of_dot_nonpos y m θ hn hd a ha

example (y : I → ℝ) (m : Θ → I → ℝ) (θ : Θ)
    (hm : ∀ i, m θ i = 0) (a : ℝ) :
    levelRSS y m (θ, a) = levelDataNormSq y :=
  levelRSS_of_shape_zero y m θ hm a

example (m : Θ → I → ℝ) (θ : Θ) :
    0 < levelShapeNormSq m θ ↔ ∃ i, m θ i ≠ 0 :=
  levelShapeNormSq_pos_iff m θ
