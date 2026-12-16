/-
Copyright (c) 2026 Bradford Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bradford Cowgill
-/
module

import MathEconLib

/-! # Public checks for discount factor uniqueness on the support -/

open MathEconLib.AssetMarket MathEconLib.Probability MeasureTheory

namespace MathEconLibTest.AssetMarket.DiscountFactorSupport

variable {A Ω : Type*} [Fintype A] [Fintype Ω] (M : Market A Ω) (p : FinDist Ω)

example (θ : A → ℝ) (ω : ↥p.support) :
    M.deliveryOnSupport p θ ω = M.delivery θ ω :=
  M.deliveryOnSupport_apply p θ ω

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

example (h : ∃ m, M.IsSDF p m) :
    Function.Surjective (M.deliveryOnSupport p) ↔
      ∀ m n, M.IsSDF p m → M.IsSDF p n → m =ᵐ[p.toMeasure] n :=
  M.surjective_deliveryOnSupport_iff_forall_ae_eq_isSDF p h

example (h : ∃ m, (∀ ω, 0 < m ω) ∧ M.IsSDF p m) :
    Function.Surjective (M.deliveryOnSupport p) ↔
      ∀ m n, (∀ ω, 0 < m ω) → M.IsSDF p m → (∀ ω, 0 < n ω) → M.IsSDF p n →
        m =ᵐ[p.toMeasure] n :=
  M.surjective_deliveryOnSupport_iff_forall_ae_eq_pos_isSDF p h

end MathEconLibTest.AssetMarket.DiscountFactorSupport
