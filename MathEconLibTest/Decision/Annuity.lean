/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Annuity public-import pins

Compile-time checks of the public statements of `MathEconLib.Decision.Annuity`. Each pin fixes a
declaration's type, so an accidental change to a hypothesis or conclusion fails the build. Only
`MathEconLib` is imported, so a missing export fails these checks; the worked example is pinned
separately in `MathEconLibTest.Decision.AnnuityExamples`.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Decision.Annuity Set

example (R : ℝ) {p : ℝ} (hp : p ≠ 0) : p * annuityPayout R p = R :=
  annuity_zero_profit R hp

example {R p : ℝ} (hR : 0 ≤ R) (hp0 : 0 < p) (hp1 : p ≤ 1) : R ≤ annuityPayout R p :=
  le_annuityPayout hR hp0 hp1

example {R p : ℝ} (hR : 0 < R) (hp0 : 0 < p) (hp1 : p < 1) : R < annuityPayout R p :=
  lt_annuityPayout hR hp0 hp1

example (u v b : ℝ → ℝ) (β p R W c₁ : ℝ) :
    bondUtility u v b β p R W c₁ = mixedUtility u v b β p R W c₁ 0 :=
  bondUtility_eq_mixedUtility_zero u v b β p R W c₁

example (u v b : ℝ → ℝ) (β p R W c₁ : ℝ) :
    annuityUtility u v b β p R W c₁ = mixedUtility u v b β p R W c₁ 1 :=
  annuityUtility_eq_mixedUtility_one u v b β p R W c₁

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : MonotoneOn v (Ioi 0)) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R)
    (hc : c₁ ≤ W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W c₁ :=
  bondUtility_le_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : StrictMonoOn v (Ioi 0)) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hc : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W c₁ :=
  bondUtility_lt_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : MonotoneOn v (Ioi 0)) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W a :=
  bondUtility_le_of_isMaxOn u v b₀ hv hβ hp0 hp1 hR ha hc

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : StrictMonoOn v (Ioi 0)) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W)
    (hsave : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W a :=
  bondUtility_lt_of_isMaxOn u v b₀ hv hβ hp0 hp1 hR ha hc hsave

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ θ : ℝ}
    (hv : MonotoneOn v (Ioi 0)) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R)
    (hc : c₁ ≤ W) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    mixedUtility u v (fun _ => b₀) β p R W c₁ θ ≤
      annuityUtility u v (fun _ => b₀) β p R W c₁ :=
  mixedUtility_le_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc hθ0 hθ1

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ θ : ℝ}
    (hv : StrictMonoOn v (Ioi 0)) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (hc : c₁ < W) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    mixedUtility u v (fun _ => b₀) β p R W c₁ θ <
      annuityUtility u v (fun _ => b₀) β p R W c₁ :=
  mixedUtility_lt_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc hθ0 hθ1

example (u b : ℝ → ℝ) (v₀ : ℝ) {β p R W c₁ : ℝ}
    (hb : StrictMonoOn b (Ici 0)) (hβ : 0 < β) (hp1 : p < 1) (hR : 0 < R) (hc : c₁ < W) :
    annuityUtility u (fun _ => v₀) b β p R W c₁ < bondUtility u (fun _ => v₀) b β p R W c₁ :=
  annuityUtility_lt_bondUtility_of_bequest u b v₀ hb hβ hp1 hR hc

example (u v b : ℝ → ℝ) (β p R : ℝ) {W : ℝ} (hW : 0 ≤ W) (hu : ContinuousOn u (Icc 0 W))
    (hv : Continuous v) :
    ∃ a ∈ Icc 0 W, IsMaxOn (annuityUtility u v b β p R W) (Icc 0 W) a :=
  exists_isMaxOn_annuityUtility u v b β p R hW hu hv

-- A no-saving choice has exactly the same consumption and bequest in every portfolio.
example (u v b : ℝ → ℝ) (β p R W θ : ℝ) :
    mixedUtility u v b β p R W W θ = annuityUtility u v b β p R W W := by
  simp [mixedUtility, annuityUtility]

example (u v b : ℝ → ℝ) (β p R W : ℝ) :
    bondUtility u v b β p R W W = annuityUtility u v b β p R W W := by
  simp [bondUtility, annuityUtility]
