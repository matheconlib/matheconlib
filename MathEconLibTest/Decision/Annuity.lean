/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib
import MathEconLibExamples

/-!
# Annuity public-import pins

Compile-time checks of the public statements of `MathEconLib.Decision.Annuity` and its worked
example. Each pin fixes a declaration's type, so an accidental change to a hypothesis or conclusion
fails the build. Only the public umbrellas are imported, so a missing export fails these checks.
-/

-- This module only contains `example`s, which are never public.
set_option linter.privateModule false

open MathEconLib.Decision.Annuity Set

example (R : ℝ) {p : ℝ} (hp : p ≠ 0) : p * annuityPayout R p = R :=
  annuity_zero_profit R hp

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : Monotone v) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 ≤ R) (hc : c₁ ≤ W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W c₁ :=
  bondUtility_le_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W c₁ : ℝ}
    (hv : StrictMono v) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (hc : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W c₁ :=
  bondUtility_lt_annuityUtility u v b₀ hv hβ hp0 hp1 hR hc

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : Monotone v) (hβ : 0 ≤ β) (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 ≤ R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ ≤ annuityUtility u v (fun _ => b₀) β p R W a :=
  bondUtility_le_of_isMaxOn u v b₀ hv hβ hp0 hp1 hR ha hc

example (u v : ℝ → ℝ) (b₀ : ℝ) {β p R W a c₁ : ℝ}
    (hv : StrictMono v) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R)
    (ha : IsMaxOn (annuityUtility u v (fun _ => b₀) β p R W) (Icc 0 W) a) (hc : c₁ ∈ Icc 0 W)
    (hsave : c₁ < W) :
    bondUtility u v (fun _ => b₀) β p R W c₁ < annuityUtility u v (fun _ => b₀) β p R W a :=
  bondUtility_lt_of_isMaxOn u v b₀ hv hβ hp0 hp1 hR ha hc hsave

example (u b : ℝ → ℝ) (v₀ : ℝ) {β p R W c₁ : ℝ}
    (hb : StrictMono b) (hβ : 0 < β) (hp1 : p < 1) (hR : 0 < R) (hc : c₁ < W) :
    annuityUtility u (fun _ => v₀) b β p R W c₁ < bondUtility u (fun _ => v₀) b β p R W c₁ :=
  annuityUtility_lt_bondUtility_of_bequest u b v₀ hb hβ hp1 hR hc

open MathEconLib.Examples.Decision.Annuity in
example (β : ℝ) :
    annuityUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 =
      bondUtility Real.log Real.log (fun _ => 0) β (1 / 2) 1 100 50 + β / 2 * Real.log 2 :=
  annuityUtility_log β
