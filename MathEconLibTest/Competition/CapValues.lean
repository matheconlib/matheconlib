/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

import MathEconLib

/-!
# Public signatures for simultaneous cap changes and price identification
-/

open MathEconLib.Competition.SupportingPrice

namespace MathEconLibTest.Competition.CapValues

variable {I : Type*} {A : I → Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
  {K : Type*} {P : Problem I A E} {a a' : (i : I) → A i}

section Caps

variable [Fintype I] [Fintype K] {L : K → E →ₗ[ℝ] ℝ} {p p' : E →ₗ[ℝ] ℝ}
  {b b' lam lam' : K → ℝ}

example (P : Problem I A E) (p : E →ₗ[ℝ] ℝ) (L : K → E →ₗ[ℝ] ℝ)
    (lam : K → ℝ) (a a' : (i : I) → A i) :
    let q := p + ∑ k, lam k • L k
    P.welfare a' - P.welfare a =
      (∑ i, ((P.benefit i (a' i) - q (P.contribution i (a' i))) -
        (P.benefit i (a i) - q (P.contribution i (a i))))) -
      (P.damage (P.aggregate a') - P.damage (P.aggregate a) -
        p (P.aggregate a' - P.aggregate a)) +
      ∑ k, lam k * (L k (P.aggregate a') - L k (P.aggregate a)) :=
  Problem.welfare_sub_eq P p L lam a a'

example
    (h : P.IsPriceResponse (p + ∑ k, lam k • L k) a)
    (ha' : a' ∈ P.jointlyFeasibleProfiles L b')
    (hl : ∀ k, 0 ≤ lam k) (hc : ∀ k, lam k * (L k (P.aggregate a) - b k) = 0)
    (hs : P.damage (P.aggregate a) + p (P.aggregate a' - P.aggregate a) ≤
      P.damage (P.aggregate a')) :
    P.welfare a' - P.welfare a ≤ ∑ k, lam k * (b' k - b k) :=
  Problem.welfare_sub_le_cap_value h ha' hl hc hs

example
    (ha : a ∈ P.jointlyFeasibleProfiles L b) (ha' : a' ∈ P.jointlyFeasibleProfiles L b')
    (h : P.IsPriceResponse (p + ∑ k, lam k • L k) a)
    (h' : P.IsPriceResponse (p' + ∑ k, lam' k • L k) a')
    (hl : ∀ k, 0 ≤ lam k) (hl' : ∀ k, 0 ≤ lam' k)
    (hc : ∀ k, lam k * (L k (P.aggregate a) - b k) = 0)
    (hc' : ∀ k, lam' k * (L k (P.aggregate a') - b' k) = 0)
    (hs : P.damage (P.aggregate a) + p (P.aggregate a' - P.aggregate a) ≤
      P.damage (P.aggregate a'))
    (hs' : P.damage (P.aggregate a') + p' (P.aggregate a - P.aggregate a') ≤
      P.damage (P.aggregate a)) :
    (∑ k, lam' k * (b' k - b k)) ≤ P.welfare a' - P.welfare a ∧
    P.welfare a' - P.welfare a ≤ ∑ k, lam k * (b' k - b k) :=
  Problem.welfare_change_bounds ha ha' h h' hl hl' hc hc' hs hs'

end Caps

example (P : Problem I A E) (p L : E →ₗ[ℝ] ℝ)
    (t : ℝ) (a : (i : I) → A i) :
    P.IsPriceResponse (p + t • L) a ↔ a ∈ P.feasibleProfiles ∧
      ∀ i, ∀ x ∈ P.feasible i,
        let load := L (P.contribution i x) - L (P.contribution i (a i))
        let gain := (P.benefit i x - p (P.contribution i x)) -
          (P.benefit i (a i) - p (P.contribution i (a i)))
        (0 < load → gain / load ≤ t) ∧ (load < 0 → t ≤ gain / load) ∧
          (load = 0 → gain ≤ 0) :=
  Problem.isPriceResponse_iff_price_bounds P p L t a

end MathEconLibTest.Competition.CapValues
