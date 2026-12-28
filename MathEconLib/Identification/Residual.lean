/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Identification.Linear
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exact elimination of linear nuisance coefficients

With unrestricted controls C and a possibly restricted target coefficient b,
the equation C a + X b = p can be solved for a exactly when a residual map
with kernel equal to the range of C sends X b and p to the same observation.
Consequently the entire identified set for any target of b is preserved,
even if the target is nonlinear. The quotient by the control range always
provides a canonical residual map.

For unrestricted linear targets, the dual criterion is one linear readout
of the original observations that annihilates the controls and represents
the target on the signal design. This is an algebraic partialling-out
statement, not a least-squares minimizer or statistical inference theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace MathEconLib.Identification

section Ring

variable {K A B Y Z : Type*} [Ring K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {V : Type*}

/-- Exact residualization preserves the full identified set, including empty
and nonsingleton sets. Restrictions on the target coefficient and the target
map itself need not be linear. The nuisance coefficient is unrestricted. -/
theorem identifiedSet_coprod_eq_residual (C : A →ₗ[K] Y) (X : B →ₗ[K] Y)
    (R : Y →ₗ[K] Z) (hker : R.ker = C.range)
    (M : Set B) (T : B → V) (p : Y) :
    identifiedSet {z : A × B | z.2 ∈ M} (C.coprod X) (T ∘ Prod.snd) p =
      identifiedSet M (R.comp X) T (R p) := by
  ext v
  simp only [mem_identifiedSet, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨⟨a, b⟩, hb, hp, hv⟩
    refine ⟨b, hb, ?_, hv⟩
    have hc : C a ∈ R.ker := by
      rw [hker]
      exact ⟨a, rfl⟩
    have hc0 : R (C a) = 0 := LinearMap.mem_ker.mp hc
    have h := congrArg R hp
    rw [LinearMap.coprod_apply, map_add, hc0, zero_add] at h
    exact h
  · rintro ⟨b, hb, hp, hv⟩
    change R (X b) = R p at hp
    have hm : p - X b ∈ R.ker := by
      rw [LinearMap.mem_ker, map_sub, hp, sub_self]
    rw [hker] at hm
    obtain ⟨a, ha⟩ := hm
    refine ⟨(a, b), hb, ?_, hv⟩
    rw [LinearMap.coprod_apply, ha, sub_add_cancel]

/-- The canonical residual map is the quotient by the control range. Thus
exact elimination needs no rank, complement or inner-product hypotheses. -/
theorem identifiedSet_coprod_eq_quotient (C : A →ₗ[K] Y) (X : B →ₗ[K] Y)
    (M : Set B) (T : B → V) (p : Y) :
    identifiedSet {z : A × B | z.2 ∈ M} (C.coprod X) (T ∘ Prod.snd) p =
      identifiedSet M (C.range.mkQ.comp X) T (C.range.mkQ p) :=
  identifiedSet_coprod_eq_residual C X _ (Submodule.ker_mkQ _) M T p

/-- Testing the unrestricted coefficient itself at every observation already
characterizes exact residualization for a fixed signal design. Membership of
zero detects both lost restrictions and spurious restrictions. -/
theorem identifiedSet_coprod_eq_residual_iff (C : A →ₗ[K] Y) (X : B →ₗ[K] Y)
    (R : Y →ₗ[K] Z) :
    (∀ p, identifiedSet Set.univ (C.coprod X) Prod.snd p =
      identifiedSet Set.univ (R.comp X) id (R p)) ↔ R.ker = C.range := by
  constructor
  · intro h
    ext p
    have hz : (0 : B) ∈ identifiedSet Set.univ (C.coprod X) Prod.snd p ↔
        (0 : B) ∈ identifiedSet Set.univ (R.comp X) id (R p) := by rw [h p]
    simp only [mem_identifiedSet, Set.mem_univ, true_and, id_eq] at hz
    constructor
    · intro hp
      obtain ⟨⟨a, b⟩, hab, hb⟩ := hz.mpr ⟨0, by rw [map_zero, LinearMap.mem_ker.mp hp], rfl⟩
      change b = 0 at hb
      exact ⟨a, by simpa [LinearMap.coprod_apply, hb] using hab⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, he, rfl⟩ := hz.mp ⟨(a, 0), by simp [LinearMap.coprod_apply], rfl⟩
      exact LinearMap.mem_ker.mpr (by simpa using he.symm)
  · intro h p
    simpa only [Set.ofPred_true, Set.mem_univ, Function.id_comp] using
      identifiedSet_coprod_eq_residual C X R h Set.univ id p

end Ring

section DivisionRing

variable {K A B Y V : Type*} [DivisionRing K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup Y] [Module K Y]
  [AddCommGroup V] [Module K V]

/-- An unrestricted solvable linear target is identified despite nuisance
controls exactly when one linear readout both eliminates nuisance and
represents the target. -/
theorem isPointIdentified_coprod_iff_control_annihilator
    (C : A →ₗ[K] Y) (X : B →ₗ[K] Y) (L : B →ₗ[K] V) (p : Y)
    (hs : ∃ z, (C.coprod X) z = p) :
    IsPointIdentified Set.univ (C.coprod X) (L.comp (LinearMap.snd K A B)) p ↔
      ∃ q : Y →ₗ[K] V, q.comp C = 0 ∧ q.comp X = L := by
  rw [isPointIdentified_linear_iff_exists_comp_eq _ _ p hs]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, LinearMap.ext fun a => ?_, LinearMap.ext fun b => ?_⟩
    · have h := LinearMap.congr_fun hq (a, (0 : B))
      simpa [LinearMap.coprod_apply] using h
    · have h := LinearMap.congr_fun hq ((0 : A), b)
      simpa [LinearMap.coprod_apply] using h
  · rintro ⟨q, hc, hx⟩
    refine ⟨q, LinearMap.ext fun z => ?_⟩
    rcases z with ⟨a, b⟩
    have hca : q (C a) = 0 := LinearMap.congr_fun hc a
    have hxb : q (X b) = L b := LinearMap.congr_fun hx b
    simp only [LinearMap.comp_apply, LinearMap.coprod_apply, map_add,
      LinearMap.snd_apply, hca, hxb, zero_add]

end DivisionRing

end MathEconLib.Identification
