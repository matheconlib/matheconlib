/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ResourceMap
import Mathlib.Tactic.FieldSimp

/-!
# Fertility and population at fixed child cost

The demographic block of equations (10) and (13)–(16) at a fixed gross growth factor.

At resources per adult x, full-time income is K x^p. Child time is capped at
γ and subsistence requires consumption c. Each child costs k units of time.
The gross growth factor a of effective land is independent of population.
This economy has no education, capital or innovation equation.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil

structure Malthus where
  K : ℝ
  p : ℝ
  c : ℝ
  γ : ℝ
  k : ℝ
  a : ℝ

namespace Malthus

structure Regular (M : Malthus) : Prop where
  hK : 0 < M.K
  hp : 0 < M.p
  hc : 0 < M.c
  hγ : 0 < M.γ
  hγ1 : M.γ < 1
  hk : 0 < M.k
  ha : 0 < M.a

def income (M : Malthus) (x : ℝ) := M.K * x ^ M.p
def Viable (M : Malthus) (x : ℝ) : Prop := 0 < x ∧ M.c < M.income x
def fertility (M : Malthus) (x : ℝ) := min M.γ (1 - M.c / M.income x) / M.k
def next (M : Malthus) (x : ℝ) := M.a / M.fertility x * x
def required (M : Malthus) := M.a * M.k
def orbit (M : Malthus) (x : ℝ) (t : ℕ) := M.next^[t] x

def population (M : Malthus) (x L : ℝ) : ℕ → ℝ
  | 0 => L
  | t + 1 => M.fertility (M.orbit x t) * M.population x L t

variable {M : Malthus} {x L : ℝ}

theorem required_pos (h : M.Regular) : 0 < M.required := mul_pos h.ha h.hk

theorem fertility_pos (h : M.Regular) (v : M.Viable x) : 0 < M.fertility x :=
  div_pos (lt_min h.hγ (sub_pos.mpr ((div_lt_one (h.hc.trans v.2)).mpr v.2))) h.hk

theorem next_eq (M : Malthus) (x : ℝ) :
    M.next x = resource M.K M.p M.c M.γ M.required x := by
  unfold next fertility
  rw [div_div_eq_mul_div]
  rfl

theorem orbit_succ (M : Malthus) (x : ℝ) (t : ℕ) :
    M.orbit x (t + 1) = M.next (M.orbit x t) := Function.iterate_succ_apply' _ _ _

/-- Stationary resources mean that population and effective land grow at the same rate. -/
theorem stationary_iff (h : M.Regular) (v : M.Viable x) :
    M.next x = x ↔ M.fertility x = M.a := by
  rw [next, mul_eq_right₀ v.1.ne', div_eq_one_iff_eq (fertility_pos h v).ne', eq_comm]

/-- Aggregate effective land is recovered from per-adult resources and cohort size. -/
theorem levels (h : M.Regular) (hl : 0 < L) (hv : ∀ t, M.Viable (M.orbit x t)) (t : ℕ) :
    0 < M.population x L t ∧
      M.orbit x t * M.population x L t = M.a ^ t * (x * L) := by
  induction t with
  | zero => exact ⟨hl, by simp [population, orbit]⟩
  | succ t ih =>
    have hn := fertility_pos h (hv t)
    rw [population, orbit_succ, pow_succ', mul_assoc, ← ih.2]
    refine ⟨mul_pos hn ih.1, ?_⟩
    unfold next
    field_simp

end Malthus
end MathEconLibExamples.Macroeconomics.GalorWeil
end
