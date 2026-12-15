/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthEfficiency
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthEquilibrium
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthLeakage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A replenished energy flow and population-dependent knowledge growth

S is the usable solar flow each generation. There is no exhaustible solar fuel
account. Food and land use a separate renewable stock. A unit of service needs
m/A units of operating energy in addition to the activity costs. Each adopter
generates an innovation spillover proportional to equilibrium research activity.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

structure Solar where
  S : ℝ
  m : ℝ
  a : ℝ
  η : ℝ
  θ : ℝ
  A₀ : ℝ
  N₀ : ℝ

namespace Solar

def effort (P : Solar) := P.a * activity 1 P.m P.a P.S
def rate (P : Solar) := P.η * P.effort
def exposure (P : Solar) := P.θ * P.rate
def scale (P : Solar) := weight P.a * activity 1 P.m P.a P.S
def target (P : Solar) := 5 / P.exposure
def lower (P : Solar) := min P.N₀ P.target
def upper (P : Solar) := max P.N₀ P.target

structure Regular (P : Solar) : Prop where
  sun : 0 < P.S
  intensity : 0 < P.m
  productivity : 0 < P.a
  ideas : 0 < P.η
  skills : 0 < P.θ
  stock : 0 < P.A₀
  population : 0 < P.N₀

def capital (P : Solar) (L : ℕ → ℝ) : ℕ → ℝ
  | 0 => P.A₀
  | t + 1 => P.capital L t * (1 + P.rate * L t)

def market (P : Solar) (L : ℕ → ℝ) (t : ℕ) :=
  allocation (P.capital L t) (P.m / P.capital L t) P.a (L t) 0 P.S

def gross (P : Solar) (L : ℕ → ℝ) (t : ℕ) :=
  (P.market L t).service / L t

variable {P : Solar} {L : ℕ → ℝ}

theorem Regular.activity (h : P.Regular) : 0 < Earth.activity 1 P.m P.a P.S :=
  activity_pos (by norm_num) h.intensity.le h.sun

theorem Regular.effort (h : P.Regular) : 0 < P.effort :=
  mul_pos h.productivity h.activity

theorem Regular.rate (h : P.Regular) : 0 < P.rate := mul_pos h.ideas h.effort

theorem Regular.exposure (h : P.Regular) : 0 < P.exposure := mul_pos h.skills h.rate

theorem Regular.scale (h : P.Regular) : 0 < P.scale := mul_pos (weight_pos P.a) h.activity

theorem Regular.target (h : P.Regular) : 0 < P.target := div_pos (by norm_num) h.exposure

theorem Regular.lower (h : P.Regular) : 0 < P.lower := lt_min h.population h.target

theorem Regular.upper (h : P.Regular) : 0 < P.upper := h.population.trans_le (le_max_left _ _)

theorem Regular.capital_ge (h : P.Regular) (hL : ∀ t, 0 < L t) (t : ℕ) :
    P.A₀ ≤ P.capital L t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [capital]
    have hstep := mul_pos h.rate (hL t)
    exact ih.trans (le_mul_of_one_le_right (h.stock.le.trans ih) (by linarith))

theorem Regular.capital_pos (h : P.Regular) (hL : ∀ t, 0 < L t) (t : ℕ) :
    0 < P.capital L t := h.stock.trans_le (h.capital_ge hL t)

theorem Regular.spot (h : P.Regular) (hL : ∀ t, 0 < L t) (t : ℕ) :
    SpotEquilibrium (P.capital L t) (P.m / P.capital L t) P.a (L t) 0 P.S
      (P.market L t) :=
  allocation_is_equilibrium (h.capital_pos hL t)
    (div_pos h.intensity (h.capital_pos hL t)).le h.productivity.le
    (by simpa using h.sun)

theorem Regular.effort_eq (h : P.Regular) (hL : ∀ t, 0 < L t) (t : ℕ) :
    (P.market L t).research = P.effort := by
  simp only [market, allocation, zero_mul, sub_zero, Solar.effort,
    activity_inverse_floor (h.capital_pos hL t).ne']

theorem Regular.service_eq (h : P.Regular) (hL : ∀ t, 0 < L t) (t : ℕ) :
    (P.market L t).service = P.capital L t * P.scale := by
  simp only [market, allocation, zero_mul, sub_zero, services, Solar.scale, mul_assoc,
    activity_inverse_floor (h.capital_pos hL t).ne']

/-- Innovation uses the actual activity chosen by the profit maximizer. -/
theorem Regular.advance (h : P.Regular) (hL : ∀ t, 0 < L t) (t : ℕ) :
    P.capital L (t+1) =
      P.capital L t * (1 + P.η * (P.market L t).research * L t) := by
  rw [h.effort_eq hL t]
  rfl

theorem Regular.affluent (h : P.Regular) (hL : ∀ t, 0 < L t) (hU : ∀ t, L t ≤ P.upper)
    (hInit : 2 * P.upper ≤ P.A₀ * P.scale) (t : ℕ) : 2 ≤ P.gross L t := by
  rw [gross, h.service_eq hL t, le_div_iff₀ (hL t)]
  exact (mul_le_mul_of_nonneg_left (hU t) (by norm_num : (0:ℝ) ≤ 2)).trans
    (hInit.trans (mul_le_mul_of_nonneg_right (h.capital_ge hL t) h.scale.le))

theorem Regular.capital_ge_geometric (h : P.Regular) (hL : ∀ t, 0 < L t)
    (hl : ∀ t, P.lower ≤ L t) (t : ℕ) :
    efficientKnowledge P.m P.a P.S (P.η * P.lower) P.A₀ t ≤ P.capital L t := by
  induction t with
  | zero => rw [efficientKnowledge_initial, capital]
  | succ t ih =>
    have hinc := mul_le_mul_of_nonneg_left (hl t) h.rate.le
    have hcomp : 1 + P.η * P.lower * P.effort ≤ 1 + P.rate * L t := by
      unfold Solar.rate at hinc ⊢
      linarith only [hinc]
    have hpos := (add_pos zero_lt_one (mul_pos (mul_pos h.ideas h.lower) h.effort)).le
    rw [capital, efficientKnowledge, pow_succ, ← mul_assoc]
    exact mul_le_mul ih hcomp hpos
      (h.capital_pos hL t).le

theorem Regular.gross_unbounded (h : P.Regular) (hL : ∀ t, 0 < L t)
    (hl : ∀ t, P.lower ≤ L t) (hU : ∀ t, L t ≤ P.upper) :
    ∀ y : ℝ, ∃ T : ℕ, ∀ t ≥ T, y < P.gross L t := by
  intro y
  have hg := mul_pos h.ideas h.lower
  obtain ⟨T, hT⟩ := efficient_services_per_person_unbounded h.stock h.intensity h.sun
    h.productivity hg h.upper y
  refine ⟨T, fun t ht => (hT t ht).trans_le ?_⟩
  rw [services, efficient_activity_constant h.stock h.intensity h.sun h.productivity hg t,
    mul_assoc, gross, h.service_eq hL t]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.capital_ge_geometric hL hl t) h.scale.le) h.upper.le).trans
    (div_le_div_of_nonneg_left (mul_pos (h.capital_pos hL t) h.scale).le (hL t) (hU t))

/-- A falling leakage intensity must be applied to total service, including
the growth in output induced by research and adoption. -/
theorem Regular.cumulative_bound (h : P.Regular) (hL : ∀ t, 0 < L t)
    (hU : ∀ t, L t ≤ P.upper) {ℓ q W : ℝ} (hℓ : 0 < ℓ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hslow : q * (1 + P.rate * P.upper) < 1)
    (hW : ℓ * (P.A₀ * P.scale) ≤ (1 - q * (1 + P.rate * P.upper)) * W) (T : ℕ) :
    (∑ t ∈ Finset.range T, leakagePerService ℓ q t * (P.market L t).service) ≤ W := by
  have hG : 1 < 1 + P.rate * P.upper := by linarith [mul_pos h.rate h.upper]
  have hgeom : ∀ t, P.capital L t ≤ P.A₀ * (1 + P.rate * P.upper) ^ t := by
    intro t
    induction t with
    | zero => simp [capital]
    | succ t ih =>
      rw [capital, pow_succ, ← mul_assoc]
      exact mul_le_mul ih (by linarith [mul_le_mul_of_nonneg_left (hU t) h.rate.le])
        (by linarith [mul_pos h.rate (hL t)]) ((h.capital_pos hL t).le.trans ih)
  have hB := (finite_nonrenewable_iff hℓ (mul_pos h.stock h.scale) hG hq hq1).mpr
    ⟨hslow, hW⟩ T
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hB
  unfold unrecoveredUse servicePath
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hℓ.le (pow_nonneg hq i))
  rw [h.service_eq hL i]
  exact (mul_le_mul_of_nonneg_right (hgeom i) h.scale.le).trans_eq (by ring)

end Solar
end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
