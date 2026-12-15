/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When can innovation keep up with the number of users?

A sufficient invariant region for the environmental extension. The policy bounds
the aggregate footprint of computing. The remaining regeneration budget supports a
growing population when relative machine capability grows at least as fast as that
population. Productive knowledge must also keep pace. No bound on population levels
or date-by-date assumption of viability enters the induction.

The factor 9/16 is a convenient lower bound on activation after capability doubles
the threshold. The factor is specific to the chosen activation function. The
sufficient region can be smaller than the actual set of sustainable initial states.
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology

/-- b is a stock floor, C a total computing budget, m a relative capability floor,
N a gross population growth ceiling and X a lower bound on A/L. -/
structure Limits where
  b : ℝ
  C : ℝ
  m : ℝ
  N : ℝ
  X : ℝ

def minFlow (k : Limits) := 9 / 16 * k.m

structure Supports (P : Model) (p : Scenario) (k : Limits) : Prop where
  regular : P.Regular
  renewal_rate : 0 ≤ p.r
  slow : p.r ≤ 1
  base : 0 ≤ p.d
  efficiency : 0 ≤ p.η
  speed : 0 ≤ p.speed
  trigger : 0 < p.T
  reserve : 0 < k.b
  margin : k.C ≤ renewal p.r k.b
  computing : ∀ i, minFlow k ≤ i → 0 ≤ p.compute i ∧ p.compute i ≤ k.C
  capital : 0 < k.X
  relative : 0 ≤ k.m
  growth : 1 ≤ k.N
  ideas : k.N ≤ 1 + minFlow k
  machines : k.N ≤ 1 + p.speed * minFlow k
  demographic : ∀ g, minFlow k ≤ g → P.γ ≤ k.N * cost P (P.E g)
  education : ∀ g, minFlow k ≤ g → 0 < P.E g
  production : ∀ g, minFlow k ≤ g →
    frontier P < (P.h (P.E g) g) ^ P.α * (k.X * k.b) ^ (1 - P.α)

/-- Conditions on just the current state. The last line compares ordinary resource
demand with the amount that can be served out of the remaining regeneration budget. -/
structure Reserve (P : Model) (p : Scenario) (k : Limits) (w : World) : Prop where
  alive : viable P w.s
  consistent : w.s.x * w.s.L = w.A * w.R
  knowledge : 0 < w.A
  stock : k.b ≤ w.R
  upper : w.R ≤ 1
  active : 2 * p.T ≤ w.M
  relative : k.m ≤ w.M / w.A
  productive : k.X * w.s.L ≤ w.A
  load : p.d * w.s.L ≤ (renewal p.r k.b - k.C) * p.η * (9 / 16 * (w.M / w.A))

variable {P : Model} {p : Scenario} {k : Limits} {w : World}

theorem min_flow (h : Supports P p k) (v : Reserve P p k w) :
    minFlow k ≤ flow p w :=
  autonomous_lower h.trigger v.active v.knowledge h.relative v.relative

theorem flow_nonneg (h : Supports P p k) (v : Reserve P p k w) : 0 ≤ flow p w :=
  le_trans (mul_nonneg (by norm_num) h.relative) (min_flow h v)

/-- This estimate allows the ordinary load to grow even though total pressure is capped. -/
theorem burden_cap (h : Supports P p k) (v : Reserve P p k w) :
    0 ≤ burden p w ∧ burden p w ≤ renewal p.r k.b := by
  have hi := flow_nonneg h v
  obtain ⟨hc, hC⟩ := h.computing _ (min_flow h v)
  have hi' : 9 / 16 * (w.M / w.A) ≤ flow p w :=
    autonomous_lower h.trigger v.active v.knowledge (h.relative.trans v.relative) le_rfl
  refine ⟨pressure_nonneg h.base v.alive.2.2.2.1.le h.efficiency hi hc, ?_⟩
  apply (pressure_le_iff h.efficiency hi).mpr
  calc
    _ ≤ _ := v.load
    _ ≤ (renewal p.r k.b - k.C) * p.η * flow p w :=
      mul_le_mul_of_nonneg_left hi' (mul_nonneg (sub_nonneg.mpr h.margin) h.efficiency)
    _ = (renewal p.r k.b - k.C) * (p.η * flow p w) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul (sub_le_sub_left hC _) (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg h.efficiency hi) (sub_nonneg.mpr (hC.trans h.margin))

private theorem cohort_bound (h : Supports P p k) (v : Reserve P p k w) :
    0 < births (engine P p w) w.s ∧ births (engine P p w) w.s ≤ k.N := by
  have hp := positive (engine_regular h.regular (flow_nonneg h v)) (s := w.s) v.alive
  refine ⟨hp.2.2.1, (div_le_iff₀ hp.2.1).mpr ?_⟩
  exact (min_le_left _ _).trans
    (h.demographic _ ((min_flow h v).trans (rate_ge_flow p h.regular v.alive)))

private theorem resources_from_accounts {s : State} {A R : ℝ}
    (hl : 0 < s.L) (hR : k.b ≤ R) (hb : 0 < k.b) (hX : 0 < k.X)
    (hx : s.x * s.L = A * R) (ha : k.X * s.L ≤ A) : k.X * k.b ≤ s.x := by
  apply le_of_mul_le_mul_right _ hl
  rw [hx, mul_right_comm]
  exact mul_le_mul ha hR hb.le ((mul_pos hX hl).le.trans ha)

/-- The productive and ecological conditions persist, and the next generation
has positive education and strictly slack consumption. -/
theorem reserve_step (h : Supports P p k) (v : Reserve P p k w) :
    Reserve P p k (advance P p w) ∧ AboveBoth P (advance P p w).s := by
  let y := advance P p w
  let g := rate (engine P p w) w.s
  have hg : minFlow k ≤ g := (min_flow h v).trans (rate_ge_flow p h.regular v.alive)
  have hg0 : 0 ≤ g := (flow_nonneg h v).trans (rate_ge_flow p h.regular v.alive)
  have hgross : k.N ≤ gross P p w := h.ideas.trans (add_le_add_right hg 1)
  have hG := h.growth.trans hgross
  have hG0 := zero_lt_one.trans_le hG
  have hspeed : k.N ≤ 1 + p.speed * flow p w :=
    h.machines.trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_flow h v) h.speed) 1)
  have hM := (mul_pos (by norm_num : (0 : ℝ) < 2) h.trigger).le.trans v.active
  have hM' : 2 * p.T ≤ y.M := by
    exact v.active.trans ((le_mul_of_one_le_left hM hG).trans
      (le_mul_of_one_le_right (mul_nonneg hG0.le hM) (h.growth.trans hspeed)))
  have hratio : w.M / w.A * k.N ≤ y.M / y.A := by
    dsimp only [y]
    rw [relative_next P p w hG0]
    exact mul_le_mul_of_nonneg_left hspeed (h.relative.trans v.relative)
  have hrel : k.m ≤ y.M / y.A :=
    v.relative.trans ((le_mul_of_one_le_right (h.relative.trans v.relative) h.growth).trans hratio)
  obtain ⟨hn, hn'⟩ := cohort_bound h v
  have hl : 0 < y.s.L := mul_pos hn v.alive.2.2.2.1
  have hpop : y.s.L ≤ w.s.L * k.N := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hn' v.alive.2.2.2.1.le
  have ha : k.X * y.s.L ≤ y.A := by
    calc
      _ ≤ k.X * (w.s.L * k.N) := mul_le_mul_of_nonneg_left hpop h.capital.le
      _ = k.X * w.s.L * k.N := (mul_assoc _ _ _).symm
      _ ≤ w.A * gross P p w :=
        mul_le_mul v.productive hgross (zero_le_one.trans h.growth) v.knowledge.le
      _ = y.A := mul_comm _ _
  have hd : p.d * y.s.L ≤ (renewal p.r k.b - k.C) * p.η * (9 / 16 * (y.M / y.A)) := by
    calc
      _ ≤ p.d * (w.s.L * k.N) := mul_le_mul_of_nonneg_left hpop h.base
      _ = p.d * w.s.L * k.N := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right v.load (zero_le_one.trans h.growth)
      _ = (renewal p.r k.b - k.C) * p.η * (9 / 16 * (w.M / w.A * k.N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by norm_num))
        (mul_nonneg (sub_nonneg.mpr h.margin) h.efficiency)
  have hstock : k.b ≤ y.R ∧ y.R ≤ 1 :=
    stock_bounds h.renewal_rate h.slow h.reserve v.stock v.upper
      (burden_cap h v).1 (burden_cap h v).2
  have hx := accounting h.regular v.alive (flow_nonneg h v)
    (h.reserve.trans_le v.stock) v.consistent
  have hland : k.X * k.b ≤ y.s.x :=
    resources_from_accounts hl hstock.1 h.reserve h.capital hx ha
  have hprod : frontier P < z P y.s := by
    apply (h.production g hg).trans_le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos h.capital h.reserve).le
      hland (sub_pos.mpr h.regular.2.1).le)
      (capital_factor_pos h.regular (s := y.s) (h.education g hg).le hg0).le
  have hcf : P.c ≤ frontier P :=
    le_div_self h.regular.2.2.2.2.1.le (sub_pos.mpr h.regular.2.2.2.1)
      (sub_le_self _ h.regular.2.2.1.le)
  have hv : viable P y.s :=
    ⟨(h.education g hg).le, hg0, (mul_pos h.capital h.reserve).trans_le hland,
      hl, hcf.trans_lt hprod⟩
  refine ⟨⟨hv, hx, mul_pos hG0 v.knowledge, hstock.1, hstock.2, hM', hrel, ha, hd⟩,
    hv, h.education g hg, ?_⟩
  refine lt_of_le_of_ne ?_ (fun e => hprod.not_ge
    ((consumption_at_floor_iff h.regular hv).mp e.symm))
  rw [consumption_formula h.regular hv]
  exact le_max_left _ _

theorem reserve_all (h : Supports P p k) (v : Reserve P p k w) (t : ℕ) :
    Reserve P p k (run P p w t) := by
  induction t with
  | zero => exact v
  | succ t ih => rw [run_succ]; exact (reserve_step h ih).1

/-- The initial economy may be at subsistence. No future state is assumed viable. -/
theorem sustainable_escape (h : Supports P p k) (v : Reserve P p k w) (t : ℕ) :
    k.b ≤ (run P p w (t + 1)).R ∧ AboveBoth P (run P p w (t + 1)).s := by
  rw [run_succ]
  have hy := reserve_step h (reserve_all h v t)
  exact ⟨hy.1.stock, hy.2⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology
end
