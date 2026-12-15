/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module
public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologicalGrowth
public import MathEconLibExamples.Macroeconomics.GalorWeil.EcologyEconomy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Human knowledge and resource conservation

This synthetic sufficient condition assumes a resource-saving human technology:
pressure per person is inversely proportional to knowledge. Computers are absent.
This technology assumption is additional to the original demographic model.
-/
@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment

def conservation (w : World) : Scenario := ⟨1, 4 / w.A, 0, 1, 0, fun _ => 0⟩
def protect (w : World) := advance economy (conservation w) w

structure HumanBase (w : World) : Prop where
  machines : w.M = 0
  consistent : w.s.x * w.s.L = w.A * w.R
  stock : 1 / 2 ≤ w.R
  upper : w.R ≤ 1
  knowledge : 0 < w.A
  productive : 18 * w.s.L ≤ w.A
  alive : viable economy w.s
  income : 2 < z economy w.s

structure HumanReserve (w : World) : Prop extends HumanBase w where
  population : 2 ≤ w.s.L

private theorem no_flow {w : World} (h : w.M = 0) : flow (conservation w) w = 0 :=
  autonomous_eq_zero_of_le (by change w.M ≤ 1; rw [h]; norm_num)

private theorem no_engine {w : World} (h : w.M = 0) :
    engine economy (conservation w) w = economy := by simp [engine, no_flow h]

private theorem high_time {w : World} (h : HumanBase w) : time economy (z economy w.s) = 3 / 4 := by
  apply time_eq_high regular (by linarith [h.income])
  norm_num [frontier, economy]
  exact h.income.le

private theorem birth_bounds {w : World} (h : HumanBase w) :
    9 / 8 ≤ births economy w.s ∧ births economy w.s ≤ 9 / 4 := by
  have hg := regular.2.2.2.2.2.2.2.2.2 _ _ h.alive.1 h.alive.2.2.2.1
  obtain ⟨he, he1⟩ := Return.education_bounded hg
  change 0 ≤ Return.E (rate economy w.s) at he
  change Return.E (rate economy w.s) < 1 at he1
  have hc : 0 < cost economy (school economy w.s) := (positive regular h.alive).2.1
  unfold births
  rw [high_time h]
  constructor
  · apply (le_div_iff₀ hc).2
    change 9 / 8 * (1 / 3 + 1 / 3 * Return.E (rate economy w.s)) ≤ 3 / 4
    linarith
  · apply (div_le_iff₀ hc).2
    change 3 / 4 ≤ 9 / 4 * (1 / 3 + 1 / 3 * Return.E (rate economy w.s))
    linarith

private theorem base_step {w : World} (h : HumanBase w)
    (ha : 18 * (protect w).s.L ≤ (protect w).A) : HumanBase (protect w) := by
  have hf := no_flow h.machines
  have hen := no_engine h.machines
  have hg : 0 ≤ rate economy w.s := regular.2.2.2.2.2.2.2.2.2 _ _ h.alive.1 h.alive.2.2.2.1
  have hn := (positive regular h.alive).2.2.1
  have hl : 0 < (protect w).s.L := by
    change 0 < births (engine economy (conservation w) w) w.s * w.s.L
    rw [hen]; exact mul_pos hn h.alive.2.2.2.1
  have hA : 0 < (protect w).A := by
    change 0 < (1 + rate (engine economy (conservation w) w) w.s) * w.A
    rw [hen]; exact mul_pos (by linarith) h.knowledge
  have hd : burden (conservation w) w = 4 * w.s.L / w.A := by
    simp [burden, conservation, pressure]; ring
  have hD : 0 ≤ burden (conservation w) w := by
    rw [hd]; exact (div_pos (mul_pos (by norm_num) h.alive.2.2.2.1) h.knowledge).le
  have hcap : burden (conservation w) w ≤ renewal 1 (1 / 2) := by
    rw [hd, div_le_iff₀ h.knowledge]
    norm_num [renewal]
    linarith [h.productive, h.alive.2.2.2.1]
  have hs : 1 / 2 ≤ (protect w).R ∧ (protect w).R ≤ 1 :=
    stock_bounds (by norm_num [conservation]) (by norm_num [conservation])
      (by norm_num) h.stock h.upper hD hcap
  have hx : (protect w).s.x * (protect w).s.L = (protect w).A * (protect w).R :=
    accounting regular h.alive (by rw [hf]) (by linarith [h.stock]) h.consistent
  have hland : 9 ≤ (protect w).s.x := by
    apply le_of_mul_le_mul_right _ hl
    rw [hx]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hs.1)]
  have he : (protect w).s.e = Return.E (rate economy w.s) := by
    change school (engine economy (conservation w) w) w.s = _; rw [hen]; rfl
  have hgr : (protect w).s.g = rate economy w.s := by
    change rate (engine economy (conservation w) w) w.s = _; rw [hen]
  have he0 : 0 ≤ (protect w).s.e := by rw [he]; exact (Return.education_bounded hg).1
  have hg0 : 0 ≤ (protect w).s.g := by rw [hgr]; exact hg
  have hprod := Return.human_capital_choice_floor hg
  have hh : 1 / 2 ≤ Return.H (protect w).s.e (protect w).s.g := by rw [he, hgr]; exact hprod
  obtain ⟨hz, hzsq⟩ := income_sq he0 hg0 (by linarith [hland])
  have hi : 2 < z economy (protect w).s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hland)]
  refine ⟨?_, hx, hs.1, hs.2, hA, ha, ⟨he0, hg0, by linarith, hl, ?_⟩, hi⟩
  · change gross economy (conservation w) w * w.M * _ = 0
    rw [h.machines, mul_zero, zero_mul]
  · change 1 / 2 < z economy (protect w).s; linarith

theorem protect_entry {w : World} (h : HumanBase w) (he : school economy w.s = 0)
    (hprod : 18 * (9 / 4) * w.s.L ≤ (1 + rate economy w.s) * w.A) :
    HumanBase (protect w) ∧ (protect w).s.L = (9 / 4) * w.s.L ∧
      (protect w).A = (1 + rate economy w.s) * w.A := by
  have hn : births economy w.s = 9 / 4 := by
    unfold births; rw [high_time h, he]; norm_num [cost, economy]
  have hl : (protect w).s.L = (9 / 4) * w.s.L := by
    change births (engine economy (conservation w) w) w.s * w.s.L = _
    rw [no_engine h.machines, hn]
  have ha : (protect w).A = (1 + rate economy w.s) * w.A := by
    change (1 + rate (engine economy (conservation w) w) w.s) * w.A = _
    rw [no_engine h.machines]
  refine ⟨base_step h ?_, hl, ha⟩
  rw [hl, ha]; nlinarith [hprod]

private theorem growth {w : World} (h : HumanReserve w) : 5 / 4 < rate economy w.s := by
  have hl := h.alive.2.2.2.1
  have he := h.alive.1
  have hfrac : 5 / 4 < 6 * w.s.L / (13 / 2 + w.s.L) := by
    apply (lt_div_iff₀ (by linarith)).2
    linarith [h.population]
  change 5 / 4 < Historical.G w.s.e w.s.L
  unfold Historical.G
  have hh : 0 ≤ 42 * w.s.e / (1 + w.s.e) := by positivity
  linarith

theorem human_reserve_step {w : World} (h : HumanReserve w) :
    HumanReserve (protect w) ∧ AboveBoth economy (protect w).s := by
  have hn := birth_bounds h.toHumanBase
  have hg := growth h
  have hl : (protect w).s.L = births economy w.s * w.s.L := by
    change births (engine economy (conservation w) w) w.s * w.s.L = _
    rw [no_engine h.machines]
  have ha : (protect w).A = (1 + rate economy w.s) * w.A := by
    change (1 + rate (engine economy (conservation w) w) w.s) * w.A = _
    rw [no_engine h.machines]
  have hpop : 2 ≤ (protect w).s.L := by
    rw [hl]
    nlinarith [h.population, h.alive.2.2.2.1]
  have hprod : 18 * (protect w).s.L ≤ (protect w).A := by
    rw [hl, ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.productive) (show 0 ≤ 1 + rate economy w.s by linarith),
      mul_nonneg (sub_nonneg.mpr hn.2) h.alive.2.2.2.1.le]
  have hb := base_step h.toHumanBase hprod
  refine ⟨⟨hb, hpop⟩, hb.alive, ?_, ?_⟩
  · change 0 < school (engine economy (conservation w) w) w.s
    rw [no_engine h.machines]
    exact Return.education_active (by linarith)
  · rw [consumption_formula regular hb.alive]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    change 1 / 2 < (1 - 3 / 4) * z economy (protect w).s
    linarith [hb.income]

def humanPath (w : World) (t : ℕ) := protect^[t] w

theorem humanPath_succ (w : World) (t : ℕ) :
    humanPath w (t + 1) = protect (humanPath w t) := Function.iterate_succ_apply' _ _ _

theorem human_reserve_all {w : World} (h : HumanReserve w) (t : ℕ) :
    HumanReserve (humanPath w t) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [humanPath_succ]; exact (human_reserve_step ih).1

theorem human_escape {w : World} (h : HumanReserve w) (t : ℕ) :
    1 / 2 ≤ (humanPath w (t + 1)).R ∧ AboveBoth economy (humanPath w (t + 1)).s := by
  rw [humanPath_succ]
  have hn := human_reserve_step (human_reserve_all h t)
  exact ⟨hn.1.stock, hn.2⟩

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Experiment
end
