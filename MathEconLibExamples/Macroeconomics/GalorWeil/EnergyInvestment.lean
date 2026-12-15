/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EnergyResearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Investment and direction of research

The entrant pays for research even on failure. Only a qualified discovery
earns a license. Net of the displaced incumbent's operating cost, the entrant
chooses how much of the unit service to supply. Profit is evaluated at the
optimal deployment before the laboratory chooses effort. Each project has
its own research productivity and energy use.

The laboratory has one slot. It can leave the slot unused or select a
project from a menu. Its funding in the numeraire is separate from subsistence
consumption. `funded` gives a sufficient productive endowment for the research
labor bill. Pressure charges are transfers, with physical use counted in `draw`.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy

variable {m : Market} {j l : Project} {e x : ℝ}

theorem cost_pos (h : Admissible m j) : 0 < cost m j :=
  add_pos_of_pos_of_nonneg (div_pos h.labor h.productivity)
    (mul_nonneg (mul_nonneg (add_nonneg zero_le_one h.discount.1) h.price) h.footprint)

theorem horizon_pos (h : Admissible m j) : 0 < horizon m :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg h.discount.1 (sub_nonneg.mpr h.displacement.2))

theorem adoption_unique (h : Admissible m j) (hx : UnitChoice x)
    (hne : x ≠ deploy m j) : profit m j x < profit m j (deploy m j) :=
  choose_strict h.installation hx hne

theorem research_value (m : Market) (j : Project) (e : ℝ) :
    payoff m j e (deploy m j) = reward (j.pass * prize m j) (cost m j) e := by
  unfold payoff reward prize cost computing forgone
  ring

theorem research_unique (h : Admissible m j) (he : UnitChoice e)
    (hne : e ≠ effort m j) : payoff m j e (deploy m j) < score m j := by
  rw [research_value]
  exact choose_strict (cost_pos h) he hne

theorem score_attained (m : Market) (j : Project) :
    payoff m j (effort m j) (deploy m j) = score m j := research_value m j _

/-- Joint optimality also covers off-path deployment choices at zero effort. -/
theorem best_response (h : Admissible m j) (he : UnitChoice e) (hx : UnitChoice x) :
    payoff m j e x ≤ score m j := by
  have hp : profit m j x ≤ profit m j (deploy m j) := choose_optimal h.installation hx
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (horizon_pos h).le) (mul_nonneg he.1 h.pass.1)
  calc
    _ ≤ payoff m j e (deploy m j) := by unfold payoff; linarith
    _ = reward (j.pass * prize m j) (cost m j) e := research_value m j e
    _ ≤ score m j := choose_optimal (cost_pos h) he

theorem chance_unit (h : Admissible m j) : UnitChoice (chance m j) := by
  have he : UnitChoice (effort m j) := choose_feasible _ _
  exact ⟨mul_nonneg he.1 h.pass.1,
    (mul_le_of_le_one_right he.1 h.pass.2).trans he.2⟩

theorem score_nonneg (h : Admissible m j) : 0 ≤ score m j := by
  have hm := best_response h (e := 0) (x := 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
  simpa [payoff, forgone, computing] using hm

/-- A single lab can also choose inactivity, which has payoff zero. -/
def Wins (m : Market) (menu : Project → Prop) (j : Project) : Prop :=
  menu j ∧ UnitChoice (effort m j) ∧ UnitChoice (deploy m j) ∧
  0 ≤ payoff m j (effort m j) (deploy m j) ∧
  ∀ l, menu l → ∀ e x, UnitChoice e → UnitChoice x →
    payoff m l e x ≤ payoff m j (effort m j) (deploy m j)

theorem wins_iff {menu : Project → Prop} (hj : menu j)
    (h : ∀ l, menu l → Admissible m l) :
    Wins m menu j ↔ ∀ l, menu l → score m l ≤ score m j := by
  constructor
  · intro hw l hl
    simpa only [score_attained] using
      hw.2.2.2.2 l hl (effort m l) (deploy m l) (choose_feasible _ _) (choose_feasible _ _)
  · intro ht
    refine ⟨hj, choose_feasible _ _, choose_feasible _ _, ?_, ?_⟩
    · rw [score_attained]
      exact score_nonneg (h j hj)
    · intro l hl e x he hx
      rw [score_attained]
      exact (best_response (h l hl) he hx).trans (ht l hl)

/-- AI assistance raises research productivity while leaving the design's
operating characteristics and qualification standard unchanged. -/
def assist (j : Project) (a : ℝ) : Project := {j with productivity := a}

theorem effort_mono (h : Admissible m j) {a : ℝ} (ha : j.productivity ≤ a) :
    effort m j ≤ effort m (assist j a) := by
  have h' : Admissible m (assist j a) :=
    ⟨h.price, h.discount, h.displacement, h.avoided, h.installation, h.pass,
      h.labor, h.productivity.trans_le ha, h.footprint⟩
  have hl : cost m (assist j a) ≤ cost m j :=
    by
      simp only [cost, assist]
      linarith [div_le_div_of_nonneg_left h.labor.le h.productivity ha]
  exact choose_mono_cost (b := j.pass * prize m j) (cost_pos h') hl

theorem chance_mono (h : Admissible m j) {a : ℝ} (ha : j.productivity ≤ a) :
    chance m j ≤ chance m (assist j a) :=
  mul_le_mul_of_nonneg_right (effort_mono h ha) h.pass.1

/-- The foregone numeraire output fits within the initial labor endowment. -/
theorem funded (h : Admissible m j) (he : UnitChoice e) {W : ℝ}
    (hw : j.labor / j.productivity / 2 ≤ W) :
    0 ≤ forgone j e ∧ 0 ≤ W - forgone j e := by
  have hw' := div_pos h.labor h.productivity
  have hsq : e ^ 2 ≤ 1 := by nlinarith [he.1, he.2]
  unfold forgone
  constructor
  · exact div_nonneg (mul_nonneg hw'.le (sq_nonneg e)) (by norm_num)
  · linarith [mul_le_of_le_one_right hw'.le hsq]

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Energy
end
