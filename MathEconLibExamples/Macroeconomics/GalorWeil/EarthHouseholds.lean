/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthSolar
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthPopulation
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthLand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adoption, skill demand, household choices and a second ecological constraint

An innovation changes the skill environment by θ times the innovation rate.
The population recursion is verified against optimal births at actual per-adult
income. The sufficient initial productivity bound keeps subsistence slack or
just binding. The path is a candidate continuation until its land test passes.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar

def cohort (P : Solar) := people P.exposure P.N₀
def challenge (P : Solar) (t : ℕ) := P.exposure * P.cohort t
def school (P : Solar) (t : ℕ) := Return.E (P.challenge t)
def children (P : Solar) (t : ℕ) := births (P.gross P.cohort t) (P.challenge t)
def human (P : Solar) (t : ℕ) := Return.H (P.school t) (P.challenge t)
def wage (P : Solar) (t : ℕ) := P.gross P.cohort (t+1) / P.human t
def adult (P : Solar) (t : ℕ) :=
  P.gross P.cohort t *
    (1 - P.children t * Parent.childCost solarFamily.q solarFamily.u (P.school t))
def Ready (P : Solar) := 2 * P.upper ≤ P.A₀ * P.scale

variable {P : Solar}

theorem Regular.cohort_pos (h : P.Regular) (t : ℕ) : 0 < P.cohort t :=
  people_pos h.exposure h.population t

theorem Regular.bounds (h : P.Regular) (t : ℕ) :
    P.lower ≤ P.cohort t ∧ P.cohort t ≤ P.upper :=
  people_bounds h.exposure h.population t

theorem Regular.limit (h : P.Regular) :
    Filter.Tendsto P.cohort Filter.atTop (nhds P.target) :=
  people_tendsto h.exposure h.population

theorem Regular.challenge_pos (h : P.Regular) (t : ℕ) : 0 < P.challenge t :=
  mul_pos h.exposure (h.cohort_pos t)

theorem Regular.challenge_eq (h : P.Regular) (t : ℕ) :
    P.challenge t = P.θ * (P.η * (P.market P.cohort t).research * P.cohort t) := by
  rw [h.effort_eq h.cohort_pos t]
  unfold challenge Solar.exposure Solar.rate
  ring

theorem Regular.income (h : P.Regular) (hi : P.Ready) (t : ℕ) : 2 ≤ P.gross P.cohort t :=
  h.affluent h.cohort_pos (fun i => (h.bounds i).2) hi t

theorem Regular.human_pos (h : P.Regular) (t : ℕ) : 0 < P.human t :=
  Return.hpos (le_max_left _ _) (h.challenge_pos t).le

theorem Regular.wage_pos (h : P.Regular) (hi : P.Ready) (t : ℕ) : 0 < P.wage t :=
  div_pos (lt_of_lt_of_le (by norm_num) (h.income hi (t+1))) (h.human_pos t)

/-- A common value per effective unit reconciles offspring income with
the next cohort's service endowment under symmetry. -/
theorem Regular.offspring_income (h : P.Regular) (t : ℕ) :
    P.wage t * P.human t = P.gross P.cohort (t+1) :=
  div_mul_cancel₀ _ (h.human_pos t).ne'

theorem Regular.household (h : P.Regular) (hi : P.Ready) (t : ℕ) :
    solarFamily.IsChoice (P.gross P.cohort t) (P.wage t) (fun e => Return.H e (P.challenge t))
      (P.children t) (P.school t) :=
  family_choice (h.income hi t) (h.challenge_pos t).le (h.wage_pos hi t)

theorem Regular.quantity (h : P.Regular) (hi : P.Ready) (t : ℕ) :
    P.children t = replacement (P.challenge t) :=
  births_eq (h.income hi t) (h.challenge_pos t).le

theorem Regular.next_cohort (h : P.Regular) (hi : P.Ready) (t : ℕ) :
    P.cohort (t+1) = P.cohort t * P.children t := by
  rw [h.quantity hi t]
  exact people_succ _ _ _

theorem Regular.adult_eq (h : P.Regular) (hi : P.Ready) (t : ℕ) :
    P.adult t = P.gross P.cohort t / 4 := by
  rw [adult, h.quantity hi t]
  have he : 0 ≤ Return.E (P.challenge t) := le_max_left _ _
  have hx : 1 + Return.E (P.challenge t) ≠ 0 := by linarith
  unfold replacement Parent.childCost school solarFamily
  dsimp only
  field_simp
  ring

theorem Regular.adult_unbounded (h : P.Regular) (hi : P.Ready) :
    ∀ y : ℝ, ∃ T : ℕ, ∀ t ≥ T, y < P.adult t := by
  intro y
  obtain ⟨T, ht⟩ := h.gross_unbounded h.cohort_pos (fun i => (h.bounds i).1)
    (fun i => (h.bounds i).2) (4*y)
  refine ⟨T, fun t hT => ?_⟩
  rw [h.adult_eq hi t]
  linarith [ht t hT]

/-- No growing-cohort restriction is needed. The larger of initial and limiting
population bounds the whole transition. Initial land demand must fit renewal. -/
theorem Regular.land_iff (h : P.Regular) {r R₀ b : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hR : 1 / 2 ≤ R₀) (hR1 : R₀ ≤ 1) (hb : 0 < b) (h0 : b * P.N₀ ≤ r / 4) :
    (∀ t, 0 < stockPath r R₀ (fun i => b * P.cohort i) t) ↔
    20 * b ≤ r * P.exposure := by
  have heq : b * P.target ≤ r / 4 ↔ 20 * b ≤ r * P.exposure := by
    rw [Solar.target, ← mul_div_assoc, div_le_iff₀ h.exposure]
    constructor <;> intro hx <;> linarith only [hx]
  constructor
  · intro hs
    apply heq.mp
    by_contra! hbad
    obtain ⟨t, ht⟩ := land_overload hr hr1 (by linarith) hR1 hb
      (fun i => (h.cohort_pos i).le) h.limit hbad
    exact (hs t).ne' ht
  · intro hx
    have hcap : b * P.upper ≤ r / 4 := by
      rw [Solar.upper, mul_max_of_nonneg _ _ hb.le]
      exact max_le h0 (heq.mpr hx)
    intro t
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
      (land_safe hr hr1 hR hR1 hb.le (fun i => (h.cohort_pos i).le)
        (fun i => (h.bounds i).2) hcap t)

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth.Solar
end
