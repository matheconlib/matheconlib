/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import MathEconLibExamples.AssetPricing.ResearchSpeed
import Mathlib.Tactic.Linarith

/-!
# Competition for earlier information

Two firms are committed to completing the research program in ResearchSpeed.
Acceleration x reduces delay cost per period, up to d. The lead payment p(x-y)
is a transfer. Each firm benefits from the other's acceleration at rate s and
incurs an overlap cost bxy. These are reduced-form assumptions. We compare the
pure Nash outcome with joint surplus, allowing the speed limit to bind.

For economic context see Biais, Foucault and Moinas (2015), *Equilibrium Fast
Trading*, and Aquilina, Budish and O'Neill (2022), *Quantifying the High-Frequency
Trading Arms Race*.
-/

@[expose] public section

namespace MathEconLibExamples.InformationRace

open MathEconLib.GameTheory ResearchSpeed

variable (k : ℕ) (c d a b p s : ℝ)

/-- The private return to accelerating by x when the other firm accelerates by y. -/
noncomputable def payoff (x y : ℝ) : ℝ :=
  -complete k c d a x + p * (x - y) + s * y - b * x * y

/-- Each firm chooses a feasible reduction in delay. -/
noncomputable def game : StrategicGame Bool (fun _ ↦ Set.Icc (0 : ℝ) d) ℝ where
  payoff i u := payoff k c d a b p s (u i) (u (!i))

/-- Candidate symmetric equilibrium speed. -/
noncomputable def race : ℝ := min d (((k : ℝ) + 1 + p) / (2 * a + b))

/-- Candidate socially efficient speed. -/
noncomputable def efficient : ℝ := min d (((k : ℝ) + 1 + s) / (2 * a + 2 * b))

/-- Total firm surplus includes both overlap costs. -/
noncomputable def welfare (x y : ℝ) :=
  payoff k c d a b p s x y + payoff k c d a b p s y x

/-- Relative payments redistribute surplus at every profile. -/
theorem cancel (x y : ℝ) :
    welfare k c d a b p s x y = welfare k c d a b 0 s x y := by
  unfold welfare payoff
  ring

variable {d a b p s : ℝ}

private theorem support {m t x : ℝ} (ht : 0 < t) (hx : x ≤ d) :
    0 ≤ (m - t * min d (m / t)) * (min d (m / t) - x) := by
  rcases le_total d (m / t) with h | h
  · rw [min_eq_left h]
    exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀' ht).mp h)) (sub_nonneg.mpr hx)
  · rw [min_eq_right h, mul_div_cancel₀ _ ht.ne', sub_self, zero_mul]

variable (hb : 0 ≤ b) (ha : b < a) (hd : 0 ≤ d)
variable (hp : 0 ≤ (k : ℝ) + 1 + p) (hs : 0 ≤ (k : ℝ) + 1 + s)

include hb ha hd hp in
theorem race_mem : race k d a b p ∈ Set.Icc 0 d :=
  ⟨le_min hd (div_nonneg hp (by linarith)), min_le_left _ _⟩

include hb ha hd hs in
theorem efficient_mem : efficient k d a b s ∈ Set.Icc 0 d :=
  ⟨le_min hd (div_nonneg hs (by linarith)), min_le_left _ _⟩

include hb ha in
private theorem against_race (p s x : ℝ) (hx : x ≤ d) :
    let q := race k d a b p
    payoff k c d a b p s x q + a * (q - x) ^ 2 ≤ payoff k c d a b p s q q := by
  have h := support (m := (k : ℝ) + 1 + p) (t := 2 * a + b) (by linarith) hx
  unfold race payoff complete
  dsimp only
  linarith only [h]

include hb ha in
private theorem symmetric (p s x : ℝ) (hx : x ≤ d)
    (h : payoff k c d a b p s (race k d a b p) x ≤ payoff k c d a b p s x x) :
    x = race k d a b p := by
  have he := support (m := (k : ℝ) + 1 + p) (t := 2 * a + b) (by linarith) hx
  by_contra hn
  have ht := mul_pos (show 0 < a + b by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  unfold payoff complete race at h
  unfold race at ht
  linarith only [h, he, ht]

include hb ha hd hp in
/-- The unique pure equilibrium, including saturation and zero remaining delay. -/
theorem nash_iff (s : ℝ) (u : Bool → Set.Icc (0 : ℝ) d) :
    (game k c d a b p s).IsNash u ↔ ∀ i, (u i).val = race k d a b p := by
  rw [StrategicGame.isNash_iff]
  simp only [game, Function.update_self, Bool.not_eq_self, ne_eq, not_false_eq_true,
    Function.update_of_ne]
  constructor
  · intro h
    let x := (u false).val
    let y := (u true).val
    let m : Set.Icc (0 : ℝ) d := ⟨(x + y) / 2, by
      have hx : x ∈ Set.Icc 0 d := (u false).property
      have hy : y ∈ Set.Icc 0 d := (u true).property
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩
    have eq : x = y := by
      by_contra hn
      have h₁ := h false m
      have h₂ := h true m
      have he := mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      dsimp [m, x, y, payoff, complete, Bool.not] at h₁ h₂ he
      linarith only [h₁, h₂, he]
    have ht := h false ⟨_, race_mem k hb ha hd hp⟩
    change payoff k c d a b p s (race k d a b p) y ≤ payoff k c d a b p s x y at ht
    rw [← eq] at ht
    have hq := symmetric k c hb ha p s x (u false).property.2 ht
    intro i
    cases i
    · exact hq
    · exact eq.symm.trans hq
  · intro h i z
    rw [h i, h (!i)]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (hb.trans ha.le) (sq_nonneg _)))
      (against_race k c hb ha p s z z.property.2)

include hb ha hd hp in
/-- The formula gives an actual feasible Nash profile. -/
theorem equilibrium (s : ℝ) :
    (game k c d a b p s).IsNash (fun _ ↦ ⟨_, race_mem k hb ha hd hp⟩) :=
  (nash_iff k c hb ha hd hp s _).mpr (fun _ ↦ rfl)

/-- Residual marginal social return at the speed limit. -/
noncomputable def residual (d a b s : ℝ) :=
  (k : ℝ) + 1 + s - (2 * a + 2 * b) * efficient k d a b s

/-- Exact shortfall at any pair of speeds. The last term accounts for the cap. -/
theorem gap (d a b p s x y : ℝ) :
    let t := efficient k d a b s
    welfare k c d a b p s t t - welfare k c d a b p s x y =
      (a - b) * ((x - t) ^ 2 + (y - t) ^ 2) + b * (x + y - 2 * t) ^ 2 +
        residual k d a b s * (2 * t - x - y) := by
  unfold welfare payoff complete residual
  dsimp only
  ring

include hb ha in
/-- Every feasible asymmetric or symmetric deviation from the planner's speeds
loses at least a strictly positive coefficient times squared distance. -/
theorem planner (p s x y : ℝ) (hx : x ≤ d) (hy : y ≤ d) :
    let t := efficient k d a b s
    (a - b) * ((x - t) ^ 2 + (y - t) ^ 2) ≤
      welfare k c d a b p s t t - welfare k c d a b p s x y := by
  let t := efficient k d a b s
  have h (z : ℝ) (hz : z ≤ d) : 0 ≤ residual k d a b s * (t - z) :=
    support (m := (k : ℝ) + 1 + s) (t := 2 * a + 2 * b) (by linarith) hz
  dsimp only
  rw [gap]
  linarith only [h x hx, h y hy, mul_nonneg hb (sq_nonneg (x + y - 2 * t))]

/-- Actual loss of joint surplus at the equilibrium speeds. -/
noncomputable def damage (d a b p s : ℝ) :=
  let t := efficient k d a b s
  let q := race k d a b p
  welfare k c d a b p s t t - welfare k c d a b p s q q

/-- Exact equilibrium loss, including a planner constrained by the cap. -/
theorem damage_eq (d a b p s : ℝ) :
    let t := efficient k d a b s
    let q := race k d a b p
    damage k c d a b p s =
      2 * (a + b) * (q - t) ^ 2 + 2 * residual k d a b s * (t - q) := by
  unfold damage
  dsimp only
  rw [gap]
  ring

include hb ha in
private theorem interior (h : efficient k d a b s < d) :
    (2 * a + 2 * b) * efficient k d a b s = (k : ℝ) + 1 + s := by
  have he : efficient k d a b s = ((k : ℝ) + 1 + s) / (2 * a + 2 * b) := by
    unfold efficient at h ⊢
    exact min_eq_right ((min_lt_iff.mp h).resolve_left (lt_irrefl d)).le
  rw [he, mul_div_cancel₀ _ (by linarith : 2 * a + 2 * b ≠ 0)]

include hb ha in
/-- Excess acceleration requires spare capacity and a private lead reward plus
marginal duplication cost exceeding the benefit conferred on the rival. -/
theorem overinvest_iff (p s : ℝ) :
    efficient k d a b s < race k d a b p ↔
      efficient k d a b s < d ∧ s < p + b * efficient k d a b s := by
  rw [race, lt_min_iff, lt_div_iff₀ (by linarith : 0 < 2 * a + b)]
  exact and_congr_right fun h ↦ by
    have he := interior k hb ha h
    constructor <;> intro ht <;> linarith

include hb ha in
/-- In the arms race regime the cap correction disappears and loss is strict. -/
theorem overinvestment_loss (h : efficient k d a b s < race k d a b p) :
    damage k c d a b p s = 2 * (a + b) * (race k d a b p - efficient k d a b s) ^ 2 ∧
      0 < damage k c d a b p s := by
  have he := interior k hb ha ((overinvest_iff k hb ha p s).mp h).1
  rw [damage_eq]
  simp only [residual, he, sub_self, mul_zero, zero_mul, add_zero, true_and]
  exact mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne'))

include hb ha hd hs in
/-- Replacing the lead reward by s minus marginal overlap at the social optimum
implements that optimum uniquely. The change is a zero-sum transfer. -/
theorem implement (u : Bool → Set.Icc (0 : ℝ) d) :
    (game k c d a b (s - b * efficient k d a b s) s).IsNash u ↔
      ∀ i, (u i).val = efficient k d a b s := by
  let t := efficient k d a b s
  have ht : (2 * a + 2 * b) * t ≤ (k : ℝ) + 1 + s :=
    (le_div_iff₀' (by linarith : 0 < 2 * a + 2 * b)).mp (min_le_right _ _)
  have hn : 0 ≤ (k : ℝ) + 1 + (s - b * t) := by
    linarith [mul_nonneg (show 0 ≤ 2 * a + b by linarith)
      (show 0 ≤ t from (efficient_mem k hb ha hd hs).1)]
  have he : race k d a b (s - b * t) = t := by
    have hpos : 0 < 2 * a + b := by linarith
    unfold race
    apply le_antisymm
    · rcases lt_or_ge t d with h | h
      · exact (min_le_right _ _).trans ((div_le_iff₀' hpos).mpr
          (by linarith only [interior k hb ha h]))
      · exact (min_le_left _ _).trans h
    · exact le_min (min_le_left _ _) ((le_div_iff₀' hpos).mpr (by linarith))
  rw [nash_iff k c hb ha hd hn s u, he]

include hb ha in
/-- The opposite distortion occurs when spillovers outweigh the lead payment and
marginal duplication cost at the equilibrium speed, with room to accelerate. -/
theorem underinvest_iff (p s : ℝ) :
    race k d a b p < efficient k d a b s ↔
      race k d a b p < d ∧ p + b * race k d a b p < s := by
  rw [efficient, lt_min_iff, lt_div_iff₀ (by linarith : 0 < 2 * a + 2 * b)]
  refine and_congr_right fun h ↦ ?_
  have he : race k d a b p = ((k : ℝ) + 1 + p) / (2 * a + b) := by
    unfold race at h ⊢
    exact min_eq_right ((min_lt_iff.mp h).resolve_left (lt_irrefl d)).le
  have hm : (2 * a + b) * race k d a b p = (k : ℝ) + 1 + p := by
    rw [he, mul_div_cancel₀ _ (by linarith : 2 * a + b ≠ 0)]
  constructor <;> intro ht <;> linarith only [hm, ht]

/-- Without overlap or spillovers, the efficient speed is the single-firm
completion choice regardless of the private lead payment. -/
theorem benchmark (d a : ℝ) : efficient k d a 0 0 = reduction k d a := by
  simp [efficient, reduction]

end MathEconLibExamples.InformationRace
