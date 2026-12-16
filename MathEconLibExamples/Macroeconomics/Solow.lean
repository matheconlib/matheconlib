/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.FixedPoints.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A discrete-time Solow economy and the Golden Rule

Capital and output are measured per unit of effective labor. With production
function `f`, saving share `s`, depreciation `δ` and gross effective-labor growth
factor `Γ > 0`, the capital update is
`((1 - δ) * k + s * f k) / Γ`. At a fixed point, investment covers depreciation
and dilution: `s * f k = (Γ - 1 + δ) * k`. Consumption is therefore output
less this net break-even investment. The coefficient `Γ - 1 + δ` need not be
positive when effective labor shrinks. These identities are algebraic and do
not require concavity or monotonicity of production. The economic domain is
`k ≥ 0`, `0 ≤ s ≤ 1`, `0 < δ ≤ 1`, and nonnegative output. The identities
use only `Γ > 0`; preservation of nonnegative capital has its own hypotheses.

For the specialization `f = Real.sqrt`, `Γ = 1`, the feasible fixed points
are zero and the selected branch `kStar s δ = (s / δ)^2`. They coincide when
saving is zero. For positive saving the latter is the unique positive fixed
point, but zero remains absorbing. On the selected branch, capital is strictly
increasing in nonnegative saving, while consumption is maximized uniquely at
saving share one half. The Golden Rule inequalities hold for all nonnegative
saving shares, in particular the economically admissible interval `[0, 1]`.

The square-root trajectory from strictly positive initial capital admits a
uniform geometric level-error bound, with an exact state-dependent adjustment
factor. This gives convergence and a limiting adjustment factor of
`1 - (Γ - 1 + δ) / (2 * Γ)`. The absorbing zero is excluded from the
contraction claim.

This example does not claim general existence of a positive steady state,
convergence for arbitrary production, or optimality along transition paths.

## References

Robert M. Solow (1956), *A Contribution to the Theory of Economic Growth*,
*Quarterly Journal of Economics* **70**(1), 65–94.
[DOI: 10.2307/1884513](https://doi.org/10.2307/1884513).
The update adapts the model to discrete time.

Edmund S. Phelps (1961), *The Golden Rule of Accumulation: A Fable for Growthmen*,
*American Economic Review* **51**(4), 638–643.
[Stable link](https://www.jstor.org/stable/1812790).
The Golden Rule here is restricted to the square-root specialization.
-/

@[expose] public section

namespace MathEconLib.Examples.Macroeconomics.Solow

open Filter
open scoped Topology

/-- Capital per unit of effective labor in the next period. -/
noncomputable def step (f : ℝ → ℝ) (s δ Γ k : ℝ) : ℝ :=
  ((1 - δ) * k + s * f k) / Γ

/-- Consumption per unit of effective labor. -/
noncomputable def consumption (f : ℝ → ℝ) (s k : ℝ) : ℝ :=
  (1 - s) * f k

/-- Nonnegative capital is preserved when the current output and saving are
nonnegative, depreciation is at most one and gross growth is positive. -/
theorem step_nonneg (f : ℝ → ℝ) (s δ Γ k : ℝ)
    (hs : 0 ≤ s) (hδ : δ ≤ 1) (hΓ : 0 < Γ)
    (hk : 0 ≤ k) (hf : 0 ≤ f k) :
    0 ≤ step f s δ Γ k :=
  div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hδ) hk)
    (mul_nonneg hs hf)) hΓ.le

/-- Zero is absorbing whenever production at zero is zero. -/
theorem isFixedPt_zero (f : ℝ → ℝ) (s δ Γ : ℝ) (hf : f 0 = 0) :
    Function.IsFixedPt (step f s δ Γ) 0 := by
  change step f s δ Γ 0 = 0
  simp [step, hf]

/-- A fixed point is exactly a capital stock at which saving covers depreciation
and dilution. No production regularity is needed for the identity. -/
theorem isFixedPt_step_iff (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ) :
    Function.IsFixedPt (step f s δ Γ) k ↔ s * f k = (Γ - 1 + δ) * k := by
  change ((1 - δ) * k + s * f k) / Γ = k ↔ _
  rw [div_eq_iff (ne_of_gt hΓ)]
  constructor <;> intro h <;> linarith only [h]

/-- At a steady state, consumption equals output less required investment. -/
theorem consumption_eq_of_isFixedPt (f : ℝ → ℝ) (s δ Γ k : ℝ) (hΓ : 0 < Γ)
    (h : Function.IsFixedPt (step f s δ Γ) k) :
    consumption f s k = f k - (Γ - 1 + δ) * k := by
  have hb := (isFixedPt_step_iff f s δ Γ k hΓ).mp h
  unfold consumption
  linarith only [hb]

/-- The selected square-root steady-state branch at unit gross growth. -/
noncomputable def kStar (s δ : ℝ) : ℝ := (s / δ) ^ 2

/-- Consumption on the selected branch. -/
noncomputable def cStar (s δ : ℝ) : ℝ := consumption Real.sqrt s (kStar s δ)

/-- The square root of the selected capital stock is saving divided by depreciation. -/
theorem sqrt_kStar (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    Real.sqrt (kStar s δ) = s / δ := by
  unfold kStar
  exact Real.sqrt_sq (div_nonneg hs hδ.le)

/-- All nonnegative fixed points of the square-root model at unit gross growth. -/
theorem sqrt_isFixedPt_iff (s δ k : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt s δ 1) k ↔ k = 0 ∨ k = kStar s δ := by
  rw [isFixedPt_step_iff Real.sqrt s δ 1 k (by norm_num)]
  constructor
  · intro h
    have hbal : s * Real.sqrt k = δ * k := by linarith only [h]
    have hsq := Real.sq_sqrt hk
    have hfac : Real.sqrt k * (s - δ * Real.sqrt k) = 0 := by
      calc
        Real.sqrt k * (s - δ * Real.sqrt k) =
            s * Real.sqrt k - δ * (Real.sqrt k) ^ 2 := by ring
        _ = 0 := by rw [hsq, hbal]; ring
    rcases mul_eq_zero.mp hfac with hz | hz
    · left
      simpa [hz] using hsq.symm
    · right
      have hr : Real.sqrt k = s / δ := by
        apply (eq_div_iff (ne_of_gt hδ)).2
        linarith only [hz]
      unfold kStar
      rw [← hr]
      exact hsq.symm
  · rintro (rfl | h)
    · simp
    · rw [h, sqrt_kStar s δ hs hδ]
      unfold kStar
      field_simp [ne_of_gt hδ]; ring

/-- The selected branch is feasible and is a fixed point. -/
theorem isFixedPt_kStar (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    Function.IsFixedPt (step Real.sqrt s δ 1) (kStar s δ) :=
  (sqrt_isFixedPt_iff s δ (kStar s δ) hs hδ (sq_nonneg _)).2 (Or.inr rfl)

/-- When saving is positive, the selected branch is the unique positive fixed point. -/
theorem existsUnique_positive_fixedPt (s δ : ℝ) (hs : 0 < s) (hδ : 0 < δ) :
    ∃! k : ℝ, 0 < k ∧ Function.IsFixedPt (step Real.sqrt s δ 1) k := by
  refine ⟨kStar s δ, ⟨?_, isFixedPt_kStar s δ hs.le hδ⟩, ?_⟩
  · unfold kStar
    exact pow_pos (div_pos hs hδ) _
  · intro k hk
    rcases (sqrt_isFixedPt_iff s δ k hs.le hδ hk.1.le).1 hk.2 with hz | hz
    · exact (ne_of_gt hk.1 hz).elim
    · exact hz

/-- With zero saving the only feasible steady state is zero. -/
theorem zeroSaving_isFixedPt_iff (δ k : ℝ) (hδ : 0 < δ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt 0 δ 1) k ↔ k = 0 := by
  rw [sqrt_isFixedPt_iff 0 δ k (by norm_num) hδ hk]
  simp [kStar]

/-- At fixed positive depreciation, higher nonnegative saving gives higher
capital on the selected branch. -/
theorem kStar_lt (s t δ : ℝ) (hs : 0 ≤ s) (hst : s < t) (hδ : 0 < δ) :
    kStar s δ < kStar t δ := by
  have ha : 0 ≤ s / δ := div_nonneg hs hδ.le
  have hab : s / δ < t / δ := (div_lt_div_iff_of_pos_right hδ).2 hst
  have hb : 0 < t / δ := lt_of_le_of_lt ha hab
  have hp := mul_pos (sub_pos.mpr hab) (add_pos_of_pos_of_nonneg hb ha)
  unfold kStar
  nlinarith only [hp]

/-- The selected branch has consumption equal to saving times the unsaved
share divided by depreciation. -/
theorem cStar_eq (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = s * (1 - s) / δ := by
  unfold cStar consumption
  rw [sqrt_kStar s δ hs hδ]
  ring

/-- The Golden Rule: one-half maximizes steady-state consumption on the selected
branch for nonnegative saving shares (in particular, shares in `[0, 1]`). -/
theorem cStar_le_goldenRule (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ ≤ cStar (1 / 2) δ := by
  rw [cStar_eq s δ hs hδ, cStar_eq (1 / 2) δ (by norm_num) hδ]
  apply (div_le_div_iff_of_pos_right hδ).2
  nlinarith only [sq_nonneg (s - 1 / 2)]

/-- The Golden Rule saving share is the unique maximizer on the selected branch. -/
theorem cStar_eq_goldenRule_iff (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 < δ) :
    cStar s δ = cStar (1 / 2) δ ↔ s = 1 / 2 := by
  constructor
  · intro h
    have h1 := (eq_div_iff (ne_of_gt hδ)).1 (cStar_eq s δ hs hδ)
    have h2 := (eq_div_iff (ne_of_gt hδ)).1
      (cStar_eq (1 / 2) δ (by norm_num) hδ)
    rw [h] at h1
    have hsq : (s - 1 / 2) ^ 2 = 0 := by nlinarith only [h1, h2]
    have hz : (s - 1 / 2) * (s - 1 / 2) = 0 := by simpa [pow_two] using hsq
    rcases mul_eq_zero.mp hz with hz | hz <;> linarith only [hz]
  · rintro rfl
    rfl

/-- A worked comparison: increasing saving above the Golden Rule raises
steady-state capital while lowering consumption. -/
theorem higherSaving_comparison :
    kStar (1 / 2) (1 / 2) < kStar (3 / 4) (1 / 2) ∧
      cStar (3 / 4) (1 / 2) < cStar (1 / 2) (1 / 2) := by
  constructor
  · exact kStar_lt _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · exact lt_of_le_of_ne
      (cStar_le_goldenRule _ _ (by norm_num) (by norm_num))
      (fun h => (by norm_num : (3 / 4 : ℝ) ≠ 1 / 2)
        ((cStar_eq_goldenRule_iff _ _ (by norm_num) (by norm_num)).1 h))

/-- With positive break-even investment, the nonnegative square-root fixed points
are zero and the selected stock. -/
theorem sqrt_isFixedPt_iff_of_growth (s δ Γ k : ℝ) (hs : 0 ≤ s)
    (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk : 0 ≤ k) :
    Function.IsFixedPt (step Real.sqrt s δ Γ) k ↔
      k = 0 ∨ k = kStar s (Γ - 1 + δ) := by
  calc
    _ ↔ Function.IsFixedPt (step Real.sqrt s (Γ - 1 + δ) 1) k := by
      rw [isFixedPt_step_iff _ _ _ _ _ hΓ,
        isFixedPt_step_iff Real.sqrt s (Γ - 1 + δ) 1 k (by norm_num)]
      ring_nf
    _ ↔ _ := sqrt_isFixedPt_iff s (Γ - 1 + δ) k hs hm hk

/-- The selected square-root stock is a fixed point under positive effective-labor
growth and positive break-even investment. -/
theorem isFixedPt_kStar_of_growth (s δ Γ : ℝ) (hs : 0 ≤ s)
    (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) :
    Function.IsFixedPt (step Real.sqrt s δ Γ) (kStar s (Γ - 1 + δ)) :=
  (sqrt_isFixedPt_iff_of_growth s δ Γ _ hs hΓ hm (sq_nonneg _)).2 (Or.inr rfl)

/-- The exact one-period level-error multiplier for square-root production.
It is defined even at the fixed point, unlike the quotient of two errors. -/
noncomputable def sqrtAdjustmentFactor (s δ Γ k kOpt : ℝ) : ℝ :=
  ((1 - δ) + s / (Real.sqrt k + Real.sqrt kOpt)) / Γ

/-- Rationalizing the difference of square roots gives an exact error
recursion, including at the fixed point. -/
theorem sqrt_step_error (s δ Γ k kOpt : ℝ) (hk : 0 ≤ k) (hOpt : 0 < kOpt)
    (hf : Function.IsFixedPt (step Real.sqrt s δ Γ) kOpt) :
    step Real.sqrt s δ Γ k - kOpt =
      sqrtAdjustmentFactor s δ Γ k kOpt * (k - kOpt) := by
  have hd : 0 < Real.sqrt k + Real.sqrt kOpt :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hOpt)
  have hroot : Real.sqrt k - Real.sqrt kOpt =
      (k - kOpt) / (Real.sqrt k + Real.sqrt kOpt) := by
    apply (eq_div_iff (ne_of_gt hd)).2
    nlinarith only [Real.sq_sqrt hk, Real.sq_sqrt hOpt.le]
  have hfix : step Real.sqrt s δ Γ kOpt = kOpt := hf
  calc
    step Real.sqrt s δ Γ k - kOpt =
        step Real.sqrt s δ Γ k - step Real.sqrt s δ Γ kOpt := by rw [hfix]
    _ = ((1 - δ) * (k - kOpt) + s * (Real.sqrt k - Real.sqrt kOpt)) / Γ := by
      unfold step
      ring
    _ = sqrtAdjustmentFactor s δ Γ k kOpt * (k - kOpt) := by
      rw [hroot]
      unfold sqrtAdjustmentFactor
      ring

/-- Every positive capital stock has a strictly positive error multiplier
strictly below one under positive saving, depreciation at most one and
positive net break-even investment. -/
theorem sqrtAdjustmentFactor_pos_lt_one (s δ Γ k : ℝ) (hs : 0 < s)
    (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk : 0 < k) :
    0 < sqrtAdjustmentFactor s δ Γ k (kStar s (Γ - 1 + δ)) ∧
      sqrtAdjustmentFactor s δ Γ k (kStar s (Γ - 1 + δ)) < 1 := by
  unfold sqrtAdjustmentFactor
  rw [sqrt_kStar _ _ hs.le hm]
  have hd : 0 < Real.sqrt k + s / (Γ - 1 + δ) :=
    add_pos (Real.sqrt_pos.2 hk) (div_pos hs hm)
  refine ⟨div_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hδ) (div_pos hs hd)) hΓ, ?_⟩
  have hbound : s / (Real.sqrt k + s / (Γ - 1 + δ)) < Γ - 1 + δ := by
    apply (div_lt_iff₀ hd).2
    have hmul : s / (Γ - 1 + δ) * (Γ - 1 + δ) = s :=
      div_mul_cancel₀ _ (ne_of_gt hm)
    have hp := mul_pos hm (Real.sqrt_pos.2 hk)
    linarith only [hmul, hp]
  apply (div_lt_iff₀ hΓ).2
  linarith only [hbound]

/-- At fixed target capital, the error multiplier weakly decreases as current
capital rises. -/
theorem sqrtAdjustmentFactor_anti (s δ Γ x y kOpt : ℝ)
    (hs : 0 ≤ s) (hΓ : 0 < Γ) (hOpt : 0 < kOpt) (hxy : x ≤ y) :
    sqrtAdjustmentFactor s δ Γ y kOpt ≤ sqrtAdjustmentFactor s δ Γ x kOpt := by
  have hden : 0 < Real.sqrt x + Real.sqrt kOpt :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hOpt)
  have hle : Real.sqrt x + Real.sqrt kOpt ≤ Real.sqrt y + Real.sqrt kOpt :=
    add_le_add (Real.sqrt_le_sqrt hxy) le_rfl
  unfold sqrtAdjustmentFactor
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_left hs hden hle)) hΓ.le

/-- The square-root update stays between current capital and the selected
positive steady state; the error factor is strictly between zero and one. -/
theorem sqrt_step_between (s δ Γ k : ℝ) (hs : 0 < s) (hδ : δ ≤ 1)
    (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk : 0 < k) :
    let kOpt := kStar s (Γ - 1 + δ)
    min k kOpt ≤ step Real.sqrt s δ Γ k ∧
      step Real.sqrt s δ Γ k ≤ max k kOpt := by
  dsimp only
  let kOpt := kStar s (Γ - 1 + δ)
  have hOpt : 0 < kOpt := pow_pos (div_pos hs hm) _
  have hf : Function.IsFixedPt (step Real.sqrt s δ Γ) kOpt :=
    isFixedPt_kStar_of_growth s δ Γ hs.le hΓ hm
  have he := sqrt_step_error s δ Γ k kOpt hk.le hOpt hf
  obtain ⟨hq0, hq1⟩ := sqrtAdjustmentFactor_pos_lt_one s δ Γ k hs hδ hΓ hm hk
  change 0 < sqrtAdjustmentFactor s δ Γ k kOpt at hq0
  change sqrtAdjustmentFactor s δ Γ k kOpt < 1 at hq1
  change min k kOpt ≤ step Real.sqrt s δ Γ k ∧
    step Real.sqrt s δ Γ k ≤ max k kOpt
  rcases le_total k kOpt with h | h
  · rw [min_eq_left h, max_eq_right h]
    have h₁ := mul_nonneg hq0.le (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right hq1.le (sub_nonneg.mpr h)
    constructor <;> linarith only [he, h₁, h₂]
  · rw [min_eq_right h, max_eq_left h]
    have h₁ := mul_nonneg hq0.le (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_right hq1.le (sub_nonneg.mpr h)
    constructor <;> linarith only [he, h₁, h₂]

/-- Capital along the discrete square-root Solow trajectory. -/
noncomputable def sqrtCapitalPath (s δ Γ k₀ : ℝ) : ℕ → ℝ
  | 0 => k₀
  | t + 1 => step Real.sqrt s δ Γ (sqrtCapitalPath s δ Γ k₀ t)

/-- Uniform geometric error bound from any strictly positive initial stock.
The contraction factor depends on the smaller of initial and steady capital;
there is no claim of uniform contraction all the way down to absorbing zero. -/
theorem sqrtCapitalPath_geometric_bound (s δ Γ k₀ : ℝ) (hs : 0 < s)
    (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk₀ : 0 < k₀) :
    let kOpt := kStar s (Γ - 1 + δ)
    let q := sqrtAdjustmentFactor s δ Γ (min k₀ kOpt) kOpt
    0 < q ∧ q < 1 ∧ ∀ t : ℕ,
      min k₀ kOpt ≤ sqrtCapitalPath s δ Γ k₀ t ∧
      sqrtCapitalPath s δ Γ k₀ t ≤ max k₀ kOpt ∧
      |sqrtCapitalPath s δ Γ k₀ t - kOpt| ≤ q ^ t * |k₀ - kOpt| := by
  dsimp only
  let kOpt := kStar s (Γ - 1 + δ)
  let q := sqrtAdjustmentFactor s δ Γ (min k₀ kOpt) kOpt
  let K := sqrtCapitalPath s δ Γ k₀
  have hOpt : 0 < kOpt := pow_pos (div_pos hs hm) _
  have hmin : 0 < min k₀ kOpt := lt_min hk₀ hOpt
  have hf : Function.IsFixedPt (step Real.sqrt s δ Γ) kOpt :=
    isFixedPt_kStar_of_growth s δ Γ hs.le hΓ hm
  obtain ⟨hq0, hq1⟩ :=
    sqrtAdjustmentFactor_pos_lt_one s δ Γ (min k₀ kOpt) hs hδ hΓ hm hmin
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < q ∧ q < 1 ∧ ∀ t : ℕ,
    min k₀ kOpt ≤ K t ∧ K t ≤ max k₀ kOpt ∧
      |K t - kOpt| ≤ q ^ t * |k₀ - kOpt|
  refine ⟨hq0, hq1, ?_⟩
  intro t
  induction t with
  | zero =>
    change min k₀ kOpt ≤ k₀ ∧ k₀ ≤ max k₀ kOpt ∧
      |k₀ - kOpt| ≤ q ^ 0 * |k₀ - kOpt|
    exact ⟨min_le_left _ _, le_max_left _ _, by simp⟩
  | succ t ih =>
    obtain ⟨hl, hu, herr⟩ := ih
    have hkt : 0 < K t := lt_of_lt_of_le hmin hl
    have hb := sqrt_step_between s δ Γ (K t) hs hδ hΓ hm hkt
    change min (K t) kOpt ≤ K (t + 1) ∧ K (t + 1) ≤ max (K t) kOpt at hb
    refine ⟨(le_min hl (min_le_right _ _)).trans hb.1,
      hb.2.trans (max_le hu (le_max_right _ _)), ?_⟩
    have he := sqrt_step_error s δ Γ (K t) kOpt hkt.le hOpt hf
    change K (t + 1) - kOpt = _ at he
    have hq := sqrtAdjustmentFactor_anti s δ Γ (min k₀ kOpt) (K t) kOpt
      hs.le hΓ hOpt hl
    change sqrtAdjustmentFactor s δ Γ (K t) kOpt ≤ q at hq
    have hp := (sqrtAdjustmentFactor_pos_lt_one s δ Γ (K t) hs hδ hΓ hm hkt).1
    change 0 < sqrtAdjustmentFactor s δ Γ (K t) kOpt at hp
    calc
      |K (t + 1) - kOpt| =
          sqrtAdjustmentFactor s δ Γ (K t) kOpt * |K t - kOpt| := by
            rw [he, abs_mul, abs_of_pos hp]
      _ ≤ q * |K t - kOpt| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      _ ≤ q * (q ^ t * |k₀ - kOpt|) := mul_le_mul_of_nonneg_left herr hq0.le
      _ = q ^ (t + 1) * |k₀ - kOpt| := by rw [pow_succ]; ring

/-- A positive square-root capital path is nondecreasing below its steady stock
and nonincreasing above it. -/
theorem sqrtCapitalPath_monotone_toward_kStar (s δ Γ k₀ : ℝ) (hs : 0 < s)
    (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk₀ : 0 < k₀) :
    let kOpt := kStar s (Γ - 1 + δ)
    let K := sqrtCapitalPath s δ Γ k₀
    (k₀ ≤ kOpt → Monotone K) ∧ (kOpt ≤ k₀ → Antitone K) := by
  dsimp only
  let kOpt := kStar s (Γ - 1 + δ)
  let K := sqrtCapitalPath s δ Γ k₀
  have hOpt : 0 < kOpt := pow_pos (div_pos hs hm) _
  have hb := (sqrtCapitalPath_geometric_bound s δ Γ k₀ hs hδ hΓ hm hk₀).2.2
  have hstep (t : ℕ) : min (K t) kOpt ≤ K (t + 1) ∧ K (t + 1) ≤ max (K t) kOpt :=
    sqrt_step_between s δ Γ (K t) hs hδ hΓ hm ((lt_min hk₀ hOpt).trans_le (hb t).1)
  constructor
  · intro hk
    apply monotone_nat_of_le_succ
    intro t
    have ht : K t ≤ kOpt := (hb t).2.1.trans_eq (max_eq_right hk)
    simpa only [min_eq_left ht] using (hstep t).1
  · intro hk
    apply antitone_nat_of_succ_le
    intro t
    have ht : kOpt ≤ K t := (min_eq_right hk).symm.le.trans (hb t).1
    simpa only [max_eq_left ht] using (hstep t).2

/-- Every strictly positive initial square-root capital stock converges to the
selected positive steady state. The geometric bound supplies a direct proof. -/
theorem sqrtCapitalPath_tendsto (s δ Γ k₀ : ℝ) (hs : 0 < s)
    (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk₀ : 0 < k₀) :
    Filter.Tendsto (sqrtCapitalPath s δ Γ k₀) Filter.atTop
      (𝓝 (kStar s (Γ - 1 + δ))) := by
  let kOpt := kStar s (Γ - 1 + δ)
  let q := sqrtAdjustmentFactor s δ Γ (min k₀ kOpt) kOpt
  have h := sqrtCapitalPath_geometric_bound s δ Γ k₀ hs hδ hΓ hm hk₀
  change 0 < q ∧ q < 1 ∧ ∀ t : ℕ,
    min k₀ kOpt ≤ sqrtCapitalPath s δ Γ k₀ t ∧
    sqrtCapitalPath s δ Γ k₀ t ≤ max k₀ kOpt ∧
    |sqrtCapitalPath s δ Γ k₀ t - kOpt| ≤ q ^ t * |k₀ - kOpt| at h
  obtain ⟨hq0, hq1, hb⟩ := h
  have hlim : Filter.Tendsto (fun t : ℕ => q ^ t * |k₀ - kOpt|)
      Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const |k₀ - kOpt|
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨N, fun t ht => ?_⟩
  have hsmall := hN t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (pow_nonneg hq0.le _) (abs_nonneg _))] at hsmall
  rw [Real.dist_eq]
  exact (hb t).2.2.trans_lt hsmall

/-- At the steady state the exact error multiplier has the familiar local
adjustment rate, expressed in terms of gross growth and break-even cost. -/
theorem sqrtAdjustmentFactor_at_kStar (s δ Γ : ℝ) (hs : 0 < s)
    (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) :
    sqrtAdjustmentFactor s δ Γ (kStar s (Γ - 1 + δ))
      (kStar s (Γ - 1 + δ)) = 1 - (Γ - 1 + δ) / (2 * Γ) := by
  unfold sqrtAdjustmentFactor
  rw [sqrt_kStar _ _ hs.le hm]
  have hden : 0 < s / (Γ - 1 + δ) + s / (Γ - 1 + δ) :=
    add_pos (div_pos hs hm) (div_pos hs hm)
  have hhalf : s / (s / (Γ - 1 + δ) + s / (Γ - 1 + δ)) =
      (Γ - 1 + δ) / 2 := by
    apply (div_eq_iff (ne_of_gt hden)).2
    have hmul : s / (Γ - 1 + δ) * (Γ - 1 + δ) = s :=
      div_mul_cancel₀ _ (ne_of_gt hm)
    linarith only [hmul]
  rw [hhalf]
  field_simp [ne_of_gt hΓ]; ring

/-- The error multiplier converges to the exact local adjustment rate along
every strictly positive trajectory, including a stationary trajectory. -/
theorem sqrtCapitalPath_factor_tendsto (s δ Γ k₀ : ℝ) (hs : 0 < s)
    (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk₀ : 0 < k₀) :
    Filter.Tendsto (fun t : ℕ => sqrtAdjustmentFactor s δ Γ
      (sqrtCapitalPath s δ Γ k₀ t) (kStar s (Γ - 1 + δ))) Filter.atTop
      (𝓝 (1 - (Γ - 1 + δ) / (2 * Γ))) := by
  let kOpt := kStar s (Γ - 1 + δ)
  have hk : 0 < kOpt := pow_pos (div_pos hs hm) _
  have hK := sqrtCapitalPath_tendsto s δ Γ k₀ hs hδ hΓ hm hk₀
  have hroot : Filter.Tendsto (fun t : ℕ => Real.sqrt (sqrtCapitalPath s δ Γ k₀ t))
      Filter.atTop (𝓝 (Real.sqrt kOpt)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hK
  have hden : Real.sqrt kOpt + Real.sqrt kOpt ≠ 0 :=
    ne_of_gt (add_pos (Real.sqrt_pos.2 hk) (Real.sqrt_pos.2 hk))
  have hlim := ((tendsto_const_nhds (x := 1 - δ)).add
    ((tendsto_const_nhds (x := s)).div (hroot.add tendsto_const_nhds) hden)).div_const Γ
  change Filter.Tendsto (fun t : ℕ => sqrtAdjustmentFactor s δ Γ
      (sqrtCapitalPath s δ Γ k₀ t) kOpt) Filter.atTop
      (𝓝 (sqrtAdjustmentFactor s δ Γ kOpt kOpt)) at hlim
  rw [sqrtAdjustmentFactor_at_kStar s δ Γ hs hΓ hm] at hlim
  exact hlim

/-- A nonstationary positive trajectory never reaches the positive fixed point
in finitely many periods. In particular, the level-error ratio is defined. -/
theorem sqrtCapitalPath_ne_kStar (s δ Γ k₀ : ℝ) (hs : 0 < s)
    (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk₀ : 0 < k₀)
    (hne : k₀ ≠ kStar s (Γ - 1 + δ)) (t : ℕ) :
    sqrtCapitalPath s δ Γ k₀ t ≠ kStar s (Γ - 1 + δ) := by
  let kOpt := kStar s (Γ - 1 + δ)
  let K := sqrtCapitalPath s δ Γ k₀
  have hk : 0 < kOpt := pow_pos (div_pos hs hm) _
  have hmin : 0 < min k₀ kOpt := lt_min hk₀ hk
  have hb := (sqrtCapitalPath_geometric_bound s δ Γ k₀ hs hδ hΓ hm hk₀).2.2
  have hf : Function.IsFixedPt (step Real.sqrt s δ Γ) kOpt :=
    isFixedPt_kStar_of_growth s δ Γ hs.le hΓ hm
  change K t ≠ kOpt
  induction t with
  | zero => exact hne
  | succ n ih =>
    have hkn : 0 < K n := hmin.trans_le (hb n).1
    have hp := (sqrtAdjustmentFactor_pos_lt_one s δ Γ (K n) hs hδ hΓ hm hkn).1
    have he := sqrt_step_error s δ Γ (K n) kOpt hkn.le hk hf
    change K (n + 1) - kOpt = _ at he
    intro heq
    rw [heq, sub_self] at he
    exact ih (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hp.ne'))

/-- For a nonstationary positive trajectory, the ratio of successive level
errors converges to the exact local adjustment rate. -/
theorem sqrtCapitalPath_error_ratio_tendsto (s δ Γ k₀ : ℝ) (hs : 0 < s)
    (hδ : δ ≤ 1) (hΓ : 0 < Γ) (hm : 0 < Γ - 1 + δ) (hk₀ : 0 < k₀)
    (hne : k₀ ≠ kStar s (Γ - 1 + δ)) :
    let kOpt := kStar s (Γ - 1 + δ)
    Filter.Tendsto (fun t : ℕ =>
      (sqrtCapitalPath s δ Γ k₀ (t + 1) - kOpt) /
        (sqrtCapitalPath s δ Γ k₀ t - kOpt)) Filter.atTop
      (𝓝 (1 - (Γ - 1 + δ) / (2 * Γ))) := by
  dsimp only
  let kOpt := kStar s (Γ - 1 + δ)
  let K := sqrtCapitalPath s δ Γ k₀
  have hk : 0 < kOpt := pow_pos (div_pos hs hm) _
  have hmin : 0 < min k₀ kOpt := lt_min hk₀ hk
  have hb := (sqrtCapitalPath_geometric_bound s δ Γ k₀ hs hδ hΓ hm hk₀).2.2
  have hf : Function.IsFixedPt (step Real.sqrt s δ Γ) kOpt :=
    isFixedPt_kStar_of_growth s δ Γ hs.le hΓ hm
  have heq : (fun t : ℕ => (K (t + 1) - kOpt) / (K t - kOpt)) =
      (fun t : ℕ => sqrtAdjustmentFactor s δ Γ (K t) kOpt) := by
    funext t
    have hkt : 0 < K t := hmin.trans_le (hb t).1
    have hnt := sqrtCapitalPath_ne_kStar s δ Γ k₀ hs hδ hΓ hm hk₀ hne t
    apply (div_eq_iff (sub_ne_zero.mpr hnt)).2
    exact sqrt_step_error s δ Γ (K t) kOpt hkt.le hk hf
  change Filter.Tendsto (fun t : ℕ => (K (t + 1) - kOpt) / (K t - kOpt))
    Filter.atTop (𝓝 (1 - (Γ - 1 + δ) / (2 * Γ)))
  rw [heq]
  exact sqrtCapitalPath_factor_tendsto s δ Γ k₀ hs hδ hΓ hm hk₀

end MathEconLib.Examples.Macroeconomics.Solow
