/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith

/-!
# Timing an irreversible investment

Before installation the agent controls a discounted finite Markov model M.
Installation ends that choice and delivers net present value g at the
current state. For a sensor, take g to be the installed model's optimal
value net of running costs, less the one-time installation cost. Waiting
earns the current return and preserves the choice next period. Permanent
abandonment means operating M forever, without a salvage payment.

The value is the least table dominating both installation and every
continuation action. This gives local certificates for abandonment even
when investment is attractive elsewhere. Ties are allowed.

See Dixit and Pindyck (1994), *Investment under Uncertainty*, ch. 2,
and Puterman (1994), *Markov Decision Processes*, ch. 6.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal

namespace MathEconLib.DynamicProgramming.InvestmentTiming

variable {S A : Type*} [Fintype S] (M : Model S A) (β : ℝ≥0) (hβ : β < 1)
  (g : S → ℝ)

/-- One more period with the option to invest immediately. -/
def step (v : S → ℝ) (s : S) : ℝ := max (bellman M β v s) (g s)

include hβ in
/-- The exercise opportunity preserves the discount contraction. -/
theorem step_contracts : ContractingWith β (step M β g) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  refine le_trans ?_ ((contracts M β hβ).2.dist_le_mul v w)
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      norm_le_pi_norm (bellman M β v - bellman M β w) s)

/-- Value before deciding whether to exercise the option. -/
def value : S → ℝ := ContractingWith.fixedPoint _ (step_contracts M β hβ g)

/-- Waiting optimally for one period and installing now exhaust the choices. -/
theorem value_eq (s : S) :
    value M β hβ g s = max (bellman M β (value M β hβ g) s) (g s) :=
  (congrFun (step_contracts M β hβ g).fixedPoint_isFixedPt s).symm

/-- Certify a proposed value table by local equalities. -/
theorem value_eq_of_step {v : S → ℝ}
    (hv : ∀ s, v s = max (bellman M β v s) (g s)) : value M β hβ g = v :=
  ((step_contracts M β hβ g).fixedPoint_unique (funext fun s ↦ (hv s).symm)).symm

include hβ in
private theorem compare_step {v w : S → ℝ}
    (hv : v ≤ step M β g v) (hw : step M β g w ≤ w) : v ≤ w := by
  intro s
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v j - w j)
    ⟨s, Finset.mem_univ s⟩
  suffices h : v i - w i ≤ 0 from sub_nonpos.mp ((hi s (Finset.mem_univ s)).trans h)
  by_contra! hp
  have hm : max (bellman M β w i) (g i) ≤ w i := hw i
  rcases le_max_iff.mp (show v i ≤ max (bellman M β v i) (g i) from hv i) with h | h
  · obtain ⟨a, ha, he⟩ := attained M β v i
    have hu := h.trans_eq he
    have hl := (score_le_bellman M β w i ha).trans (max_le_iff.mp hm).1
    have hd := (M.row i a).expect_mono (fun j ↦ v j - w j) (fun _ ↦ v i - w i)
      (fun j ↦ hi j (Finset.mem_univ j))
    rw [FinDist.expect_sub, FinDist.expect_const] at hd
    unfold score at hu hl
    linarith only [hu, hl, mul_le_mul_of_nonneg_left hd β.coe_nonneg,
      mul_lt_mul_of_pos_right (show (β : ℝ) < 1 from hβ) hp]
  · exact (not_le.mpr hp) (sub_nonpos.mpr (h.trans (max_le_iff.mp hm).2))

/-- The least upper bound certificate covering installation and all controls. -/
theorem isLeast_value :
    IsLeast {w : S → ℝ | ∀ s, g s ≤ w s ∧ ∀ a ∈ M.menu s, score M β w s a ≤ w s}
      (value M β hβ g) := by
  have hv : step M β g (value M β hβ g) = value M β hβ g :=
    (step_contracts M β hβ g).fixedPoint_isFixedPt
  constructor
  · intro s
    have h := max_le_iff.mp (show max (bellman M β (value M β hβ g) s) (g s) ≤
      value M β hβ g s from hv.le s)
    exact ⟨h.2, fun a ha ↦ (score_le_bellman _ _ _ _ ha).trans h.1⟩
  · intro w hw
    exact compare_step M β hβ g hv.ge fun s ↦
      max_le (Finset.sup'_le _ _ (hw s).2) (hw s).1

/-- The option is worth at least as much as operating without investment forever. -/
theorem baseline_le : valueFunction M β hβ ≤ value M β hβ g := by
  apply compare_step M β hβ g _ (step_contracts M β hβ g).fixedPoint_isFixedPt.le
  intro s
  exact (congrFun (fixed M β hβ) s).ge.trans (le_max_left _ _)

/-- Exact exercise test. The alternative retains the option next period. -/
theorem install_iff (s : S) :
    value M β hβ g s = g s ↔ bellman M β (value M β hβ g) s ≤ g s := by
  conv_lhs => lhs; rw [value_eq]
  exact max_eq_right_iff

/-- A feasible waiting control attains the option value exactly when waiting
weakly beats immediate exercise. -/
theorem defer_iff (s : S) :
    (∃ a ∈ M.menu s, score M β (value M β hβ g) s a = value M β hβ g s) ↔
      g s ≤ bellman M β (value M β hβ g) s := by
  constructor
  · rintro ⟨a, ha, he⟩
    exact ((isLeast_value M β hβ g).1 s).1.trans
      (he.ge.trans (score_le_bellman M β _ s ha))
  · intro h
    obtain ⟨a, ha, he⟩ := attained M β (value M β hβ g) s
    exact ⟨a, ha, he.symm.trans ((max_eq_left h).symm.trans (value_eq M β hβ g s).symm)⟩

/-- Strict deferral beats both irreversible choices. -/
theorem strict_defer_iff (s : S) :
    max (g s) (valueFunction M β hβ s) < value M β hβ g s ↔
      max (g s) (valueFunction M β hβ s) < bellman M β (value M β hβ g) s := by
  conv_lhs => rhs; rw [value_eq]
  rw [lt_max_iff, or_iff_left (not_lt.mpr (le_max_left _ _))]

/-- Abandonment is optimal at s iff there is a global certificate covering
all remaining opportunities and tight at the no-investment value at s. -/
theorem abandon_iff (s : S) :
    value M β hβ g s = valueFunction M β hβ s ↔
      ∃ w : S → ℝ, w s = valueFunction M β hβ s ∧
        ∀ i, g i ≤ w i ∧ ∀ a ∈ M.menu i, score M β w i a ≤ w i := by
  constructor
  · exact fun h ↦ ⟨_, h, (isLeast_value M β hβ g).1⟩
  · rintro ⟨w, he, hw⟩
    exact le_antisymm (((isLeast_value M β hβ g).2 hw s).trans_eq he)
      (baseline_le M β hβ g s)

/-- Abandonment is optimal everywhere precisely when the stand-alone
comparison fails to show a strict gain anywhere. -/
theorem abandon_everywhere_iff :
    value M β hβ g = valueFunction M β hβ ↔ g ≤ valueFunction M β hβ := by
  constructor
  · intro he s
    exact ((isLeast_value M β hβ g).1 s).1.trans_eq (congrFun he s)
  · intro h
    apply value_eq_of_step
    intro s
    rw [fixed, max_eq_left (h s)]

/-- Given the gross installed model P and an upfront price k, compare the
price with the surplus over waiting. P's rewards already include running
costs. The continuation retains the opportunity to install at later prices. -/
theorem install_price_iff {B : Type*} (P : Model S B) (k : S → ℝ) (s : S) :
    value M β hβ (valueFunction P β hβ - k) s = valueFunction P β hβ s - k s ↔
      k s ≤ valueFunction P β hβ s -
        bellman M β (value M β hβ (valueFunction P β hβ - k)) s := by
  rw [← Pi.sub_apply, install_iff, Pi.sub_apply]
  constructor <;> intro h <;> linarith

/-- Raising installation costs by at most d reduces option value by at most
d. The cost can be paid at most once. -/
theorem value_le_add {f : S → ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ s, g s ≤ f s + d) :
    ∀ s, value M β hβ g s ≤ value M β hβ f s + d := by
  suffices hbound : value M β hβ g ≤ (fun s ↦ value M β hβ f s + d) from hbound
  apply (isLeast_value M β hβ g).2
  intro s
  have hf := (isLeast_value M β hβ f).1 s
  refine ⟨(h s).trans (add_le_add hf.1 le_rfl), ?_⟩
  intro a ha
  have hu := hf.2 a ha
  have he := (M.row s a).expect_add (value M β hβ f) (fun _ ↦ d)
  rw [FinDist.expect_const] at he
  unfold score at hu ⊢
  change _ + (β : ℝ) * (M.row s a).expect (value M β hβ f + fun _ ↦ d) ≤ _
  rw [he]
  linarith only [hu, mul_le_mul_of_nonneg_right (show (β : ℝ) ≤ 1 from hβ.le) hd]

/-- If installation was optimal, a strictly positive permanent cut in the
upfront cost makes it strictly better than waiting, even after reoptimization. -/
theorem strict_install_of_cut {d : ℝ} (hd : 0 < d) (s : S)
    (hi : value M β hβ g s = g s) :
    bellman M β (value M β hβ (fun i ↦ g i + d)) s < g s + d := by
  have hb := value_le_add M β hβ (fun i ↦ g i + d) (f := g) hd.le (fun _ ↦ le_rfl)
  obtain ⟨a, ha, he⟩ := attained M β (value M β hβ (fun i ↦ g i + d)) s
  have hu := ((isLeast_value M β hβ g).1 s).2 a ha
  have hx := (M.row s a).expect_mono _ _ hb
  have hy := (M.row s a).expect_add (value M β hβ g) (fun _ ↦ d)
  rw [FinDist.expect_const] at hy
  have hh := mul_le_mul_of_nonneg_left (hx.trans_eq hy) β.coe_nonneg
  rw [he]
  unfold score at hu ⊢
  linarith only [hi, hu, hh, mul_lt_mul_of_pos_right (show (β : ℝ) < 1 from hβ) hd]

end MathEconLib.DynamicProgramming.InvestmentTiming

end
