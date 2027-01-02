/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Optimization.DepletionTreaty
public import MathEconLib.Optimization.NaturalCapital
public import MathEconLib.Optimization.RecoveryDecision
public import MathEconLib.Optimization.RestoredHarvest
public import MathEconLib.Optimization.TransitionBudget
public import MathEconLib.Optimization.TransitionRelief
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ecological transition with a common public budget

Fix harvest x. The pooled authority funds required repair and overlapping worker and
community relief. A balanced, compliance-contingent treaty is required but has zero net
pooled cost. The participating jurisdictions have no separate liquidity constraints.

After these obligations, optional targets (for example further conservation and wage
insurance) have weighted squared shortfall losses. Residual money can be kept at par
or invested in inherited natural capital. A separate protection decision has statewise
net gain g, excluding a possible study fee. Information arrives before that choice but
does not change the returns to other programs. The fee reduces the available budget once.

The set of mandatory bills and the linear return are parameters of the allocation theorem.
The first two results construct these inputs from the resource models. The last result
compares the two attained branch maxima, including the full displacement of other uses.
-/

@[expose] public noncomputable section

namespace MathEconLib.Optimization.EcologicalTransition

open MathEconLib.Probability QuadraticKnapsack TransitionBudget

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Minimum pooled bill at a legal and repairable catch. The treaty condition
is exactly the aggregate deterrence test. Its transfers cancel in the pooled account. -/
theorem least_bill (j : J) (C D F : J → ℝ) (b : ℝ)
    (ht : (1 - b) * (∑ i, (D i - C i)) ≤ b * (∑ i, (C i - F i)))
    (loss : I → ℝ) (floor : ℝ) {x Q K d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hcap : x ≤ min Q (K / d)) :
    IsLeast {m : ℝ | ∃ (w : I → ℝ) (grant repair : ℝ) (t : J → ℝ),
      (∀ i, 0 ≤ w i ∧ loss i ≤ w i) ∧ 0 ≤ grant ∧ floor ≤ (∑ i, w i) + grant ∧
      0 ≤ x ∧ x ≤ Q ∧ d * x ≤ repair ∧ repair ≤ K ∧
      (∑ i, t i) = 0 ∧ (∀ i, (1 - b) * D i + b * F i ≤ C i + t i) ∧
      (∑ i, w i) + grant + p * repair + (∑ i, t i) = m}
      (max (∑ i, max 0 (loss i)) floor + p * (d * x)) := by
  obtain ⟨t, ht0, hic⟩ := (DepletionTreaty.treaty_iff j C D F b).2 ht
  obtain ⟨hq, hk⟩ := (RestoredHarvest.exact_repair_iff hd).1 hcap
  have h := TransitionRelief.least_joint loss floor
  obtain ⟨w, g, hw, hg, hf, he⟩ := h.1
  constructor
  · refine ⟨w, g, d * x, t, hw, hg, hf.trans he.ge, hx, hq, le_rfl, hk, ht0, hic, ?_⟩
    rw [ht0, add_zero, he]
  · rintro _ ⟨v, a, y, s, hv, ha, hl, _, _, hy, _, hs, _, rfl⟩
    rw [hs, add_zero]
    exact add_le_add (h.2 ⟨v, a, hv, ha, hl, rfl⟩) (mul_le_mul_of_nonneg_left hy hp)

/-- A dollar can be held at par or add one unit of inherited stock. The linear
outside return is the larger of one and discounted continuation price. -/
theorem capital_return (a c r b h : ℝ) (u : ℕ → ℝ) (n : ℕ) (s : ℝ)
    {z : ℝ} (hz : 0 ≤ z) :
    IsGreatest {w : ℝ | ∃ y : ℝ, 0 ≤ y ∧ y ≤ z ∧
      z - y + b * (NaturalCapital.payoff a c r b h u n (s + y) -
        NaturalCapital.payoff a c r b h u n s) = w}
      (max 1 (b * NaturalCapital.price a r b h n) * z) := by
  simp only [NaturalCapital.stock_difference, add_sub_cancel_left]
  rcases le_total 1 (b * NaturalCapital.price a r b h n) with he | he
  · rw [max_eq_right he]
    refine ⟨⟨z, hz, le_rfl, by ring⟩, ?_⟩
    rintro _ ⟨y, _, hy, rfl⟩
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hy)]
  · rw [max_eq_left he]
    refine ⟨⟨0, le_rfl, hz, by ring⟩, ?_⟩
    rintro _ ⟨y, hy, _, rfl⟩
    linarith only [mul_nonneg (sub_nonneg.mpr he) hy]

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] {η c : ι → ℝ}
  {M A : Set ℝ} {m a B r μ z : ℝ}

/-- Feasible welfare in one branch. M lists mandatory bills, A lists expected
protection payoffs and B is the treasury after paying any fee. -/
def branch (M A : Set ℝ) (η c : ι → ℝ) (r B : ℝ) : Set ℝ :=
  {w | ∃ l ∈ M, ∃ q ∈ A, ∃ v ∈ values η c r (B - l), v + q = w}

/-- A study whose fee leaves less than the mandatory bill is infeasible,
regardless of its information value. This also detects an unfunded baseline. -/
theorem branch_empty (hm : IsLeast M m) (hB : B < m) (A : Set ℝ) (η c : ι → ℝ) (r : ℝ) :
    branch M A η c r B = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨l, hl, q, _, v, ⟨x, y, _, hx, hy, he, _⟩, _⟩
  have hs : (∑ i, x i) ≤ ∑ i, c i := Finset.sum_le_sum fun i _ ↦ hx i
  unfold spend at he
  linarith [hm.2 hl]

/-- Even if excess mandatory spending is allowed, a least bill, an optimal
protection rule and a clearing allocation jointly attain the branch optimum. -/
theorem branch_greatest (hm : IsLeast M m) (ha : IsGreatest A a)
    (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i) (hr : 0 ≤ r)
    (h : Clears η c r (B - m) μ z) :
    IsGreatest (branch M A η c r B) (r * z - cost η (clipped η c μ) + a) := by
  refine ⟨⟨m, hm.1, a, ha.1, _, (greatest hη hc hr h).1, rfl⟩, ?_⟩
  rintro _ ⟨l, hl, q, hq, v, hv, rfl⟩
  have hn : 2 * μ * ((B - l) - (B - m)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hr.trans h.1) (by linarith [hm.2 hl])
  exact add_le_add ((supporting_price hη h hv).trans (add_le_of_nonpos_right hn)) (ha.2 hq)

/-- The best discretionary value at the specified clearing plan. -/
def surplus (η c : ι → ℝ) (r μ z : ℝ) : ℝ := r * z - cost η (clipped η c μ)

/-- A feasible study is worthwhile exactly when its information value covers
the finite loss from reoptimizing the remaining programs on the smaller budget. -/
theorem study_iff (d : FinDist Ω) (g : Ω → ℝ) (V W : ℝ) :
    V + max 0 (d.expect g) ≤ W + d.expect (fun w ↦ max 0 (g w)) ↔
      V - W ≤ min (d.expect (fun w ↦ max 0 (g w))) (d.expect (fun w ↦ max 0 (-g w))) := by
  rw [← RecoveryDecision.information_value d g]
  constructor <;> intro h <;> linarith

/-- Both regimes are affordable. The maximum over all bills, target allocations
and protection policies is attained, including ties between purchase and refusal. -/
theorem transition_optimum (hm : IsLeast M m) (d : FinDist Ω) (g : Ω → ℝ)
    (hη : ∀ i, 0 < η i) (hc : ∀ i, 0 ≤ c i) (hr : 0 ≤ r)
    {f : ℝ} (hf : 0 ≤ f) (hb : m + f ≤ B) :
    ∃ μ z ν y : ℝ, Clears η c r (B - m) μ z ∧ Clears η c r (B - f - m) ν y ∧
      IsGreatest
        (branch M (Set.range fun a : Bool ↦ d.expect (fun w ↦ if a then g w else 0))
          η c r B ∪
        branch M (Set.range fun a : Ω → Bool ↦ d.expect (fun w ↦ if a w then g w else 0))
          η c r (B - f))
        (max (surplus η c r μ z + max 0 (d.expect g))
          (surplus η c r ν y + d.expect (fun w ↦ max 0 (g w)))) := by
  obtain ⟨μ, z, h⟩ := exists_clearing hη hc hr (show 0 ≤ B - m by linarith)
  obtain ⟨ν, y, h'⟩ := exists_clearing hη hc hr (show 0 ≤ B - f - m by linarith)
  have hx := branch_greatest hm (RecoveryDecision.fixed_optimum d g) hη hc hr h
  have hy := branch_greatest hm (RecoveryDecision.informed_optimum d g) hη hc hr h'
  refine ⟨μ, z, ν, y, h, h', ?_, ?_⟩
  · unfold surplus
    rcases le_total (r * z - cost η (clipped η c μ) + max 0 (d.expect g))
        (r * y - cost η (clipped η c ν) + d.expect (fun w ↦ max 0 (g w))) with hl | hl
    · rw [max_eq_right hl]
      exact Or.inr hy.1
    · rw [max_eq_left hl]
      exact Or.inl hx.1
  · rintro w (hw | hw)
    · exact (hx.2 hw).trans (le_max_left _ _)
    · exact (hy.2 hw).trans (le_max_right _ _)

end MathEconLib.Optimization.EcologicalTransition
