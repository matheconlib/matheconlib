/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.SharedInvestment
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Portfolios of finite investment frontiers

For each project use the net return in `Investment.net`. Shared resources
couple decisions. Represent each signed gross benefit as the difference
of two nonnegative activities and impose one upper bound per affine bill.
The auxiliary coordinates can be unbounded, so attain the optimum on
the original investment set before deriving prices.
-/

@[expose] public section

namespace MathEconLib.Optimization.PortfolioFrontier

open MathEconLib.Optimization.FiniteLP MathEconLib.Optimization.SharedInvestment

variable {I R : Type*} [Fintype I]
variable {L : I → Finset (ℝ × ℝ)} {A : Matrix R I ℝ} {b : R → ℝ}
variable {k g x : I → ℝ}

/-- Total welfare with one menu, cost and curvature per project. -/
noncomputable def totalNet (h : ∀ i, (L i).Nonempty) (k g x : I → ℝ) : ℝ :=
  ∑ i, Investment.net (h i) (k i) (g i) (x i)

/-- Original resource rows followed by bounds on each project's gross benefit. -/
noncomputable def rows (A : Matrix R I ℝ) (L : I → Finset (ℝ × ℝ)) :
    Matrix (R ⊕ (Σ i, ↥(L i))) (I ⊕ I ⊕ I) ℝ := by
  classical
  exact Sum.elim (fun r ↦ Sum.elim (A r) (fun _ ↦ 0)) fun w ↦
    Sum.elim (Pi.single w.1 (-w.2.val.2))
      (Sum.elim (Pi.single w.1 1) (Pi.single w.1 (-1)))

/-- Resource budgets and fixed intercepts. -/
noncomputable def limits (b : R → ℝ) (L : I → Finset (ℝ × ℝ)) :
    R ⊕ (Σ i, ↥(L i)) → ℝ := Sum.elim b fun w ↦ w.2.val.1

/-- Signed linear returns in the expanded program. -/
noncomputable def returns (k : I → ℝ) : I ⊕ I ⊕ I → ℝ :=
  Sum.elim (-k) (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))

/-- Only investment levels carry quadratic costs. -/
noncomputable def curvature (g : I → ℝ) : I ⊕ I ⊕ I → ℝ :=
  Sum.elim g (fun _ ↦ 0)

/-- Realized gross benefit at the minimum affine bill. -/
noncomputable def gross (h : ∀ i, (L i).Nonempty) (x : I → ℝ) (i : I) : ℝ :=
  (L i).inf' (h i) fun l ↦ PriceFrontier.bill l (x i)

/-- A portfolio with its exact gross benefits split into signed parts. -/
noncomputable def plan (h : ∀ i, (L i).Nonempty) (x : I → ℝ) : I ⊕ I ⊕ I → ℝ :=
  Sum.elim x (Sum.elim (fun i ↦ max (gross h x i) 0) (fun i ↦ max (-gross h x i) 0))

private theorem resource (z : I ⊕ I ⊕ I → ℝ) (r : R) :
    ((rows A L).mulVec z) (.inl r) = (A.mulVec (fun i ↦ z (.inl i))) r := by
  simp [Matrix.mulVec, dotProduct, rows, Fintype.sum_sum_type]

private theorem line (z : I ⊕ I ⊕ I → ℝ) (i : I) (l : ↥(L i)) :
    ((rows A L).mulVec z) (.inr ⟨i, l⟩) ≤ limits b L (.inr ⟨i, l⟩) ↔
      z (.inr (.inl i)) - z (.inr (.inr i)) ≤ PriceFrontier.bill l.val (z (.inl i)) := by
  classical
  simp only [Matrix.mulVec, dotProduct, rows, Sum.elim_inr, Fintype.sum_sum_type,
    Sum.elim_inl, Pi.single_apply, ite_mul, neg_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, one_mul, limits, PriceFrontier.bill]
  constructor <;> intro h <;> linarith only [h]

omit [Fintype I] in
private theorem split_gross (h : ∀ i, (L i).Nonempty) (x : I → ℝ) (i : I) :
    plan h x (.inr (.inl i)) - plan h x (.inr (.inr i)) = gross h x i := by
  change max (gross h x i) 0 - max (-gross h x i) 0 = _
  rcases le_total 0 (gross h x i) with e | e
  · rw [max_eq_left e, max_eq_right (neg_nonpos.mpr e), sub_zero]
  · rw [max_eq_right e, max_eq_left (neg_nonneg.mpr e), zero_sub, neg_neg]

/-- Every affordable investment admits its exact benefit representation. -/
theorem plan_feasible (h : ∀ i, (L i).Nonempty) (hx : Feasible A b x) :
    Feasible (rows A L) (limits b L) (plan h x) := by
  constructor
  · rintro (i | i | i)
    · exact hx.1 i
    · exact le_max_right _ _
    · exact le_max_right _ _
  · rintro (r | ⟨i, l⟩)
    · rw [resource]
      exact hx.2 r
    · rw [line, split_gross]
      exact Finset.inf'_le _ l.property

private theorem accounting_plan (z : I ⊕ I ⊕ I → ℝ) :
    welfare (returns k) (curvature g) z =
      ∑ i, (z (.inr (.inl i)) - z (.inr (.inr i)) -
        (k i * z (.inl i) + g i * z (.inl i) ^ 2)) := by
  simp only [welfare, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [returns, curvature]
  ring

/-- The expanded portfolio has exactly the original sum of net returns. -/
theorem plan_welfare (h : ∀ i, (L i).Nonempty) (k g x : I → ℝ) :
    welfare (returns k) (curvature g) (plan h x) = totalNet h k g x := by
  rw [accounting_plan]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg
    (fun z ↦ z - (k i * x i + g i * x i ^ 2)) (split_gross h x i)

variable [Fintype R]

/-- Prices for shared capacities and project bills exactly certify the
original portfolio. The signed auxiliary coordinates impose no lower
bound on gross benefits. -/
theorem optimal_iff_priced (h : ∀ i, (L i).Nonempty) (hg : ∀ i, 0 ≤ g i)
    (hx : Feasible A b x) :
    (∀ y, Feasible A b y → totalNet h k g y ≤ totalNet h k g x) ↔
      ∃ p, Priced (rows A L) (limits b L) (returns k) (curvature g) (plan h x) p := by
  have hc : ∀ j, 0 ≤ curvature g j := by
    rintro (i | j)
    · exact hg i
    · exact le_rfl
  rw [← SharedInvestment.optimal_iff hc]
  constructor
  · intro ho
    refine ⟨plan_feasible h hx, fun z hz ↦ ?_⟩
    let y := fun i ↦ z (.inl i)
    have hy : Feasible A b y := by
      refine ⟨fun i ↦ hz.1 (.inl i), fun r ↦ ?_⟩
      have hr := hz.2 (.inl r)
      rw [resource] at hr
      exact hr
    rw [plan_welfare, accounting_plan]
    refine le_trans ?_ (ho y hy)
    apply Finset.sum_le_sum
    intro i _
    refine sub_le_sub ?_ le_rfl
    apply Finset.le_inf'
    exact fun l hl ↦ (line z i ⟨l, hl⟩).mp (hz.2 (.inr ⟨i, l, hl⟩))
  · intro ho y hy
    rw [← plan_welfare, ← plan_welfare]
    exact ho.2 _ (plan_feasible h hy)

/-- Simultaneous attainment of a welfare-maximizing investment and prices,
even at a corner shared by several projects. -/
theorem exists_portfolio (h : ∀ i, (L i).Nonempty) (k : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hx : Feasible A b x) {u : I → ℝ} (hu : ∀ z, Feasible A b z → z ≤ u) :
    ∃ y p, Feasible A b y ∧
      (∀ z, Feasible A b z → totalNet h k g z ≤ totalNet h k g y) ∧
      Priced (rows A L) (limits b L) (returns k) (curvature g) (plan h y) p := by
  have hc : Continuous (totalNet h k g) := by
    apply continuous_finsetSum
    intro i _
    have ha : Continuous (fun z : I → ℝ ↦ gross h z i) :=
      Continuous.finset_inf'_apply (f := fun l (z : I → ℝ) ↦ PriceFrontier.bill l (z i)) (h i)
        fun _ _ ↦ continuous_const.add ((continuous_apply i).mul continuous_const)
    exact ha.sub ((continuous_const.mul (continuous_apply i)).add
      (continuous_const.mul ((continuous_apply i).pow 2)))
  obtain ⟨y, hy, he⟩ := (compact_feasible hu).exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
  have ho : ∀ z, Feasible A b z → totalNet h k g z ≤ totalNet h k g y := fun _ hz ↦ he hz
  obtain ⟨p, hp⟩ := (optimal_iff_priced h hg hy).mp ho
  exact ⟨y, p, hy, ho, hp⟩

/-- Exact cost of restricting the resource vector from d to b when x and y
are the respective optimal plans at b and d. The identity also evaluates a
nonoptimal alternative y. Only the original resource rows change their bills. -/
theorem financing_gap (h : ∀ i, (L i).Nonempty) {p}
    (hp : Priced (rows A L) (limits b L) (returns k) (curvature g) (plan h x) p)
    (d : R → ℝ) (y : I → ℝ) :
    totalNet h k g y - totalNet h k g x =
      dotProduct (d - b) (fun r ↦ p (.inl r)) -
      (∑ r, (limits d L r - ((rows A L).mulVec (plan h y)) r) * p r) -
      (∑ j, (((rows A L).transpose.mulVec p) j -
        marginal (returns k) (curvature g) (plan h x) j) * plan h y j) -
      adjustment g x y := by
  have hd : dotProduct (limits d L - limits b L) p =
      dotProduct (d - b) (fun r ↦ p (.inl r)) := by
    simp [dotProduct, Fintype.sum_sum_type, limits]
  have ha : adjustment (curvature g) (plan h x) (plan h y) = adjustment g x y := by
    simp [adjustment, Fintype.sum_sum_type, curvature, plan]
  rw [← plan_welfare, ← plan_welfare, hp.change (limits d L), hd, ha]

/-- Each project's bill prices carry unit total weight. The positive and
negative benefit columns force opposite inequalities even at zero benefit. -/
theorem unit_weight (h : ∀ i, (L i).Nonempty) {p}
    (hp : Priced (rows A L) (limits b L) (returns k) (curvature g) (plan h x) p)
    (i : I) : (∑ l : ↥(L i), p (.inr ⟨i, l⟩)) = 1 := by
  classical
  have hl := hp.2.1.2 (.inr (.inl i))
  have hu := hp.2.1.2 (.inr (.inr i))
  have col (a : ℝ) : (∑ j, ∑ l : ↥(L j), (Pi.single j a : I → ℝ) i * p (.inr ⟨j, l⟩)) =
      a * ∑ l : ↥(L i), p (.inr ⟨i, l⟩) := by
    rw [Finset.sum_eq_single i]
    · simp [Finset.mul_sum]
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have tr (j : I ⊕ I ⊕ I) (r) : (rows A L).transpose j r = rows A L r j := rfl
  simp only [marginal, returns, curvature, Matrix.mulVec, tr, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr,
    zero_mul, mul_zero, sub_zero] at hl hu
  simp only [rows, Sum.elim_inl, Sum.elim_inr,
    zero_mul, Finset.sum_const_zero, zero_add, col, one_mul,
    neg_one_mul, neg_le_neg_iff] at hl hu
  exact le_antisymm hu hl

end MathEconLib.Optimization.PortfolioFrontier
