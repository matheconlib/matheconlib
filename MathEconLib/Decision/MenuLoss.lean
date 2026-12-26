/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Decision.Information
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Worst decision loss at a fixed prior

Compare two experiments, without requiring a specified garbling. One action per
report of the first experiment suffices to attain the largest loss across all
finite menus with statewise payoff spread at most one. Keep an optimal action
for each first report, then center each state's payoffs at its minimum.
The second experiment may lose options in this reduction, which only increases
the difference. Compactness then gives attainment.

The comparison is directed. Its triangle inequality allows one to budget losses
across successive changes of experiment.

The forward comparison follows the framework of Blackwell (1953),
[Equivalent Comparisons of Experiments](https://doi.org/10.1214/aoms/1177729032).
Here the prior is fixed throughout.
-/

@[expose] public section

namespace MathEconLib.Decision

open MathEconLib.Probability

variable {Θ Y Z W A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype W]
  [Fintype A] [Nonempty A]

/-- Decision value varies continuously with the payoff table, even at ties. -/
theorem continuous_decisionValue_payoffs (π : FinDist Θ) (P : Θ → FinDist Y) :
    Continuous (fun u : A → Θ → ℝ ↦ decisionValue π P u) := by
  unfold decisionValue
  apply continuous_finsetSum
  intro y _
  let f := fun a (u : A → Θ → ℝ) ↦ signalPayoff π P u y a
  have hf : Continuous (Finset.univ.sup' Finset.univ_nonempty f) := by
    apply Continuous.finset_sup'
    intro a _
    unfold f signalPayoff
    apply continuous_finsetSum
    intro t _
    exact continuous_const.mul ((continuous_apply t).comp (continuous_apply a))
  convert hf using 1
  funext u
  rw [Finset.sup'_apply]

/-- State-dependent common transfers cancel from the comparison of experiments. -/
theorem decisionValue_sub_baseline (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) (b : Θ → ℝ) :
    decisionValue π P (fun a t ↦ u a t - b t) = decisionValue π P u - π.expect b := by
  have shift (r : Y → A) : rulePayoff π P (fun a t ↦ u a t - b t) r =
      rulePayoff π P u r - π.expect b := by
    simp only [rulePayoff, FinDist.expect_eq_sum, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, FinDist.sum_one, one_mul]
  apply le_antisymm
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P (fun a t ↦ u a t - b t)
    rw [← hr, shift]
    exact sub_le_sub (rulePayoff_le_decisionValue π P u r) le_rfl
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P u
    rw [← hr, ← shift]
    exact rulePayoff_le_decisionValue _ _ _ _

private theorem restrict_le {B : Type*} [Fintype B] [Nonempty B]
    (π : FinDist Θ) (P : Θ → FinDist Y) (u : A → Θ → ℝ) (r : B → A) :
    decisionValue π P (u ∘ r) ≤ decisionValue π P u := by
  obtain ⟨s, hs⟩ := exists_rulePayoff_eq_decisionValue π P (u ∘ r)
  rw [← hs]
  exact rulePayoff_le_decisionValue π P u (r ∘ s)

variable [Nonempty Y]

/-- A report-indexed menu in the unit cube can match or exceed any loss
with statewise action spread at most one. No support assumption is required. -/
theorem exists_reportMenu_loss_ge (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (u : A → Θ → ℝ) (hu : ∀ a b t, |u b t - u a t| ≤ 1) :
    ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
      decisionValue π P u - decisionValue π Q u ≤ decisionValue π P v - decisionValue π Q v := by
  obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P u
  let b := fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ u a t)
  refine ⟨fun y t ↦ (u ∘ r) y t - b t, ⟨?_, ?_⟩, ?_⟩
  · intro y t
    exact sub_nonneg.mpr (Finset.inf'_le (fun a ↦ u a t) (Finset.mem_univ (r y)))
  · intro y t
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a ↦ u a t)
    change u (r y) t - b t ≤ 1
    unfold b
    rw [ha]
    exact (abs_le.mp (hu a (r y) t)).2
  · rw [decisionValue_sub_baseline, decisionValue_sub_baseline, sub_sub_sub_cancel_right]
    apply sub_le_sub _ (restrict_le π Q u r)
    rw [← hr]
    exact rulePayoff_le_decisionValue π P (u ∘ r) id

/-- Largest possible drop in value from P to Q, in units of the maximum
within-state payoff spread. The menu size is bounded by the report count of P. -/
noncomputable def menuLoss (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) : ℝ :=
  sSup ((fun v : Y → Θ → ℝ ↦ decisionValue π P v - decisionValue π Q v) '' Set.Icc 0 1)

/-- A single menu attains the bound, with all payoffs between zero and one. -/
theorem menuLoss_attained (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    ∃ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 ∧
      decisionValue π P v - decisionValue π Q v = menuLoss π P Q := by
  let f := fun v : Y → Θ → ℝ ↦ decisionValue π P v - decisionValue π Q v
  have hf : Continuous f :=
    (continuous_decisionValue_payoffs π P).sub (continuous_decisionValue_payoffs π Q)
  have hne : (Set.Icc (0 : Y → Θ → ℝ) 1).Nonempty :=
    ⟨0, le_rfl, fun _ _ ↦ zero_le_one⟩
  obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMaxOn hne hf.continuousOn
  have hg : IsGreatest (f '' Set.Icc 0 1) (f v) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hm hw
  exact ⟨v, hv, hg.csSup_eq.symm⟩

/-- The worst loss controls every finite menu, including larger action spaces. -/
theorem decisionValue_sub_le_menuLoss (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (u : A → Θ → ℝ) (hu : ∀ a b t, |u b t - u a t| ≤ 1) :
    decisionValue π P u - decisionValue π Q u ≤ menuLoss π P Q := by
  obtain ⟨v, hv, h⟩ := exists_reportMenu_loss_ge π P Q u hu
  let f := fun w : Y → Θ → ℝ ↦ decisionValue π P w - decisionValue π Q w
  have hf : Continuous f :=
    (continuous_decisionValue_payoffs π P).sub (continuous_decisionValue_payoffs π Q)
  exact h.trans (le_csSup (isCompact_Icc.image hf).bddAbove ⟨v, hv, rfl⟩)

omit [Fintype Θ] [Fintype Y] [Nonempty Y] in
private theorem spread {v : Y → Θ → ℝ} (hv : v ∈ Set.Icc 0 1) (a b : Y) (t : Θ) :
    |v b t - v a t| ≤ 1 := by
  have ha : 0 ≤ v a t := hv.1 a t
  have hb : 0 ≤ v b t := hv.1 b t
  have ha' : v a t ≤ 1 := hv.2 a t
  have hb' : v b t ≤ 1 := hv.2 b t
  rw [abs_le]
  constructor <;> linarith

/-- A constant menu always gives zero loss. -/
theorem menuLoss_nonneg (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    0 ≤ menuLoss π P Q := by
  have h := decisionValue_sub_le_menuLoss π P Q (fun (_ : Unit) _ ↦ 0) (by simp)
  simpa [decisionValue, signalPayoff] using h

@[simp] theorem menuLoss_self (π : FinDist Θ) (P : Θ → FinDist Y) :
    menuLoss π P P = 0 := by
  obtain ⟨v, _, h⟩ := menuLoss_attained π P P
  exact h.symm.trans (sub_self _)

/-- Intermediate experiments give additive upper bounds, regardless of whether
the three experiments are ordered by garbling. -/
theorem menuLoss_triangle [Nonempty Z] (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (R : Θ → FinDist W) :
    menuLoss π P R ≤ menuLoss π P Q + menuLoss π Q R := by
  obtain ⟨v, hv, h⟩ := menuLoss_attained π P R
  rw [← h, ← sub_add_sub_cancel _ (decisionValue π Q v)]
  exact add_le_add (decisionValue_sub_le_menuLoss π P Q v (spread hv))
    (decisionValue_sub_le_menuLoss π Q R v (spread hv))

/-- Exact budget test. For each bounded table, a response to the second
experiment must match the first experiment's identity rule up to the budget.
For a fixed response the inequality is linear in the table. -/
theorem menuLoss_le_iff_rulePayoff (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (d : ℝ) :
    menuLoss π P Q ≤ d ↔ ∀ v : Y → Θ → ℝ, v ∈ Set.Icc 0 1 →
      ∃ r : Z → Y, rulePayoff π P v id - rulePayoff π Q v r ≤ d := by
  constructor
  · intro h v hv
    obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π Q v
    refine ⟨r, ?_⟩
    rw [hr]
    exact (sub_le_sub (rulePayoff_le_decisionValue π P v id) le_rfl).trans
      ((decisionValue_sub_le_menuLoss π P Q v (spread hv)).trans h)
  · intro h
    obtain ⟨v, hv, he⟩ := menuLoss_attained π P Q
    obtain ⟨s, hs⟩ := exists_rulePayoff_eq_decisionValue π P v
    obtain ⟨r, hr⟩ := h (v ∘ s) ⟨fun y ↦ hv.1 (s y), fun y ↦ hv.2 (s y)⟩
    rw [← he, ← hs]
    exact (sub_le_sub le_rfl (rulePayoff_le_decisionValue π Q v (s ∘ r))).trans hr

omit [Nonempty Y] in
private theorem scale (π : FinDist Θ) (P : Θ → FinDist Y)
    (u : A → Θ → ℝ) {D : ℝ} (hD : 0 < D) :
    decisionValue π P (fun a t ↦ u a t / D) = decisionValue π P u / D := by
  have e (r : Y → A) : rulePayoff π P (fun a t ↦ u a t / D) r = rulePayoff π P u r / D := by
    simp only [rulePayoff, FinDist.expect_eq_sum, smul_eq_mul, div_eq_mul_inv,
      Finset.sum_mul, mul_assoc]
  apply le_antisymm
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P (fun a t ↦ u a t / D)
    rw [← hr, e]
    exact div_le_div_of_nonneg_right (rulePayoff_le_decisionValue π P u r) hD.le
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π P u
    rw [← hr, ← e]
    exact rulePayoff_le_decisionValue _ _ _ _

/-- Convert a normalized loss budget back into the payoff units of an application. -/
theorem decisionValue_sub_le_menuLoss_mul (π : FinDist Θ) (P : Θ → FinDist Y)
    (Q : Θ → FinDist Z) (u : A → Θ → ℝ) {D : ℝ} (hD : 0 < D)
    (hu : ∀ a b t, |u b t - u a t| ≤ D) :
    decisionValue π P u - decisionValue π Q u ≤ menuLoss π P Q * D := by
  have h := decisionValue_sub_le_menuLoss π P Q (fun a t ↦ u a t / D) (by
    intro a b t
    rw [← sub_div, abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
    exact hu a b t)
  rw [scale π P u hD, scale π Q u hD, ← sub_div] at h
  exact (div_le_iff₀ hD).mp h

/-- A prior-only ceiling. Playing the perfect-information action for one
chosen state loses at most the probability of all the other states. -/
theorem menuLoss_le_one_sub_pmf (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z)
    (m : Θ) : menuLoss π P Q ≤ 1 - π.pmf m := by
  classical
  obtain ⟨v, hv, he⟩ := menuLoss_attained π P Q
  obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π (fun t ↦ FinDist.pure t) v
  rw [← he]
  refine (sub_le_sub ((decisionValue_le_perfect π P v).trans_eq hr.symm)
    (rulePayoff_le_decisionValue π Q v (fun _ ↦ r m))).trans ?_
  simp only [rulePayoff, FinDist.expect_pure, FinDist.expect_const]
  simp only [FinDist.expect_eq_sum,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t, (π.pmf t - if t = m then π.pmf t else 0) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases h : t = m
      · simp [h]
      · rw [ite_eq_right h, sub_zero, ← mul_sub]
        exact mul_le_of_le_one_right (π.nonneg t) (abs_le.mp (spread hv (r m) (r t) t)).2
    _ = _ := by simp only [Finset.sum_sub_distrib, FinDist.sum_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]

/-- The prior ceiling is attained by replacing full revelation with silence.
The witnessing utility pays one exactly for guessing the state correctly. -/
theorem menuLoss_perfect_noInfo [Nonempty Θ] [DecidableEq Θ] (π : FinDist Θ) (m : Θ)
    (hm : π.IsMode m) :
    menuLoss π (fun t ↦ FinDist.pure t) (fun _ ↦ FinDist.pure ()) = 1 - π.pmf m := by
  let u : Θ → Θ → ℝ := fun a t ↦ if t = a then 1 else 0
  apply le_antisymm (menuLoss_le_one_sub_pmf _ _ _ m)
  have hu : ∀ a b t, |u b t - u a t| ≤ 1 := by
    intro a b t
    unfold u
    split_ifs <;> norm_num
  refine le_trans ?_ (decisionValue_sub_le_menuLoss π _ _ u hu)
  apply sub_le_sub
  · refine le_trans ?_ (rulePayoff_le_decisionValue π _ u id)
    simp only [rulePayoff, FinDist.expect_pure, id_eq, u, ↓reduceIte, FinDist.expect_const,
      le_refl]
  · obtain ⟨r, hr⟩ := exists_rulePayoff_eq_decisionValue π (fun _ ↦ FinDist.pure ()) u
    rw [← hr]
    simp only [rulePayoff, FinDist.expect_pure]
    simp only [FinDist.expect_eq_sum, smul_eq_mul, u,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hm _

/-- Zero loss is equivalent to dominance on all real-valued menus indexed
by the original reports. Boundedness follows from finiteness. -/
theorem menuLoss_eq_zero_iff (π : FinDist Θ) (P : Θ → FinDist Y) (Q : Θ → FinDist Z) :
    menuLoss π P Q = 0 ↔ ∀ u : Y → Θ → ℝ, decisionValue π P u ≤ decisionValue π Q u := by
  constructor
  · intro h u
    let g : Y × Y × Θ → ℝ := fun i ↦ |u i.2.1 i.2.2 - u i.1 i.2.2|
    have hn : 0 ≤ ∑ i, g i := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hb (a b : Y) (t : Θ) : |u b t - u a t| ≤ 1 + ∑ i, g i :=
      (Finset.single_le_sum (f := g) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (a, b, t))).trans (le_add_of_nonneg_left zero_le_one)
    have he := decisionValue_sub_le_menuLoss_mul π P Q u (add_pos_of_pos_of_nonneg one_pos hn) hb
    rw [h, zero_mul] at he
    exact sub_nonpos.mp he
  · intro h
    obtain ⟨v, _, he⟩ := menuLoss_attained π P Q
    exact le_antisymm (he ▸ sub_nonpos.mpr (h v)) (menuLoss_nonneg π P Q)

omit [Nonempty Y] in
/-- Moving from a garbled signal back to the original has zero worst loss. -/
theorem menuLoss_garble_left [Nonempty Z] (π : FinDist Θ) (P : Θ → FinDist Y)
    (M : Y → FinDist Z) :
    menuLoss π (fun t ↦ FinDist.finMixture (P t) M) P = 0 :=
  (menuLoss_eq_zero_iff _ _ _).mpr fun u ↦ decisionValue_garble_le π P u M

end MathEconLib.Decision
