/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.FamilySeparation
public import MathEconLibExamples.Macroeconomics.GalorWeil.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One log household problem for two models

Galor (2011), Chapter 5, equations (5.4)–(5.10), uses β = 1.
Galor and Moav (2002), QJE, equations (3)–(9), allow a hereditary β.
At a given technology, the same separation theorem works with h raised
to the power β. A positive number of children is required by the logarithm.
The choice set takes consumption as the residual, which exhausts the budget.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).

Oded Galor and Omer Moav (2002), *Natural Selection and the Origin of Economic
Growth*, *Quarterly Journal of Economics* **117**(4), 1133–1191.
[Paper](https://warwick.ac.uk/fac/soc/economics/staff/omoav/qjec_117_04_1133_0.pdf).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.LogFamily

def transformed (h : ℝ → ℝ) (β e : ℝ) := (h e) ^ β

def residual (F : Family) (z n e : ℝ) :=
  z * (1 - n * Parent.childCost F.q F.u e)

def payoff (F : Family) (z β : ℝ) (h : ℝ → ℝ) (n e : ℝ) :=
  (1 - F.γ) * Real.log (residual F z n e) +
    F.γ * (Real.log n + β * Real.log (h e))

def Choice (F : Family) (z β : ℝ) (h : ℝ → ℝ) (n e : ℝ) : Prop :=
  F.Feasible z n e ∧ 0 < n ∧
  ∀ a b : ℝ, F.Feasible z a b → 0 < a → payoff F z β h a b ≤ payoff F z β h n e

variable {F : Family} {z n e β : ℝ} {h : ℝ → ℝ}

theorem log_identity (hc : 0 < F.c) (hf : F.Feasible z n e)
    (hn : 0 < n) (hh : 0 < h e) (β : ℝ) :
    0 < F.utility z 1 (transformed h β) n e ∧
    Real.log (F.utility z 1 (transformed h β) n e) = payoff F z β h n e := by
  have hc' : 0 < residual F z n e := hc.trans_le hf.2.2
  have hp := Real.rpow_pos_of_pos hh β
  have ha := Real.rpow_pos_of_pos hc' (1 - F.γ)
  have hb := Real.rpow_pos_of_pos (mul_pos hn hp) F.γ
  unfold Family.utility Parent.householdUtility transformed
  rw [one_mul]
  refine ⟨mul_pos ha hb, ?_⟩
  unfold residual at hc' ha
  rw [Real.log_mul ha.ne' hb.ne', Real.log_rpow hc', Real.log_rpow (mul_pos hn hp),
    Real.log_mul hn.ne' hp.ne', Real.log_rpow hh]
  rfl

/-- A global characterization, including schooling at zero. -/
theorem choice_iff (hF : F.Admissible) (hz : F.c < z)
    (hh : ∀ b, 0 ≤ b → 0 < h b) :
    Choice F z β h n e ↔
    F.EducationDemand (transformed h β) e ∧ n = F.fertility z e := by
  have hp : ∀ b, 0 ≤ b → 0 < transformed h β b :=
    fun b hb => Real.rpow_pos_of_pos (hh b hb) _
  have iff' := Family.choice_iff hF hz zero_lt_one hp (n := n) (e := e)
  constructor
  · rintro ⟨hf, hn, hm⟩
    have hc := log_identity hF.2.2.1 hf hn (hh e hf.2.1) β
    apply iff'.mp
    refine ⟨hf, ?_⟩
    intro a b hab
    rcases hab.1.eq_or_lt with ha|ha
    · rw [← ha]
      simpa [Family.utility, Parent.householdUtility, Real.zero_rpow hF.1.ne'] using hc.1.le
    have hd := log_identity hF.2.2.1 hab ha (hh b hab.2.1) β
    rw [← Real.log_le_log_iff hd.1 hc.1, hd.2, hc.2]
    exact hm a b hab ha
  · intro hx
    have hopt := iff'.mpr hx
    have hn : 0 < n := by
      rw [hx.2]
      exact div_pos (Parent.childTime_pos hF.1 hF.2.2.1 hz)
        (Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 hx.1.1)
    have hc := log_identity hF.2.2.1 hopt.1 hn (hh e hx.1.1) β
    refine ⟨hopt.1, hn, ?_⟩
    intro a b hab ha
    have hd := log_identity hF.2.2.1 hab ha (hh b hab.2.1) β
    rw [← hd.2, ← hc.2, Real.log_le_log_iff hd.1 hc.1]
    exact hopt.2 a b hab

/-- The 2011 household uses unit time cost per school unit and β = 1. -/
theorem book_optimum {P : Model} {s : State} (hr : P.Regular) (hu : P.u = 1)
    (hv : viable P s)
    (hed : P.family.EducationDemand (fun e => P.h e (rate P s)) (school P s)) :
    Choice ⟨P.γ, P.c, P.q, 1⟩ (GalorWeil.z P s) 1 (fun e => P.h e (rate P s))
      (births P s) (school P s) := by
  rw [show (⟨P.γ, P.c, P.q, 1⟩ : Family) = P.family by simp [Model.family, hu]]
  obtain ⟨_, _, hg, hg1, hc, hq, hu', hh, _, hi⟩ := hr
  have hF : P.family.Admissible := ⟨hg, hg1, hc, hq, hu'.le⟩
  have hrate : 0 ≤ rate P s := hi _ _ hv.1 hv.2.2.2.1
  apply (choice_iff hF hv.2.2.2.2 (fun e he => hh e _ he hrate)).mpr
  refine ⟨?_, rfl⟩
  rw [show transformed (fun e => P.h e (rate P s)) 1 = (fun e => P.h e (rate P s)) by
    funext x; simp [transformed]]
  exact hed

/-- Sorting comes from the log objective, even with unequal feasible incomes.
The conditional ratio problem removes income and preserves the type weight. -/
theorem quality_sort {βa βb za zb na nb ea eb : ℝ} (hF : F.Admissible)
    (hza : F.c < za) (hzb : F.c < zb) (hβ : βb < βa)
    (hh : ∀ e, 0 ≤ e → 0 < h e) (hinc : StrictMonoOn h (Set.Ici 0))
    (ha : Choice F za βa h na ea) (hb : Choice F zb βb h nb eb) : eb ≤ ea := by
  have da := ((choice_iff hF hza hh).mp ha).1
  have db := ((choice_iff hF hzb hh).mp hb).1
  have l (α : ℝ) (e : ℝ) (he : 0 ≤ e) :
      0 < transformed h α e / Parent.childCost F.q F.u e :=
    div_pos (Real.rpow_pos_of_pos (hh e he) α)
      (Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he)
  have ident (α : ℝ) (e : ℝ) (he : 0 ≤ e) :
      Real.log (transformed h α e / Parent.childCost F.q F.u e) =
        α * Real.log (h e) - Real.log (Parent.childCost F.q F.u e) := by
    rw [transformed, Real.log_div (Real.rpow_pos_of_pos (hh e he) α).ne'
      (Parent.childCost_pos hF.2.2.2.1 hF.2.2.2.2 he).ne', Real.log_rpow (hh e he)]
  have a := (Real.log_le_log_iff (l βa eb db.1) (l βa ea da.1)).mpr (da.2 eb db.1)
  have b := (Real.log_le_log_iff (l βb ea da.1) (l βb eb db.1)).mpr (db.2 ea da.1)
  rw [ident _ _ db.1, ident _ _ da.1] at a
  rw [ident _ _ da.1, ident _ _ db.1] at b
  by_contra! hlt
  have hx := Real.log_lt_log (hh ea da.1) (hinc da.1 db.1 hlt)
  nlinarith only [a, b, mul_pos (sub_pos.mpr hβ) (sub_pos.mpr hx)]

end MathEconLibExamples.Macroeconomics.GalorWeil.LogFamily
end
