/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Education
public import MathEconLibExamples.Macroeconomics.GalorWeil.FamilySeparation
public import MathEconLibExamples.Macroeconomics.GalorWeil.MalthusFertility
public import MathEconLibExamples.Macroeconomics.GalorWeil.Primitives
public import MathEconLibExamples.Macroeconomics.GalorWeil.Production

/-!
# Household optimization along a growth path

Equations (6)–(16). The result `Model.family_choice_iff` isolates precisely what a
proposed schooling policy must satisfy to make the joint choice optimal.

The independent models can be supplied directly by a caller. Their combination
has exactly the timing of step. Today's effective labor uses inherited
education and technology, while fertility uses the cost of schooling tomorrow.
The schooling rule is an input. Its optimality is a separate testable obligation.

## References

Oded Galor and David N. Weil (2000), *Population, Technology, and Growth: From Malthusian
Stagnation to the Demographic Transition and Beyond*, American Economic Review **90**(4),
806–828. [DOI: 10.1257/aer.90.4.806](https://doi.org/10.1257/aer.90.4.806).
-/

@[expose] public section

noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil
namespace Model

def assemble (α : ℝ) (F : Family) (h : ℝ → ℝ → ℝ) (U : Education) : Model :=
  ⟨α, F.γ, F.c, F.q, F.u, h, U.policy, U.innov⟩

def family (P : Model) : Family := ⟨P.γ, P.c, P.q, P.u⟩
def education (P : Model) : Education := ⟨P.E, P.innov⟩

theorem reassemble (P : Model) : assemble P.α P.family P.h P.education = P := rfl

/-- A date-specific demographic law, before imposing any stationarity. -/
def demography (P : Model) (e g eNext gNext : ℝ) : Malthus :=
  ⟨P.h e g ^ P.α, 1 - P.α, P.c, P.γ, cost P eNext, 1 + gNext⟩

def period (P : Model) (s : State) : Malthus :=
  P.demography s.e s.g (P.education.next s.e s.L) (P.education.innov s.e s.L)

theorem income_eq (P : Model) (s : State) :
    (P.period s).income s.x = production P.α (P.h s.e s.g) s.x := rfl

theorem fertility_eq (P : Model) (s : State) :
    (P.period s).fertility s.x =
      P.family.fertility (production P.α (P.h s.e s.g) s.x) (P.education.next s.e s.L) := rfl

theorem step_eq (P : Model) (s : State) :
    step P s =
    ⟨P.education.next s.e s.L, P.education.innov s.e s.L, (P.period s).next s.x,
      P.family.fertility (production P.α (P.h s.e s.g) s.x) (P.education.next s.e s.L) * s.L⟩ := rfl

/-- The same education recursion applies when the scale sequence is generated
by the households themselves. No claim of convergence with varying scale is used. -/
theorem education_path (P : Model) (s : State) (t : ℕ) :
    (path P s t).e = P.education.path (fun n => (path P s n).L) s.e t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [path_step, step_eq, Education.path]
    exact congrArg (fun e => P.education.next e (path P s t).L) ih

theorem family_admissible {P : Model} (hr : P.Regular) : P.family.Admissible := by
  obtain ⟨_, _, hg, hg1, hc, hq, hu, _⟩ := hr
  exact ⟨hg, hg1, hc, hq, hu.le⟩

/-- Holding the proposed schooling level fixed, the birth law is optimal
for every positive value per child. Schooling optimality is separate. -/
theorem births_optimal_iff {P : Model} {s : State} {b n : ℝ} (hr : P.Regular)
    (hv : viable P s) (hb : 0 < b) :
    (P.period s).childProblem.IsChoice (z P s) b n ↔ n = births P s := by
  have hγ := hr.2.2.1
  have hc := hr.2.2.2.2.1
  have hk := (positive hr hv).2.1
  have hf : (P.period s).childProblem.Regular := ⟨hγ, hr.2.2.2.1, hc, hk⟩
  rw [Fertility.isChoice_iff hf (hc.trans hv.2.2.2.2) hb]
  exact and_iff_right hv.2.2.2.2.le

/-- The birth policy already solves the quantity problem. The remaining
condition for joint optimality is exactly the education return comparison. -/
theorem family_choice_iff {P : Model} {s : State} {w : ℝ} (hr : P.Regular)
    (hv : viable P s) (hw : 0 < w) :
    P.family.IsChoice (z P s) w (fun e => P.h e (rate P s)) (births P s) (school P s) ↔
    P.family.EducationDemand (fun e => P.h e (rate P s)) (school P s) := by
  have hg : 0 ≤ rate P s := hr.2.2.2.2.2.2.2.2.2 _ _ hv.1 hv.2.2.2.1
  have hh := fun a ha => hr.2.2.2.2.2.2.2.1 a _ ha hg
  rw [Family.separate_choices_iff (family_admissible hr) hv.2.2.2.2 hw hh]
  exact and_iff_left ((births_optimal_iff hr hv
    (mul_pos hw (hh _ (hr.2.2.2.2.2.2.2.2.1 _ hg)))).mpr rfl)

/-- A proposed education policy is justified here by its human-capital return
per unit of time. The global choice result includes feasibility. -/
theorem family_choice {P : Model} {s : State} {w : ℝ} (hr : P.Regular)
    (hv : viable P s) (hw : 0 < w)
    (hd : P.family.EducationDemand (fun e => P.h e (rate P s)) (school P s)) :
    P.family.IsChoice (z P s) w (fun e => P.h e (rate P s)) (births P s) (school P s) := by
  exact (family_choice_iff hr hv hw).mpr hd

end Model
end MathEconLibExamples.Macroeconomics.GalorWeil
end
