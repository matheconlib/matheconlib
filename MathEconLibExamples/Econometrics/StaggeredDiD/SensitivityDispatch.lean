/-
Copyright (c) 2026 Victor H. Aguiar, Tetsuya Kaji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Tetsuya Kaji
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityIdentification

/-!
# One identification question under alternative DiD models

The researcher supplies a rule and a target. Lean selects the applicable maps from
both types at elaboration time. Every route uses the same attainable-set definition.
A rule specifies restrictions on worlds. Its presence never proves those restrictions
hold or guarantees a world reproduces the observation.

A distributional query only needs an observation model. Taking a mean adds
a moment condition where needed. ATT and joint queries also need a rule for
reading the treated post mean from the observations. No second copy of that
mean is supplied by the caller.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

/-- Admissible worlds and their recorded observations, with no moment requirement. -/
class DiDModel (Rule : Type*) (Obs : outParam (Type*)) (World : outParam (Type*)) where
  admissible : Rule → Set World
  observe : Rule → World → Obs

/-- A model on which an untreated mean is defined. A law-valued application
restricts its worlds to those with finite first moment for this specialization. -/
class MeanModel (Rule : Type*) (Obs : outParam (Type*)) (World : outParam (Type*))
    extends DiDModel Rule Obs World where
  untreated : Rule → World → ℝ

/-- How to read the treated post mean. A record of just the three untreated cells
does not supply this operation. -/
class TreatedMean (Rule : Type*) (Obs : outParam (Type*)) where
  post : Rule → Obs → ℝ

/-- The query selects a statistic of the same observations and a compatible world. -/
class DiDTarget (Rule : Type*) (Query : Type*) (Obs World : outParam (Type*))
    (Result : outParam (Type*)) where
  value : Rule → Query → Obs → World → Result

/-- Request the mean in the treated group had treatment been withheld. -/
inductive Untreated where
  | mean

/-- Request an ATT using the recorded treated follow-up outcomes. -/
inductive Effect where
  | att

/-- Request the effect and the untreated mean from the same world. -/
inductive Joint where
  | attMean

variable {R S O W V Q T : Type*}

instance meanTarget [MeanModel R O W] : DiDTarget R Untreated O W ℝ where
  value r _ _ := MeanModel.untreated r

noncomputable instance effectTarget [MeanModel R O W] [TreatedMean R O] :
    DiDTarget R Effect O W ℝ where
  value r _ data w := TreatedMean.post r data - MeanModel.untreated r w

noncomputable instance jointTarget [MeanModel R O W] [TreatedMean R O] :
    DiDTarget R Joint O W (ℝ × ℝ) where
  value r _ data w := (TreatedMean.post r data - MeanModel.untreated r w, MeanModel.untreated r w)

/-- Use one attainable-set definition for every supported rule and target. -/
def identify [DiDModel R O W] [DiDTarget R Q O W T] (rule : R) (query : Q) (data : O) : Set T :=
  MathEconLib.Identification.identifiedSet (DiDModel.admissible rule)
    (DiDModel.observe rule) (DiDTarget.value rule query data) data

/-- The observation fixes the location of the reflected set of untreated means. -/
theorem identify_att_eq [MeanModel R O W] [TreatedMean R O] (rule : R) (data : O) :
    identify rule Effect.att data =
      (fun m ↦ TreatedMean.post rule data - m) '' identify rule Untreated.mean data := by
  unfold identify MathEconLib.Identification.identifiedSet
  rw [Set.image_image]
  rfl

/-- The same observation and the same world determine both coordinates. -/
theorem identify_joint_eq [MeanModel R O W] [TreatedMean R O] (rule : R) (data : O) :
    identify rule Joint.attMean data =
      (fun m ↦ (TreatedMean.post rule data - m, m)) '' identify rule Untreated.mean data := by
  unfold identify MathEconLib.Identification.identifiedSet
  rw [Set.image_image]
  rfl

/-- The researcher maintains one of two rules for the whole population.
They can have unrelated latent spaces but must share the same observables. -/
structure EitherModel (R S : Type*) where
  left : R
  right : S

instance alternativeModel [DiDModel R O W] [DiDModel S O V] :
    DiDModel (EitherModel R S) O (W ⊕ V) where
  admissible r := {w | Sum.elim (fun x ↦ x ∈ DiDModel.admissible r.left)
    (fun y ↦ y ∈ DiDModel.admissible r.right) w}
  observe r := Sum.elim (DiDModel.observe r.left) (DiDModel.observe r.right)

instance alternativeTarget [DiDTarget R Q O W T] [DiDTarget S Q O V T] :
    DiDTarget (EitherModel R S) Q O (W ⊕ V) T where
  value r q data := Sum.elim (DiDTarget.value r.left q data) (DiDTarget.value r.right q data)

/-- A shared query gives the union, possibly with gaps. The application must
use the same economic target in both rules, including the same treated group.
Every witness uses one whole model. No mean is needed for a law-valued query. -/
theorem identify_alternative [DiDModel R O W] [DiDModel S O V]
    [DiDTarget R Q O W T] [DiDTarget S Q O V T] (r : R) (s : S) (q : Q) (data : O) :
    identify (EitherModel.mk r s) q data =
      identify r q data ∪ identify s q data := by
  ext x
  simp only [identify, MathEconLib.Identification.mem_identifiedSet, Set.mem_union]
  constructor
  · rintro ⟨w | v, hm, ho, hx⟩
    · exact Or.inl ⟨w, hm, ho, hx⟩
    · exact Or.inr ⟨v, hm, ho, hx⟩
  · rintro (⟨w, hm, ho, hx⟩ | ⟨v, hm, ho, hx⟩)
    · exact ⟨Sum.inl w, hm, ho, hx⟩
    · exact ⟨Sum.inr v, hm, ho, hx⟩

variable {Ω C : Type*} [Fintype Ω] {D : Panel Ω}

/-- A staggered design with explicit control-specific bounds on untreated trend gaps. -/
structure TrendBounds (D : Panel Ω) (C : Type*) where
  design : Design D C
  allowance : C → ℝ

noncomputable instance trendModel : MeanModel (TrendBounds D C) (ℤ → Ω → ℝ) (Schedule Ω) where
  admissible r := r.design.admissible r.allowance
  observe _ := observedSchedule D
  untreated r Y := mean D (some r.design.g) r.design.hg (Y none r.design.t)

noncomputable instance trendTreatedMean : TreatedMean (TrendBounds D C) (ℤ → Ω → ℝ) where
  post r data := mean D (some r.design.g) r.design.hg (data r.design.t)

/-- Reading the treated post mean from the recorded panel recovers precisely
the sharp ATT set for bounded violations of parallel trends. -/
theorem identify_trend_att (A : Design D C) (δ : C → ℝ) :
    identify (TrendBounds.mk A δ) Effect.att D.observed = band A.contrast δ := by
  rw [← A.identifiedSet_public_eq δ]
  ext θ
  unfold identify
  rw [MathEconLib.Identification.mem_identifiedSet, MathEconLib.Identification.mem_identifiedSet]
  refine exists_congr fun Y ↦ and_congr_right fun _ ↦ and_congr_right fun h ↦ ?_
  change A.post - mean D (some A.g) A.hg (Y none A.t) = θ ↔ A.att Y = θ
  rw [A.att_eq (observedSchedule_eq_iff.mp h)]

/-- The sharp ATT set at any recorded panel with the same cohorts and population weights. -/
theorem identify_trend_att_data (A : Design D C)
    (δ : C → ℝ) (Y : ℤ → Ω → ℝ) :
    identify (TrendBounds.mk A δ) Effect.att Y =
      band (fun c ↦ mean D (some A.g) A.hg (Y A.t - Y A.b) -
        mean D (A.control c) (A.hc c) (Y A.t - Y A.b)) δ :=
  identify_trend_att (D := { D with observed := Y })
    ⟨A.g, A.b, A.t, A.a, A.control, A.before, A.after, A.safe, A.hg, A.hc⟩ δ

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
