/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.StaggeredDiD.SensitivityIdentification

/-!
# One identification question under alternative DiD models

The researcher supplies a rule and a target. Lean selects the applicable maps from
both types at elaboration time. Every route uses the same attainable-set definition.
A rule specifies restrictions on worlds. Its presence never proves those restrictions
hold or guarantees a world reproduces the observation.

Mean predictions support an untreated mean, an ATT given a treated post mean, and
their joint set. A model with richer structure can provide its own additional targets.
For example a changes-in-changes model can expose its counterfactual law directly.

Variation in the allowed drift is nested within one rule, so it is a parameter.
Changing to a model of rank evolution can change the latent space itself.
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity

/-- A research design together with its admissible worlds and observable implications.
For law-valued models the design must ensure the relevant first moment exists. -/
class MeanModel (Rule : Type*) (Obs : outParam (Type*)) (World : outParam (Type*)) where
  admissible : Rule → Set World
  observe : Rule → World → Obs
  untreated : Rule → World → ℝ

/-- A target supported by a specific model. The two explicit input types determine
the value to evaluate on each candidate world and its return type. -/
class DiDTarget (Rule : Type*) (Query : Type*) (World : outParam (Type*))
    (Result : outParam (Type*)) where
  value : Rule → Query → World → Result

/-- Request the mean in the treated group had treatment been withheld. -/
inductive Untreated where
  | mean

/-- Request an ATT at the supplied treated follow-up mean. -/
inductive Effect where
  | att (post : ℝ)

/-- Request the effect and the untreated mean from the same world. -/
inductive Joint where
  | attMean (post : ℝ)

variable {R O W Q T : Type*} [MeanModel R O W]

instance meanTarget : DiDTarget R Untreated W ℝ where
  value r _ := MeanModel.untreated r

noncomputable instance effectTarget : DiDTarget R Effect W ℝ where
  value r
    | .att post => fun w ↦ post - MeanModel.untreated r w

noncomputable instance jointTarget : DiDTarget R Joint W (ℝ × ℝ) where
  value r
    | .attMean post => fun w ↦ (post - MeanModel.untreated r w, MeanModel.untreated r w)

/-- Use one attainable-set definition for every supported rule and target. -/
def identify [DiDTarget R Q W T] (rule : R) (query : Q) (data : O) : Set T :=
  MathEconLib.Identification.identifiedSet (MeanModel.admissible rule)
    (MeanModel.observe rule) (DiDTarget.value rule query) data

/-- Any attainable mean gives an attainable effect and conversely, including when
the model cannot fit the observations. -/
theorem identify_att_eq (rule : R) (post : ℝ) (data : O) :
    identify rule (Effect.att post) data =
      (fun m ↦ post - m) '' identify rule Untreated.mean data := by
  unfold identify MathEconLib.Identification.identifiedSet
  rw [Set.image_image]
  rfl

/-- Asking for two quantities preserves the link between them. -/
theorem identify_joint_eq (rule : R) (post : ℝ) (data : O) :
    identify rule (Joint.attMean post) data =
      (fun m ↦ (post - m, m)) '' identify rule Untreated.mean data := by
  unfold identify MathEconLib.Identification.identifiedSet
  rw [Set.image_image]
  rfl

/-- The researcher maintains one of two rules for the whole population.
The two rules can have unrelated latent spaces but must share the same observables. -/
structure EitherModel (R S : Type*) where
  left : R
  right : S

variable {S V : Type*} [MeanModel S O V]

instance alternativeModel : MeanModel (EitherModel R S) O (W ⊕ V) where
  admissible r := {w | Sum.elim (fun x ↦ x ∈ MeanModel.admissible r.left)
    (fun y ↦ y ∈ MeanModel.admissible r.right) w}
  observe r := Sum.elim (MeanModel.observe r.left) (MeanModel.observe r.right)
  untreated r := Sum.elim (MeanModel.untreated r.left) (MeanModel.untreated r.right)

/-- Model uncertainty gives the union, which may have gaps even when the two
models each point identify a counterfactual. Each witness uses one whole model. -/
theorem identify_alternative_mean (r : R) (s : S) (data : O) :
    identify (EitherModel.mk r s) Untreated.mean data =
      identify r Untreated.mean data ∪ identify s Untreated.mean data := by
  ext x
  simp only [identify, MathEconLib.Identification.mem_identifiedSet, Set.mem_union]
  constructor
  · rintro ⟨w | v, hm, ho, hx⟩
    · exact Or.inl ⟨w, hm, ho, hx⟩
    · exact Or.inr ⟨v, hm, ho, hx⟩
  · rintro (⟨w, hm, ho, hx⟩ | ⟨v, hm, ho, hx⟩)
    · exact ⟨Sum.inl w, hm, ho, hx⟩
    · exact ⟨Sum.inr v, hm, ho, hx⟩

/-- Both routes use the same recorded treated mean. Mixing populations would
require a different economic assumption. -/
theorem identify_alternative_att (r : R) (s : S) (post : ℝ) (data : O) :
    identify (EitherModel.mk r s) (Effect.att post) data =
      identify r (Effect.att post) data ∪ identify s (Effect.att post) data := by
  rw [identify_att_eq, identify_alternative_mean, Set.image_union,
    identify_att_eq, identify_att_eq]

variable {Ω C : Type*} [Fintype Ω] {D : Panel Ω}

/-- A staggered design with explicit control-specific bounds on untreated trend gaps. -/
structure TrendBounds (D : Panel Ω) (C : Type*) where
  design : Design D C
  allowance : C → ℝ

noncomputable instance trendModel : MeanModel (TrendBounds D C) (ℤ → Ω → ℝ) (Schedule Ω) where
  admissible r := r.design.admissible r.allowance
  observe _ := observedSchedule D
  untreated r Y := mean D (some r.design.g) r.design.hg (Y none r.design.t)

/-- For a recorded panel, supplying the actual treated post mean recovers precisely
the sharp ATT set for bounded violations of parallel trends. -/
theorem identify_trend_att (A : Design D C) (δ : C → ℝ) :
    identify (TrendBounds.mk A δ) (Effect.att A.post) D.observed = band A.contrast δ := by
  rw [← A.identifiedSet_public_eq δ]
  ext θ
  unfold identify
  rw [MathEconLib.Identification.mem_identifiedSet, MathEconLib.Identification.mem_identifiedSet]
  refine exists_congr fun Y ↦ and_congr_right fun _ ↦ and_congr_right fun h ↦ ?_
  change A.post - mean D (some A.g) A.hg (Y none A.t) = θ ↔ A.att Y = θ
  rw [A.att_eq (observedSchedule_eq_iff.mp h)]

end MathEconLib.Examples.Econometrics.StaggeredDiD.Sensitivity
