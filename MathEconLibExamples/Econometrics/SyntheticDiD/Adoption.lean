/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.SyntheticDiD.Basic
public import MathEconLibExamples.Econometrics.StaggeredDiD.Panel
public import MathEconLibExamples.Econometrics.StaggeredDiD.Calendar
public import MathEconLib.CausalInference.PotentialResponse

/-!
# Extracting a synthetic DiD block from adoption histories

The date maps can represent annual or monthly integer calendars. Each date has
an adoption-history potential-response schedule, selected at the unit's actual
cohort. Consistency and limited anticipation are separate substantive premises.
The target below uses the supplied unit and date weights, without asserting that
these weights reproduce a population group-time ATT.
-/

@[expose] public section

open MathEconLib.Probability MathEconLib.CausalInference

namespace MathEconLib.Examples.Econometrics.SyntheticDiD.Adoption

variable {Ω C I B A : Type*} [Fintype Ω]

/-- A common-cohort block, with donors eligible through every selected post date. -/
structure Block (D : StaggeredDiD.Panel Ω) (C I B A : Type*) where
  donor : C → Ω
  treated : I → Ω
  pre : B → ℤ
  post : A → ℤ
  g : ℤ
  a : ℕ
  cohort : ∀ i, D.cohort (treated i) = some g
  before : ∀ b, pre b + a < g
  after : ∀ t, g ≤ post t
  eligible : ∀ c t, StaggeredDiD.Comparison.notYet (post t) a (D.cohort (donor c)) = true

namespace Block

variable {D : StaggeredDiD.Panel Ω} (q : Block D C I B A)

def unit : C ⊕ I → Ω := Sum.elim q.donor q.treated

def date : B ⊕ A → ℤ := Sum.elim q.pre q.post

/-- At each date, the regime is a complete adoption history, including never adopting. -/
def atDate (t : ℤ) : PotentialResponse (Option ℤ) Ω ℝ :=
  fun h i ↦ D.potential h t i

/-- Recorded outcomes agree with explicit selection, only on the extracted cells. -/
def Consistent : Prop := ∀ u t,
  D.observed (q.date t) (q.unit u) =
    PotentialResponse.select (atDate (D := D) (q.date t)) D.cohort (q.unit u)

/-- Outside anticipation windows, selected cells equal their never-adopting response. -/
def LimitedAnticipation : Prop := ∀ u t,
  StaggeredDiD.Comparison.notYet (q.date t) q.a (D.cohort (q.unit u)) = true →
    D.potential (D.cohort (q.unit u)) (q.date t) (q.unit u) =
      D.potential none (q.date t) (q.unit u)

def observedBlock : Panel C I B A := fun u t ↦ D.observed (q.date t) (q.unit u)

def neverBlock : Panel C I B A := fun u t ↦ D.potential none (q.date t) (q.unit u)

/-- Own-adoption versus never-adoption response for each treated follow-up cell. -/
def ownEffect (i : I) (t : A) : ℝ :=
  D.potential (some q.g) (q.post t) (q.treated i) -
    D.potential none (q.post t) (q.treated i)

/-- Post eligibility implies pre eligibility; one selected post date suffices. -/
theorem donor_pre_safe [Nonempty A] (c : C) (b : B) :
    StaggeredDiD.Comparison.notYet (q.pre b) q.a (D.cohort (q.donor c)) = true := by
  obtain ⟨t⟩ := ‹Nonempty A›
  have hb := q.before b
  have ht := q.after t
  exact StaggeredDiD.Comparison.notYet_of_le q.a _ (by omega) (q.eligible c t)

theorem treated_pre_safe (i : I) (b : B) :
    StaggeredDiD.Comparison.notYet (q.pre b) q.a (D.cohort (q.treated i)) = true := by
  rw [q.cohort i, StaggeredDiD.Comparison.notYet_safe]
  exact q.before b

private theorem safe_observed (hc : q.Consistent) (ha : q.LimitedAnticipation)
    (u : C ⊕ I) (t : B ⊕ A)
    (hs : StaggeredDiD.Comparison.notYet (q.date t) q.a (D.cohort (q.unit u)) = true) :
    q.observedBlock u t = q.neverBlock u t :=
  (hc u t).trans (ha u t hs)

/-- Calendar safety, consistency and limited anticipation give the exact block equation. -/
theorem observed_eq [Nonempty A] (hc : q.Consistent) (ha : q.LimitedAnticipation) :
    q.observedBlock = q.neverBlock + treatment q.ownEffect := by
  funext u t
  cases u with
  | inl c =>
    cases t with
    | inl b =>
      exact (q.safe_observed hc ha (.inl c) (.inl b) (q.donor_pre_safe c b)).trans
        (add_zero _).symm
    | inr a =>
      exact (q.safe_observed hc ha (.inl c) (.inr a) (q.eligible c a)).trans
        (add_zero _).symm
  | inr i =>
    cases t with
    | inl b =>
      exact (q.safe_observed hc ha (.inr i) (.inl b) (q.treated_pre_safe i b)).trans
        (add_zero _).symm
    | inr a =>
      have h := hc (.inr i) (.inr a)
      change D.observed (q.post a) (q.treated i) =
        D.potential (D.cohort (q.treated i)) (q.post a) (q.treated i) at h
      rw [q.cohort i] at h
      change D.observed (q.post a) (q.treated i) =
        D.potential none (q.post a) (q.treated i) + q.ownEffect i a
      rw [h, ownEffect]
      ring

variable [Fintype C] [Fintype I] [Fintype B] [Fintype A] [Nonempty A]
variable (ω : FinDist C) (ν : FinDist I) (l : FinDist B) (π : FinDist A)

/-- The weighted effect error is exactly the never-adopting contrast. -/
theorem weighted_error (hc : q.Consistent) (ha : q.LimitedAnticipation) :
    contrast ω ν l π q.observedBlock - ν.expect (fun i ↦ π.expect (q.ownEffect i)) =
      contrast ω ν l π q.neverBlock :=
  error_eq ω ν l π _ _ _ (q.observed_eq hc ha)

/-- Recovery requires exactly zero never-adopting contrast for the supplied weights. -/
theorem weighted_recovers_iff (hc : q.Consistent) (ha : q.LimitedAnticipation) :
    contrast ω ν l π q.observedBlock = ν.expect (fun i ↦ π.expect (q.ownEffect i)) ↔
      contrast ω ν l π q.neverBlock = 0 :=
  recovers_iff ω ν l π _ _ _ (q.observed_eq hc ha)

end Block

end MathEconLib.Examples.Econometrics.SyntheticDiD.Adoption
