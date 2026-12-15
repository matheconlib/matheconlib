/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.ReturnMechanism
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unified Growth Theory (2011), Chapter 5

Equations (5.1)–(5.3), (5.8)–(5.19), and a conditional permanent exclusion
of the joint Malthusian corner. The book's τ is `P.q`. Education has unit
time cost `P.u = 1`. `P.E` is the supplied optimal education response.
The household optimization bridge is separate from these accounting identities.

The unconstrained recursion has three coordinates because inherited innovation
does not enter that branch. The constrained recursion retains all four.
Neither branch formula asserts that its region is invariant.

The permanent escape theorem assumes a realized schooling onset, viability at every date,
the schooling cutoff, ordered innovation, and enough accumulated technology.
It does not assert convergence, positive schooling forever, or modern growth.

## References

Oded Galor (2011), *Unified Growth Theory*, Princeton University Press,
Chapter 5, §§5.4–5.6. [Chapter](https://doi.org/10.1515/9781400838868-006).
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBook

/-- The restrictions on units and time costs used below. Shape restrictions,
schooling optimality, and path viability are separate hypotheses. -/
structure BookAssumptions (P : Model) : Prop where
  regular : P.Regular
  unitCost : P.u = 1
  cheap : P.q < P.γ

/-- Equation (5.1), with α the elasticity of human capital. -/
def output (P : Model) (H A X : ℝ) : ℝ := H ^ P.α * (A * X) ^ (1 - P.α)

/-- Effective resources per full-time worker, equation (5.2). -/
def resources (A X L : ℝ) : ℝ := A * X / L

/-- Equation (5.2), the full-time production normalization. -/
theorem output_per_worker (P : Model) {H A X L : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A * X) (hL : 0 < L) :
    output P H A X / L = (H / L) ^ P.α * (resources A X L) ^ (1 - P.α) := by
  rw [resources, Real.div_rpow hH hL.le, Real.div_rpow hA hL.le,
    div_mul_div_comm, ← Real.rpow_add hL]
  simp [output]

/-- No property rights over land: all full-time output is labor income (5.3). -/
theorem income_eq_output (P : Model) (s : State) {A X : ℝ}
    (hx : s.x = resources A X s.L) :
    z P s = (P.h s.e s.g) ^ P.α * (resources A X s.L) ^ (1 - P.α) := by
  simp only [z, hx]

variable {P : Model} {s : State}

theorem cost_eq (h : BookAssumptions P) (e : ℝ) : cost P e = P.q + e := by
  simp [cost, h.unitCost]

/-- Equations (5.8) and (5.10), including equality at the frontier. -/
theorem fertility_formula (h : BookAssumptions P) (s : State) :
    births P s = min P.γ (1 - P.c / z P s) / (P.q + P.E (P.innov s.e s.L)) := by
  simp [births, time, cost, school, rate, h.unitCost]

/-- Direct interface for the household-optimality theorem; cheap child rearing
is not needed for the allocation identities. -/
theorem allocation_identities (P : Model) (s : State) (hr : P.Regular)
    (hu : P.u = 1) (v : viable P s) :
    births P s = min P.γ (1 - P.c / z P s) /
      (P.q + P.E (P.innov s.e s.L)) ∧
    births P s * (P.q + P.E (P.innov s.e s.L)) = time P (z P s) := by
  have hc := (positive hr v).2.1
  have hc' : cost P (school P s) = P.q + P.E (P.innov s.e s.L) := by
    simp [cost, school, rate, hu]
  constructor
  · simp [births, time, cost, school, rate, hu]
  · rw [← hc', births]
    exact div_mul_cancel₀ _ hc.ne'

theorem fertility_high (h : BookAssumptions P) (v : viable P s)
    (hz : frontier P ≤ z P s) : births P s = P.γ / (P.q + school P s) := by
  rw [births, time, min_eq_left ((frontier_iff h.regular
    (h.regular.2.2.2.2.1.trans v.2.2.2.2)).mp hz), cost_eq h]

theorem fertility_low (h : BookAssumptions P) (v : viable P s)
    (hz : z P s ≤ frontier P) :
    births P s = (1 - P.c / z P s) / (P.q + school P s) := by
  have hzpos := h.regular.2.2.2.2.1.trans v.2.2.2.2
  have ht : 1 - P.c / z P s ≤ P.γ := by
    have hf : 0 < 1 - P.γ := sub_pos.mpr h.regular.2.2.2.1
    have hh := (le_div_iff₀ hf).mp hz
    have hc : (1 - P.γ) ≤ P.c / z P s :=
      (le_div_iff₀ hzpos).mpr (by simpa [mul_comm] using hh)
    linarith
  rw [births, time, min_eq_right ht, cost_eq h]

/-- Equation (5.8): the number of children times their unit time cost. -/
theorem child_time (h : BookAssumptions P) (v : viable P s) :
    births P s * (P.q + school P s) = time P (z P s) := by
  have hc := (positive h.regular v).2.1
  rw [births, ← cost_eq h]
  exact div_mul_cancel₀ _ hc.ne'

/-- The four-dimensional constrained branch, equations (5.14), (5.16), (5.17). -/
def constrainedStep (P : Model) (s : State) : State :=
  ⟨school P s, rate P s,
    ((1 + rate P s) * (P.q + school P s) / (1 - P.c / z P s)) * s.x,
    ((1 - P.c / z P s) / (P.q + school P s)) * s.L⟩

theorem constrained_step (h : BookAssumptions P) (v : viable P s)
    (hz : z P s ≤ frontier P) : step P s = constrainedStep P s := by
  have hn := fertility_low h v hz
  simp only [step, constrainedStep, hn, div_div_eq_mul_div]

structure ReducedState where
  e : ℝ
  x : ℝ
  L : ℝ

def project (s : State) : ReducedState := ⟨s.e, s.x, s.L⟩

/-- The three-dimensional unconstrained branch, equation (5.18). -/
def unconstrainedStep (P : Model) (s : ReducedState) : ReducedState :=
  let g := P.innov s.e s.L
  let e := P.E g
  ⟨e, ((1 + g) * (P.q + e) / P.γ) * s.x, (P.γ / (P.q + e)) * s.L⟩

theorem unconstrained_step (h : BookAssumptions P) (v : viable P s)
    (hz : frontier P ≤ z P s) :
    project (step P s) = unconstrainedStep P (project s) := by
  have hn := fertility_high h v hz
  simp only [project, step, unconstrainedStep, hn, school, rate, div_div_eq_mul_div]

/-- Equation (5.19): education and innovation ignore inherited x and g. -/
theorem education_technology (P : Model) (s : State) :
    (step P s).e = P.E (P.innov s.e s.L) ∧
    (step P s).g = P.innov s.e s.L := ⟨rfl, rfl⟩

/-- The exact threshold part of (5.9); existence of the cutoff is a premise. -/
theorem education_threshold (h : BookAssumptions P) {b : ℝ}
    (hc : SchoolCutoff P b) (v : viable P s) :
    ((step P s).e = 0 ↔ rate P s ≤ b) ∧
    (0 < (step P s).e ↔ b < rate P s) := by
  have hg : 0 ≤ rate P s :=
    h.regular.2.2.2.2.2.2.2.2.2 _ _ v.1 v.2.2.2.1
  have he : 0 ≤ P.E (rate P s) := h.regular.2.2.2.2.2.2.2.2.1 _ hg
  have hz := hc _ hg
  change (_ ↔ _) ∧ (0 < P.E (rate P s) ↔ _)
  refine ⟨hz, ?_⟩
  constructor
  · intro hp
    exact lt_of_not_ge fun hh => hp.ne' (hz.mpr hh)
  · intro hp
    exact lt_of_le_of_ne he (Ne.symm fun hh => hp.not_ge (hz.mp hh))

/-- Equation (5.12). -/
def nextTechnology (P : Model) (s : State) (A : ℝ) : ℝ := (1 + rate P s) * A

theorem technology_growth (P : Model) (s : State) {A : ℝ} (hA : A ≠ 0) :
    (nextTechnology P s A - A) / A = rate P s := by
  unfold nextTechnology
  field_simp
  ring

/-- Equation (5.15), now with the explicit technology stock. -/
theorem resources_next (h : BookAssumptions P) (v : viable P s)
    {A X : ℝ} (hx : s.x = resources A X s.L) :
    (step P s).x = resources (nextTechnology P s A) X (step P s).L := by
  have hn := (positive h.regular v).2.2.1.ne'
  have hL := v.2.2.2.1.ne'
  change (1 + rate P s) / births P s * s.x =
    ((1 + rate P s) * A) * X / (births P s * s.L)
  rw [hx, resources]
  field_simp

/-- Accounting consistency propagates along the whole trajectory. -/
theorem resources_path (h : BookAssumptions P) {r : ℕ → State} {A : ℕ → ℝ} {X : ℝ}
    (hv : ∀ t, viable P (r t)) (hs : ∀ t, r (t + 1) = step P (r t))
    (ha : ∀ t, A (t + 1) = nextTechnology P (r t) (A t))
    (h0 : (r 0).x = resources (A 0) X (r 0).L) :
    ∀ t, (r t).x = resources (A t) X (r t).L := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [hs t, ha t]
    exact resources_next h (hv t) ih

/-- Enough accumulated technology permanently excludes the joint corner.
The onset and stock bound are assumptions, not conclusions of Chapter 5's
recursion alone. This is not a theorem that every path reaches modern growth. -/
theorem permanent_escape (h : BookAssumptions P) {b X : ℝ}
    {r : ℕ → State} {A : ℕ → ℝ} {i T : ℕ}
    (hb : 0 ≤ b) (hc : SchoolCutoff P b) (ho : InnovationOrder P)
    (hh : ∀ g : ℝ, 0 ≤ g → g ≤ b → P.h 0 b ≤ P.h 0 g)
    (hv : ∀ t, viable P (r t)) (hs : ∀ t, r (t + 1) = step P (r t))
    (ha : ∀ t, A (t + 1) = nextTechnology P (r t) (A t))
    (h0 : (r 0).x = resources (A 0) X (r 0).L)
    (hit : i < T) (he : (r i).e = 0) (hi : 0 < (r (i + 1)).e)
    (hA : lowResourceCeiling P b * (r i).L ≤ A T * X) :
    ∀ t ≥ T, ¬ AtMalthusianCorner P (r t) := by
  apply no_more_corners h.regular hb hc ho hh hv hs hit he hi
  rw [resources_path h hv hs ha h0 T, resources,
    div_mul_cancel₀ _ (hv T).2.2.2.1.ne']
  exact hA

/-- The education map at a fixed population scale, equation (5.23). -/
def fixedPopulationMap (P : Model) (L e : ℝ) : ℝ := P.E (P.innov e L)

/-- A bounded upper basin under explicit sign-crossing hypotheses.
This formalizes the direction of the fixed-L dynamics, not convergence and
not the endogenous-population path. The lower separator is `u`, the upper
fixed point `v`. -/
theorem fixed_population_upper_basin (P : Model) {L u v e₀ : ℝ}
    (hm : Monotone (fixedPopulationMap P L))
    (hv : fixedPopulationMap P L v = v)
    (hcross : ∀ e, u < e → e < v → e < fixedPopulationMap P L e)
    (hu0 : u < e₀) (h0v : e₀ ≤ v) :
    ∀ t : ℕ, u < (fixedPopulationMap P L)^[t] e₀ ∧
      (fixedPopulationMap P L)^[t] e₀ ≤ v ∧
      (fixedPopulationMap P L)^[t] e₀ ≤ (fixedPopulationMap P L)^[t + 1] e₀ := by
  have one (e : ℝ) (hue : u < e) (hev : e ≤ v) :
      e ≤ fixedPopulationMap P L e ∧ fixedPopulationMap P L e ≤ v := by
    refine ⟨?_, (hm hev).trans_eq hv⟩
    rcases hev.eq_or_lt with he|he
    · rw [he, hv]
    · exact (hcross e hue he).le
  intro t
  induction t with
  | zero => exact ⟨hu0, h0v, (one e₀ hu0 h0v).1⟩
  | succ t ih =>
    have ht := one _ ih.1 ih.2.1
    have hnext : u < (fixedPopulationMap P L)^[t + 1] e₀ := ih.1.trans_le ih.2.2
    have hbound : (fixedPopulationMap P L)^[t + 1] e₀ ≤ v := by
      rw [Function.iterate_succ_apply']
      exact ht.2
    refine ⟨hnext, hbound, ?_⟩
    simpa only [Function.iterate_succ_apply'] using (one _ hnext hbound).1

end MathEconLibExamples.Macroeconomics.GalorWeil.UnifiedBook
end
