/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ContractTheory.SignalRefinement
public import MathEconLibExamples.ContractTheory.HiddenAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rare diagnostic signal and the exact bounded wage needed for effort

Low effort produces no detection; high effort has detection probability `p > 0` and
private cost `c ≥ 0`. The coarse observation erases the detection and therefore has
the same distribution under both actions. If `c > 0`, no coarse wage can weakly
implement high effort. With the fine observation, paying zero on non-detection and
`c/p` on detection weakly implements high effort and participation at zero reservation
utility. Under limited liability a wage cap is feasible exactly when it is at least
`c/p`; the minimum expected fine wage is exactly `c`.

The attaining wage has an effort tie, consistent with MEL's weak-IC convention.
For strict implementation a strict inequality in the wage gap is needed.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.ContractTheory.SignalRefinement

open MathEconLib.Probability MathEconLib.ContractTheory.HiddenAction

/-- Low effort never detects; high effort produces the native binary Bernoulli signal. -/
def diagnosticLaw (p : unitInterval) : Bool → FinDist Bool
  | false => FinDist.pure false
  | true => HiddenAction.bernoulliBool p

/-- The high effort costs `c`, low effort costs zero. -/
def diagnosticCost (c : ℝ) : Bool → ℝ
  | false => 0
  | true => c

/-- The coarse contractible observation erases the entire diagnostic signal. -/
def coarseLaw (p : unitInterval) (a : Bool) : FinDist Unit :=
  (diagnosticLaw p a).map (fun _ ↦ ())

/-- The coarse laws of the two efforts are identical. -/
theorem coarseLaw_eq (p : unitInterval) : coarseLaw p true = coarseLaw p false := by
  apply FinDist.ext
  intro o
  cases o
  have h₁ : (coarseLaw p true).pmf () = 1 := by
    simp
  have h₂ : (coarseLaw p false).pmf () = 1 := by
    simp
  exact h₁.trans h₂.symm

/-- Any strictly costly high effort is impossible to implement under the coarse
observation, even allowing arbitrary (not just nonnegative) wages and utility. -/
theorem no_coarse_IC (p : unitInterval) {c : ℝ} (hc : 0 < c)
    (u : ℝ → ℝ) (t : Unit → ℝ) :
    ¬ EffortIC (coarseLaw p) u (diagnosticCost c) t true := by
  exact not_effortIC_of_map_eq (diagnosticLaw p) (fun _ ↦ ()) u (diagnosticCost c) t
    (a := true) (b := false) (coarseLaw_eq p) hc

/-- Target effort's exact expected fine wage. -/
theorem diagnostic_expect (p : unitInterval) (t : Bool → ℝ) :
    (diagnosticLaw p true).expect t =
      (p : ℝ) * t true + (1 - (p : ℝ)) * t false := by
  simp [diagnosticLaw, HiddenAction.bernoulliBool, FinDist.expect_mixture, FinDist.expect_pure]

private theorem utility_false (p : unitInterval) (c : ℝ) (t : Bool → ℝ) :
    agentUtility (diagnosticLaw p) id (diagnosticCost c) t false = t false := by
  simp [agentUtility, diagnosticLaw, diagnosticCost, FinDist.expect_pure]

private theorem utility_true (p : unitInterval) (c : ℝ) (t : Bool → ℝ) :
    agentUtility (diagnosticLaw p) id (diagnosticCost c) t true =
      (p : ℝ) * t true + (1 - (p : ℝ)) * t false - c := by
  simp only [agentUtility, Function.id_comp, diagnosticCost, diagnostic_expect]

/-- High effort is weakly IC exactly when the detection-weighted wage gap covers its cost. -/
theorem fine_IC_iff (p : unitInterval) (c : ℝ) (t : Bool → ℝ) :
    EffortIC (diagnosticLaw p) id (diagnosticCost c) t true ↔
      c ≤ (p : ℝ) * (t true - t false) := by
  rw [effortIC_iff]
  constructor
  · intro h
    have h' := h false
    rw [utility_false, utility_true] at h'
    nlinarith
  · intro h a
    cases a
    · rw [utility_false, utility_true]
      nlinarith
    · exact le_rfl

/-- Strictly preferring high effort requires strictly more than its cost in the
probability-weighted wage gap. -/
theorem fine_strict_iff (p : unitInterval) (c : ℝ) (t : Bool → ℝ) :
    agentUtility (diagnosticLaw p) id (diagnosticCost c) t false <
      agentUtility (diagnosticLaw p) id (diagnosticCost c) t true ↔
      c < (p : ℝ) * (t true - t false) := by
  rw [utility_false, utility_true]
  constructor <;> intro h <;> nlinarith

/-- A nonnegative wage implementing high effort costs the principal at least the
high effort's private cost in expected wages. -/
theorem expected_wage_lower (p : unitInterval) (c : ℝ) (t : Bool → ℝ)
    (hLL : LimitedLiability t)
    (hic : EffortIC (diagnosticLaw p) id (diagnosticCost c) t true) :
    c ≤ (diagnosticLaw p true).expect t := by
  have h := effortIC_iff.mp hic false
  rw [utility_false, utility_true] at h
  rw [diagnostic_expect]
  linarith [hLL false]

/-- The wage attaining the lower bound: zero on failure, a detection bonus `c/p`. -/
def premiumWage (p : unitInterval) (c : ℝ) : Bool → ℝ :=
  HiddenAction.twoOutcomeWage 0 (c / (p : ℝ))

/-- The detection bonus costs exactly `c` in expectation under high effort. -/
theorem premium_expect (p : unitInterval) (c : ℝ) (hp : 0 < (p : ℝ)) :
    (diagnosticLaw p true).expect (premiumWage p c) = c := by
  rw [diagnostic_expect]
  simp only [premiumWage, HiddenAction.twoOutcomeWage, ↓reduceIte, Bool.false_eq_true,
    mul_zero, add_zero]
  field_simp [hp.ne']

/-- The exact-cost fine wage implements high effort (ties are permitted). -/
theorem premium_IC (p : unitInterval) (c : ℝ) (hp : 0 < (p : ℝ)) :
    EffortIC (diagnosticLaw p) id (diagnosticCost c) (premiumWage p c) true := by
  rw [fine_IC_iff]
  have he : (p : ℝ) * (c / (p : ℝ)) = c := by field_simp [hp.ne']
  simp [premiumWage, HiddenAction.twoOutcomeWage, he]

/-- Zero reservation utility is attained at the exact-cost fine wage. -/
theorem premium_participates (p : unitInterval) (c : ℝ) (hp : 0 < (p : ℝ)) :
    Participates (diagnosticLaw p) id (diagnosticCost c) 0 (premiumWage p c) true := by
  simp only [Participates, agentUtility, Function.id_comp, diagnosticCost, premium_expect p c hp,
    sub_self, le_refl]

/-- The bonus schedule satisfies pointwise limited liability if effort cost is nonnegative. -/
theorem premium_LL (p : unitInterval) (c : ℝ) (hp : 0 < (p : ℝ)) (hc : 0 ≤ c) :
    LimitedLiability (premiumWage p c) := by
  intro b
  cases b
  · simp [premiumWage, HiddenAction.twoOutcomeWage]
  · exact div_nonneg hc hp.le

/-- The bonus schedule respects a cap at least as large as the nonnegative detection bonus. -/
theorem premium_cap (p : unitInterval) (c B : ℝ) (hp : 0 < (p : ℝ)) (hc : 0 ≤ c)
    (hB : c / (p : ℝ) ≤ B) : TransferCap B (premiumWage p c) := by
  intro b
  cases b
  · exact (div_nonneg hc hp.le).trans hB
  · exact hB

/-- The cap threshold is sharp. A limited-liability fine contract satisfying effort IC and
zero-reservation participation exists exactly when its cap is at least `c/p`. -/
theorem feasible_cap_iff (p : unitInterval) (c B : ℝ) (hp : 0 < (p : ℝ)) (hc : 0 ≤ c) :
    (∃ t : Bool → ℝ, LimitedLiability t ∧ TransferCap B t ∧
      EffortIC (diagnosticLaw p) id (diagnosticCost c) t true ∧
      Participates (diagnosticLaw p) id (diagnosticCost c) 0 t true) ↔
      c / (p : ℝ) ≤ B := by
  constructor
  · rintro ⟨t, hLL, hcap, hic, _⟩
    have hgap := (fine_IC_iff p c t).mp hic
    have hdiff : t true - t false ≤ B := by linarith [hLL false, hcap true]
    have h := hgap.trans (mul_le_mul_of_nonneg_left hdiff hp.le)
    exact (div_le_iff₀ hp).2 (by nlinarith)
  · intro h
    exact ⟨premiumWage p c, premium_LL p c hp hc, premium_cap p c B hp hc h,
      premium_IC p c hp, premium_participates p c hp⟩

/-- Strict implementation has the strictly larger feasible-cap region. At the exact
weak threshold a high-effort tie cannot be removed while respecting the cap. -/
theorem strict_cap_iff (p : unitInterval) (c B : ℝ) (hp : 0 < (p : ℝ)) (hc : 0 ≤ c) :
    (∃ t : Bool → ℝ, LimitedLiability t ∧ TransferCap B t ∧
      agentUtility (diagnosticLaw p) id (diagnosticCost c) t false <
        agentUtility (diagnosticLaw p) id (diagnosticCost c) t true ∧
      Participates (diagnosticLaw p) id (diagnosticCost c) 0 t true) ↔
      c / (p : ℝ) < B := by
  constructor
  · rintro ⟨t, hLL, hcap, hstrict, _⟩
    have hgap := (fine_strict_iff p c t).mp hstrict
    have hdiff : t true - t false ≤ B := by linarith [hLL false, hcap true]
    have h := hgap.trans_le (mul_le_mul_of_nonneg_left hdiff hp.le)
    exact (div_lt_iff₀ hp).2 (by nlinarith)
  · intro h
    have hB : 0 ≤ B := (div_nonneg hc hp.le).trans h.le
    have hprod : c < (p : ℝ) * B := by
      have hh := (div_lt_iff₀ hp).mp h
      nlinarith
    let t := HiddenAction.twoOutcomeWage 0 B
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro b
      cases b
      · exact le_rfl
      · exact hB
    · intro b
      cases b
      · exact hB
      · exact le_rfl
    · apply (fine_strict_iff p c t).2
      simpa [t, HiddenAction.twoOutcomeWage] using hprod
    · rw [Participates, utility_true]
      simp only [t, HiddenAction.twoOutcomeWage, ↓reduceIte, Bool.false_eq_true,
        mul_zero, add_zero]
      linarith

/-- At detection probability one half and cost one, coarse implementation is impossible
while fine implementation costs exactly one with a cap of two. -/
theorem half_diagnostic_example :
    (∀ t : Unit → ℝ, ¬ EffortIC (coarseLaw HiddenAction.half) id (diagnosticCost 1) t true) ∧
    ∃ t : Bool → ℝ, LimitedLiability t ∧ TransferCap 2 t ∧
      EffortIC (diagnosticLaw HiddenAction.half) id (diagnosticCost 1) t true ∧
      Participates (diagnosticLaw HiddenAction.half) id (diagnosticCost 1) 0 t true ∧
      (diagnosticLaw HiddenAction.half true).expect t = 1 := by
  have hp : 0 < (HiddenAction.half : ℝ) := by norm_num [HiddenAction.half]
  refine ⟨fun t ↦ no_coarse_IC HiddenAction.half (by norm_num) id t,
    premiumWage HiddenAction.half 1, premium_LL _ _ hp (by norm_num),
    premium_cap _ _ _ hp (by norm_num) (by norm_num [HiddenAction.half]),
    premium_IC _ _ hp, premium_participates _ _ hp, premium_expect _ _ hp⟩

end MathEconLibExamples.ContractTheory.SignalRefinement
