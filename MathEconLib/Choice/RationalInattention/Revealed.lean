/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Mechanism.CyclicMonotonicity
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite revealed attention on observed experiments

Contexts share a prior, payoff states, and available action labels. Each observed
state-dependent choice rule is an experiment whose signal is its recommended action.
Cross-context gross value permits every deterministic reassignment of that signal.
NIAS uses joint-probability inequalities, so null recommendations need no posterior.
NIAC is the closed-path cycle condition on these maximized gross values.

The final equivalence rationalizes choice against the finite collection of observed
experiments, with unrestricted real costs common across contexts. `Extension` and
`Garbling` handle arbitrary finite signals and garblings. No entropy is assumed.

## References

Andrew Caplin and Mark Dean (2015), *Revealed Preference, Rational Inattention, and Costly
Information Acquisition*, American Economic Review 105(7), 2183–2203.
[DOI](https://doi.org/10.1257/aer.20140117). We use one prior and a common feasible action set.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI.Revealed

variable {Ω J T : Type*} [Fintype Ω] [Fintype J]

/-- Joint-probability weighted payoff after signal `j` from experiment `s`. -/
def signalPayoff (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) (t s : T) (j a : J) : ℝ :=
  ∑ ω, μ.pmf ω * (p s ω).pmf j * u t ω a

/-- Gross payoff after applying a deterministic reassignment to the signal. -/
def reassignedPayoff (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) (t s : T) (r : J → J) : ℝ :=
  ∑ j, signalPayoff μ u p t s j (r j)

/-- Observed gross payoff, following the recommendation in its own context. -/
def observedPayoff (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) (t : T) : ℝ :=
  reassignedPayoff μ u p t t id

/-- Maximum gross payoff from an observed experiment with free action reassignment. -/
def grossValue (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) (t s : T) : ℝ := by
  classical
  exact Finset.univ.sup' ⟨id, Finset.mem_univ _⟩ (reassignedPayoff μ u p t s)

/-- No improving switch, expressed without division by signal probability. -/
def NIAS (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) : Prop :=
  ∀ t j a, signalPayoff μ u p t t j a ≤ signalPayoff μ u p t t j j

/-- Cycle inequalities for maximized cross-context gross values, in Rochet's convention. -/
def NIAC (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) : Prop :=
  Mechanism.DirectMechanism.Quasilinear.CyclicallyMonotone (grossValue μ u p) id

/-- A single context-independent cost for each observed experiment deters all imitations. -/
def Rationalizes (μ : FinDist Ω) (u : T → Ω → J → ℝ)
    (p : T → Ω → FinDist J) (c : T → ℝ) : Prop :=
  ∀ t s r, reassignedPayoff μ u p t s r - c s ≤ observedPayoff μ u p t - c t

variable (μ : FinDist Ω) (u : T → Ω → J → ℝ) (p : T → Ω → FinDist J)

/-- The recorded diagonal is ordinary prior expected utility of stochastic choice. -/
theorem observedPayoff_eq_expect (t : T) :
    observedPayoff μ u p t = μ.expect (fun ω ↦ (p t ω).expect (u t ω)) := by
  simp only [observedPayoff, reassignedPayoff, signalPayoff, id_eq,
    FinDist.expect_eq_sum, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_comm

/-- A recommendation of zero unconditional probability contributes zero payoff. -/
theorem signalPayoff_eq_zero_of_null (t s : T) (j a : J)
    (hj : (μ.finMixture (p s)).pmf j = 0) : signalPayoff μ u p t s j a = 0 := by
  have hz : ∀ ω, μ.pmf ω * (p s ω).pmf j = 0 := by
    have hsum : (∑ ω, μ.pmf ω * (p s ω).pmf j) = 0 := hj
    exact fun ω ↦ (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ ↦ mul_nonneg (μ.nonneg x) ((p s x).nonneg j))).1 hsum ω
      (Finset.mem_univ ω)
  simp only [signalPayoff, hz, zero_mul, Finset.sum_const_zero]

/-- Each reassignment earns at most the cross-context gross value. -/
theorem reassignedPayoff_le_grossValue (t s : T) (r : J → J) :
    reassignedPayoff μ u p t s r ≤ grossValue μ u p t s := by
  classical
  exact Finset.le_sup' _ (Finset.mem_univ r)

/-- Bound gross value by bounding the payoff of every reassignment. -/
theorem grossValue_le_iff (t s : T) (b : ℝ) :
    grossValue μ u p t s ≤ b ↔ ∀ r, reassignedPayoff μ u p t s r ≤ b := by
  classical
  have h := Finset.sup'_le_iff
    (s := (Finset.univ : Finset (J → J))) ⟨id, Finset.mem_univ _⟩
    (reassignedPayoff μ u p t s) (a := b)
  exact h.trans (by simp only [Finset.mem_univ, forall_true_left])

/-- A deterministic reassignment attains the cross-context maximum. -/
theorem grossValue_attained (t s : T) :
    ∃ r, grossValue μ u p t s = reassignedPayoff μ u p t s r := by
  classical
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) ⟨id, Finset.mem_univ _⟩ (reassignedPayoff μ u p t s)
  exact ⟨r, hr⟩

/-- No profitable individual switch is equivalent to no profitable reassignment. -/
theorem nias_iff_reassignments : NIAS μ u p ↔
    ∀ t r, reassignedPayoff μ u p t t r ≤ observedPayoff μ u p t := by
  classical
  constructor
  · intro h t r
    exact Finset.sum_le_sum fun j _ ↦ h t j (r j)
  · intro h t j a
    have hh := h t (Function.update id j a)
    have he : (∑ k ∈ Finset.univ.erase j,
        signalPayoff μ u p t t k ((Function.update id j a) k)) =
        ∑ k ∈ Finset.univ.erase j, signalPayoff μ u p t t k k := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Function.update_of_ne (Finset.ne_of_mem_erase hk), id_eq]
    have h₁ := Finset.sum_erase_add Finset.univ
      (fun k ↦ signalPayoff μ u p t t k ((Function.update id j a) k))
      (Finset.mem_univ j)
    have h₂ := Finset.sum_erase_add Finset.univ
      (fun k ↦ signalPayoff μ u p t t k k) (Finset.mem_univ j)
    simp only [Function.update_self] at h₁
    change (∑ k, signalPayoff μ u p t t k ((Function.update id j a) k)) ≤
      ∑ k, signalPayoff μ u p t t k k at hh
    rw [he] at h₁
    linarith

/-- NIAS is exactly optimality of following the diagonal recommendation. -/
theorem nias_iff_diagonal : NIAS μ u p ↔
    ∀ t, observedPayoff μ u p t = grossValue μ u p t t := by
  rw [nias_iff_reassignments]
  constructor
  · intro h t
    exact le_antisymm (reassignedPayoff_le_grossValue μ u p t t id)
      ((grossValue_le_iff μ u p t t _).2 (h t))
  · intro h t r
    rw [h t]
    exact reassignedPayoff_le_grossValue μ u p t t r

/-- Rochet gives common costs exactly when maximized gross values obey NIAC. -/
theorem niac_iff_common_costs : NIAC μ u p ↔
    ∃ c : T → ℝ, ∀ t s,
      grossValue μ u p t s - c s ≤ grossValue μ u p t t - c t := by
  exact (Mechanism.DirectMechanism.Quasilinear.exists_payment_iff_cyclicallyMonotone
    (grossValue μ u p) id).symm

/-- Finite revealed-attention test against all observed experiments and reassignments. -/
theorem exists_rationalizes_iff : (∃ c, Rationalizes μ u p c) ↔ NIAS μ u p ∧ NIAC μ u p := by
  constructor
  · rintro ⟨c, hc⟩
    have hn : NIAS μ u p := (nias_iff_reassignments μ u p).2 fun t r ↦ by
      have := hc t t r
      linarith
    refine ⟨hn, (niac_iff_common_costs μ u p).2 ⟨c, ?_⟩⟩
    intro t s
    have hm : grossValue μ u p t s ≤ observedPayoff μ u p t + c s - c t :=
      (grossValue_le_iff μ u p t s _).2 fun r ↦ by
        have := hc t s r
        linarith
    rw [(nias_iff_diagonal μ u p).1 hn t] at hm
    linarith
  · rintro ⟨hn, ha⟩
    obtain ⟨c, hc⟩ := (niac_iff_common_costs μ u p).1 ha
    refine ⟨c, fun t s r ↦ ?_⟩
    have hr := reassignedPayoff_le_grossValue μ u p t s r
    have hd := (nias_iff_diagonal μ u p).1 hn t
    have hh := hc t s
    linarith

end MathEconLib.Choice.RI.Revealed
