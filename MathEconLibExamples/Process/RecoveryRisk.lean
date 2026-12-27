/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.RecoverySubscription
public import MathEconLib.Probability.FinDist.RewardVariance
public import MathEconLib.Probability.FinDist.StationaryEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Risk of paying for flexibility without changing strategy

Keep the old strategic rule, reoptimize dispatch within it and pay the
subscription justified by full reoptimization from the invariant law.
The resulting mean loss per period is the opportunity cost of retaining
the rule. After removing this drift, a Markov variance certificate controls
all horizons. The reward is the statewise expected dispatch saving, so the
certificate covers regime risk, excluding within-state execution noise.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Probability MathEconLib.DynamicProgramming.StochasticBellman NNReal
open Filter Topology

noncomputable section

variable {X : Type*} [Fintype X] (P : X → FinDist X) (μ : FinDist X) (r : X → ℝ)

/-- Centered second moment recursion. The accumulator z also permits
initial reserves or liabilities. -/
def riskMoment : ℕ → X → ℝ → ℝ
  | 0, _, z => z ^ 2
  | n + 1, i, z => (P i).expect fun j ↦ riskMoment n j (z + (r i - μ.expect r))

/-- Stationary innovation variance for a supplied potential. -/
def innovation (v : X → ℝ) : ℝ :=
  μ.expect fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2

/-- A Poisson certificate for the statewise cash flow. -/
def Balances (v : X → ℝ) : Prop :=
  ∀ i, 0 < μ.pmf i → r i + ((P i).expect v - v i) = μ.expect r

/-- Variance is unambiguous even if the certificate is not unique. -/
theorem innovation_unique (hμ : FinDist.finMixture μ P = μ)
    {v w : X → ℝ} (hv : Balances P μ r v) (hw : Balances P μ r w) :
    innovation P μ v = innovation P μ w :=
  FinDist.poisson_variance_eq hμ (r := r) hv hw

/-- A stationary Markov model with one allowed strategic rule. -/
private def locked : Model X Unit where
  menu := fun _ ↦ {()}
  available := fun _ ↦ ⟨(), by simp⟩
  reward := fun i _ ↦ r i
  row := fun i _ ↦ P i

/-- Turn a row overlap bound into a Poisson certificate with an explicit
span. The reference state comes from the probability distribution. -/
theorem balance_exists (hμ : FinDist.finMixture μ P = μ)
    {k R : ℝ} (hk : 0 ≤ k) (hlt : k < 1)
    (mix : ∀ i j, i ≠ j → tv (P i) (P j) ≤ k)
    (hr : ∀ i j, r i - r j ≤ R) :
    ∃ v, Balances P μ r v ∧ ∀ i j, |v i - v j| ≤ R / (1 - k) := by
  obtain ⟨o, _⟩ := μ.exists_pmf_pos
  have hm : RowBound (locked P r) k := fun i j h _ _ _ _ ↦ mix i j h
  obtain ⟨v, g, he⟩ := bias_exists (locked P r) o hk hlt hm
  have eqn (i) : r i + (P i).expect v = v i + g := by
    simpa [locked, bellman, score] using he i
  have hmean : μ.expect r = g := by
    have h : r + (fun i ↦ (P i).expect v) = v + (fun _ ↦ g) := funext eqn
    have hh := congrArg (fun f ↦ μ.expect f) h
    rw [FinDist.expect_add, FinDist.expect_add, ← FinDist.expect_finMixture, hμ,
      FinDist.expect_const] at hh
    linarith
  have bound (i j) : v i - v j ≤ R / (1 - k) := by
    have h0 : ∀ i j, bellman (locked P r) 0 0 i - bellman (locked P r) 0 0 j ≤ R := by
      simpa [locked, bellman, score] using hr
    simpa using bias_span (locked P r) 1 hm (by simpa using hlt) h0 v g he i j
  refine ⟨v, fun i _ ↦ ?_, fun i j ↦ ?_⟩
  · linarith [eqn i]
  · rw [abs_sub_le_iff]
    exact ⟨bound i j, bound j i⟩

/-- The same variance governs the asymptotic rate and the finite
horizon estimate, including periodic chains with a supplied potential. -/
theorem risk_rate (hμ : FinDist.finMixture μ P = μ) {v : X → ℝ}
    (hv : Balances P μ r v) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ riskMoment P μ r n i 0) / n)
      atTop (𝓝 (innovation P μ v)) := by
  exact FinDist.reward_variance_rate hμ (c := fun i ↦ r i - μ.expect r) (v := v)
    (fun i hi ↦ by linarith [hv i hi]) (riskMoment P μ r)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Backward evaluation of a terminal payoff on savings net of a fixed fee. -/
def cash (fee : ℝ) (payoff : ℝ → ℝ) : ℕ → X → ℝ → ℝ
  | 0, _, z => payoff z
  | n + 1, i, z => (P i).expect fun j ↦ cash fee payoff n j (z + (r i - fee))

/-- Removing the deterministic fee excess recovers the centered process. -/
theorem cash_center (fee gap : ℝ) (h : fee = μ.expect r + gap)
    (n : ℕ) (i : X) (z : ℝ) :
    cash P r fee (fun x ↦ x ^ 2) n i (z + n * gap) = riskMoment P μ r n i z := by
  induction n generalizing i z with
  | zero => simp [cash, riskMoment]
  | succ n ih =>
    rw [cash, riskMoment]
    congr 1
    funext j
    rw [← ih]
    congr 1
    push_cast
    rw [h]
    ring

private theorem shift_cash (fee : ℝ) (n : ℕ) (i : X) (z : ℝ) :
    cash P r fee id n i z = z + cash P r fee id n i 0 := by
  induction n generalizing i z with
  | zero => simp [cash]
  | succ n ih =>
    rw [cash, cash, zero_add, ← FinDist.expect_const_add]
    congr 1
    funext j
    rw [ih j (z + _), ih j (r i - fee), add_assoc]

/-- Charging more than the invariant mean generates a linear expected deficit. -/
theorem cash_mean (hμ : FinDist.finMixture μ P = μ)
    (fee : ℝ) (n : ℕ) :
    μ.expect (fun i ↦ cash P r fee id n i 0) = n * (μ.expect r - fee) := by
  induction n with
  | zero => simp [cash, FinDist.expect_const]
  | succ n ih =>
    let f := fun i ↦ cash P r fee id n i 0
    have he : (fun i ↦ cash P r fee id (n + 1) i 0) =
        (fun i ↦ r i - fee) + (fun i ↦ (P i).expect f) := by
      funext i
      rw [cash, zero_add, Pi.add_apply, ← FinDist.expect_const_add]
      exact congrArg (P i).expect (funext fun j ↦ shift_cash P r fee n j _)
    rw [he, FinDist.expect_add, FinDist.expect_sub, FinDist.expect_const,
      ← FinDist.expect_finMixture, hμ]
    unfold f
    rw [ih]
    push_cast
    ring

variable {A : Type*} (M : Model X A) (β : ℝ≥0) (hβ : β < 1)
  (old new : X → A → ℝ) (π : X → A)

/-- Pay the full strategic subscription but keep the old investment policy.
The mean loss is exactly the forgone opportunity cost times the horizon.
One stationary innovation variance controls the RMS around this drift.
The bound uses only the range of direct savings and the row TV bound. -/
theorem locked_risk
    (hμ : FinDist.finMixture μ (fun i ↦ M.row i (π i)) = μ)
    (ha : ∀ i, π i ∈ M.menu i)
    (ho : ∀ i, score (net M old) β (present M β old hβ) i (π i) = present M β old hβ i)
    {k R : ℝ} (hk : 0 ≤ k) (hlt : k < 1)
    (mix : ∀ i j, i ≠ j → tv (M.row i (π i)) (M.row j (π j)) ≤ k)
    (hr : ∀ i j, (old i (π i) - new i (π i)) - (old j (π j) - new j (π j)) ≤ R) :
    let Q := fun i ↦ M.row i (π i)
    let saving := fun i ↦ old i (π i) - new i (π i)
    let fee := (1 - (β : ℝ)) * (μ.expect (present M β new hβ) - μ.expect (present M β old hβ))
    let gap := μ.expect (fun i ↦ shortfall M β new (present M β new hβ) i (π i))
    0 ≤ gap ∧ ∃ v, Balances Q μ saving v ∧ ∀ n : ℕ,
      μ.expect (fun i ↦ cash Q saving fee id n i 0) = -(n * gap) ∧
      |√(μ.expect fun i ↦ cash Q saving fee (fun z ↦ z ^ 2) n i (n * gap)) -
        √(n * innovation Q μ v)| ≤ R / (1 - k) := by
  intro Q saving fee gap
  have he : fee = μ.expect saving + gap := stationary_split M β hβ old new π μ hμ ho
  have hg : 0 ≤ gap := μ.expect_nonneg _ fun i ↦
    sub_nonneg.mpr (score_le_bellman (net M new) β _ i (ha i))
  obtain ⟨v, hv, hb⟩ := balance_exists Q μ saving hμ hk hlt mix hr
  refine ⟨hg, v, hv, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [cash_mean Q μ saving hμ, he]
    ring
  · have eq (i) : cash Q saving fee (fun z ↦ z ^ 2) n i (n * gap) =
        riskMoment Q μ saving n i 0 := by
      simpa only [zero_add] using cash_center Q μ saving fee gap he n i 0
    simp_rw [eq]
    obtain ⟨o, _⟩ := μ.exists_pmf_pos
    exact FinDist.reward_rms_error hμ (c := fun i ↦ saving i - μ.expect saving) (v := v)
      (fun i hi ↦ by linarith [hv i hi]) ((abs_nonneg _).trans (hb o o))
      (fun i j _ _ ↦ hb j i) (riskMoment Q μ saving)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) n

end

end MathEconLibExamples.Recovery
