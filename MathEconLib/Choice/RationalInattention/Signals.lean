/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Information

/-!
# From finite signals to direct choice

Composing an experiment with a state-independent randomized decision kernel cannot increase
information. Each direct policy is itself an experiment with a deterministic decision rule.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω S J : Type*} [Fintype Ω] [Fintype S] [Fintype J]

private theorem log_sum (a b : S → ℝ) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hd : ∀ s, 0 < a s → 0 < b s) :
    (∑ s, a s) * (Real.log (∑ s, a s) - Real.log (∑ s, b s)) ≤
      ∑ s, a s * (Real.log (a s) - Real.log (b s)) := by
  let A := ∑ s, a s
  let B := ∑ s, b s
  have hA : 0 ≤ A := Finset.sum_nonneg fun s _ ↦ ha s
  rcases hA.eq_or_lt with hA | hA
  · have hz : ∀ s, a s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ ha s)).mp hA.symm s (Finset.mem_univ s)
    simp [hz]
  · have hB : 0 < B := by
      obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun s _ ↦ ha s)).mp hA
      exact lt_of_lt_of_le (hd s hs)
        (Finset.single_le_sum (fun t _ ↦ hb t) (Finset.mem_univ s))
    let p : FinDist S := ⟨fun s ↦ a s / A,
      fun s ↦ div_nonneg (ha s) hA.le,
      by rw [← Finset.sum_div]; exact div_self hA.ne'⟩
    let m : FinDist S := ⟨fun s ↦ b s / B,
      fun s ↦ div_nonneg (hb s) hB.le,
      by rw [← Finset.sum_div]; exact div_self hB.ne'⟩
    have hdom : Dominated p m := by
      intro s hs
      change 0 < a s / A at hs
      exact div_pos (hd s ((div_pos_iff_of_pos_right hA).mp hs)) hB
    have hn := mul_nonneg hA.le (kl_nonneg_of_dom p m hdom)
    have ht (s : S) : A * (p.pmf s * (Real.log (p.pmf s) - Real.log (m.pmf s))) =
        a s * (Real.log (a s) - Real.log (b s)) -
          a s * (Real.log A - Real.log B) := by
      change A * (a s / A * (Real.log (a s / A) - Real.log (b s / B))) = _
      rcases (ha s).eq_or_lt with hz | hs
      · rw [← hz]
        simp
      · rw [Real.log_div hs.ne' hA.ne', Real.log_div (hd s hs).ne' hB.ne']
        field_simp
        ring
    unfold kl at hn
    rw [Finset.mul_sum] at hn
    simp_rw [ht] at hn
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hn
    change 0 ≤ (∑ s, a s * (Real.log (a s) - Real.log (b s))) -
      A * (Real.log A - Real.log B) at hn
    exact sub_nonneg.mp hn

private theorem log_product (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : 0 < a → 0 < b) :
    (a * c) * (Real.log (a * c) - Real.log (b * c)) =
      c * (a * (Real.log a - Real.log b)) := by
  rcases ha.eq_or_lt with hz | ha
  · rw [← hz]
    ring
  rcases hc.eq_or_lt with hz | hc
  · rw [← hz]
    ring
  rw [Real.log_mul ha.ne' hc.ne', Real.log_mul (hd ha).ne' hc.ne']
  ring

/-- A common stochastic kernel contracts relative entropy on dominated pairs. -/
theorem kl_finMixture_le (p m : FinDist S) (d : S → FinDist J)
    (hd : Dominated p m) : kl (p.finMixture d) (m.finMixture d) ≤ kl p m := by
  unfold kl
  simp only [FinDist.finMixture_pmf]
  calc
    _ ≤ ∑ j, ∑ s, (p.pmf s * (d s).pmf j) *
        (Real.log (p.pmf s * (d s).pmf j) -
          Real.log (m.pmf s * (d s).pmf j)) := by
      apply Finset.sum_le_sum
      intro j _
      apply log_sum
      · intro s
        exact mul_nonneg (p.nonneg s) ((d s).nonneg j)
      · intro s
        exact mul_nonneg (m.nonneg s) ((d s).nonneg j)
      · intro s hs
        have hp : 0 < p.pmf s := lt_of_not_ge fun hn ↦
          (not_le_of_gt hs) (mul_nonpos_of_nonpos_of_nonneg hn ((d s).nonneg j))
        have hc : 0 < (d s).pmf j :=
          lt_of_not_ge fun hn ↦
            (not_le_of_gt hs) (mul_nonpos_of_nonneg_of_nonpos (p.nonneg s) hn)
        exact mul_pos (hd s hp) hc
    _ = _ := by
      simp_rw [log_product _ _ _ (p.nonneg _) ((d _).nonneg _) (hd _)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, (d s).sum_one, one_mul]

/-- Randomization based solely on the signal cannot increase information about the state. -/
theorem information_data_processing (μ : FinDist Ω) (k : Ω → FinDist S)
    (d : S → FinDist J) :
    information μ (fun ω ↦ (k ω).finMixture d) ≤ information μ k := by
  unfold information
  rw [← FinDist.finMixture_assoc]
  have hn := expect_nonneg_mass μ
    (fun ω ↦ kl (k ω) (μ.finMixture k) -
      kl ((k ω).finMixture d) ((μ.finMixture k).finMixture d))
    (fun ω hw ↦ sub_nonneg.mpr (kl_finMixture_le _ _ d (dom_marginal μ k ω hw)))
  rw [FinDist.expect_sub] at hn
  exact sub_nonneg.mp hn

omit [Fintype Ω] in
/-- Take the recommendation as the signal and follow it with probability one. -/
theorem direct_realization [DecidableEq J] (p : Ω → FinDist J) :
    (fun ω ↦ (p ω).finMixture FinDist.pure) = p := by
  classical
  funext ω
  exact FinDist.finMixture_pure_right (p ω)

/-- Expected payoff from acting on the signal less the mutual information of the signal. -/
def signalNet (μ : FinDist Ω) (u : Ω → J → ℝ)
    (k : Ω → FinDist S) (d : S → FinDist J) : ℝ :=
  (μ.expect fun ω ↦ ((k ω).finMixture d).expect (u ω)) - information μ k

/-- Replacing the experiment by its induced direct rule weakly increases net payoff. -/
theorem signal_net_le_direct (μ : FinDist Ω) (u : Ω → J → ℝ)
    (k : Ω → FinDist S) (d : S → FinDist J) :
    signalNet μ u k d ≤ net μ u (fun ω ↦ (k ω).finMixture d) := by
  exact sub_le_sub_left (information_data_processing μ k d) _

/-- The identity decision rule implements a direct policy at exactly the same cost. -/
theorem direct_signal_net [DecidableEq J] (μ : FinDist Ω) (u : Ω → J → ℝ)
    (p : Ω → FinDist J) : signalNet μ u p FinDist.pure = net μ u p := by
  classical
  simp only [signalNet, FinDist.finMixture_pure_right, net]

/-- A direct optimum weakly dominates every finite experiment followed by a state-independent
randomized decision rule. -/
theorem optimal_dominates_signals (μ : FinDist Ω) (u : Ω → J → ℝ)
    (p : Ω → FinDist J) (hp : Optimal μ u p)
    (k : Ω → FinDist S) (d : S → FinDist J) :
    signalNet μ u k d ≤ net μ u p :=
  (signal_net_le_direct μ u k d).trans (hp _)

end MathEconLib.Choice.RI
