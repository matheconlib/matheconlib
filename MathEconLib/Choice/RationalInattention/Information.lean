/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Choice.RationalInattention.Gibbs

/-!
# The information decomposition on the support of a finite prior

The marginal dominates each positive-prior row. The chain rule then splits the expected
KL cost relative to arbitrary dominating weights into information and a marginal divergence.
With the policy's own marginal the latter term vanishes.
-/

@[expose] public section

noncomputable section
open MathEconLib.Probability
namespace MathEconLib.Choice.RI

variable {Ω J : Type*} [Fintype Ω] [Fintype J]
variable (μ : FinDist Ω)

/-- Expectations agree when the integrands agree on positive-prior states. -/
theorem expect_congr_mass {f g : Ω → ℝ} (h : ∀ ω, 0 < μ.pmf ω → f ω = g ω) :
    μ.expect f = μ.expect g := by
  apply Finset.sum_congr rfl
  intro ω _
  rcases (μ.nonneg ω).eq_or_lt with he | hp
  · simp only [← he, zero_smul]
  · rw [h ω hp]

/-- It suffices to check the sign on positive-prior states. -/
theorem expect_nonneg_mass (f : Ω → ℝ) (h : ∀ ω, 0 < μ.pmf ω → 0 ≤ f ω) :
    0 ≤ μ.expect f := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  apply Finset.sum_nonneg
  intro ω _
  rcases (μ.nonneg ω).eq_or_lt with he | hp
  · rw [← he, zero_mul]
  · exact mul_nonneg hp.le (h ω hp)

/-- A nonnegative integrand has zero expectation exactly when it vanishes on the support. -/
theorem expect_zero_mass (f : Ω → ℝ) (h : ∀ ω, 0 < μ.pmf ω → 0 ≤ f ω) :
    μ.expect f = 0 ↔ ∀ ω, 0 < μ.pmf ω → f ω = 0 := by
  constructor
  · intro hz
    simp only [FinDist.expect_eq_sum, smul_eq_mul] at hz
    have hn : ∀ ω ∈ Finset.univ, 0 ≤ μ.pmf ω * f ω := by
      intro ω _
      rcases (μ.nonneg ω).eq_or_lt with he | hp
      · rw [← he, zero_mul]
      · exact mul_nonneg hp.le (h ω hp)
    intro ω hp
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz ω
      (Finset.mem_univ ω))).resolve_left hp.ne'
  · intro he
    exact (expect_congr_mass μ (g := fun _ ↦ 0) he).trans (μ.expect_const 0)

/-- The action marginal dominates every conditional rule at a positive-prior state. -/
theorem dom_marginal (p : Ω → FinDist J) (ω : Ω) (hw : 0 < μ.pmf ω) :
    Dominated (p ω) (μ.finMixture p) := by
  intro j hj
  rw [FinDist.finMixture_pmf]
  exact lt_of_lt_of_le (mul_pos hw hj)
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (μ.nonneg i) ((p i).nonneg j))
      (Finset.mem_univ ω))

/-- Mutual information has nonnegative cost. -/
theorem information_nonneg (p : Ω → FinDist J) : 0 ≤ information μ p :=
  expect_nonneg_mass μ _ fun ω hw ↦ kl_nonneg_of_dom _ _ (dom_marginal μ p ω hw)

/-- Information is free exactly when the conditional policy is constant on the prior support. -/
theorem information_zero (p : Ω → FinDist J) :
    information μ p = 0 ↔ ∀ ω, 0 < μ.pmf ω → p ω = μ.finMixture p := by
  rw [information, expect_zero_mass μ _ (fun ω hw ↦
    kl_nonneg_of_dom _ _ (dom_marginal μ p ω hw))]
  exact forall_congr' fun ω ↦ forall_congr' fun hw ↦
    kl_zero_iff_of_dom _ _ (dom_marginal μ p ω hw)

private theorem kl_sub (r m n : FinDist J) :
    kl r m - kl r n = r.expect (fun j ↦ Real.log (n.pmf j) - Real.log (m.pmf j)) := by
  simp only [kl, ← Finset.sum_sub_distrib, FinDist.expect_eq_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The reference law only needs to dominate the marginal. -/
theorem chain_rule (p : Ω → FinDist J) (m : FinDist J)
    (_hd : Dominated (μ.finMixture p) m) :
    (μ.expect fun ω ↦ kl (p ω) m) - information μ p = kl (μ.finMixture p) m := by
  rw [information, ← FinDist.expect_sub]
  simp_rw [kl_sub]
  rw [← FinDist.expect_finMixture]
  rfl

/-- Two KL terms keep track of both a candidate default and a candidate policy. -/
theorem decomposition (u : Ω → J → ℝ) (p : Ω → FinDist J) (m : FinDist J)
    (hd : Dominated (μ.finMixture p) m) :
    criterion μ u m - net μ u p + kl (μ.finMixture p) m =
      μ.expect (fun ω ↦ kl (p ω) (policy m u ω)) := by
  have h : (μ.expect fun ω ↦ Real.log (partition m (u ω)) -
      ((p ω).expect (u ω) - kl (p ω) m)) =
        μ.expect (fun ω ↦ kl (p ω) (policy m u ω)) := by
    apply expect_congr_mass
    intro ω hw
    exact gibbs (p ω) m (u ω) fun j hj ↦ hd j (dom_marginal μ p ω hw j hj)
  rw [FinDist.expect_sub, FinDist.expect_sub] at h
  rw [← h, ← chain_rule μ p m hd, criterion, net]
  ring

/-- At the rule's own marginal, expected divergence is the exact gap to the reduced value. -/
theorem net_gap (u : Ω → J → ℝ) (p : Ω → FinDist J) :
    criterion μ u (μ.finMixture p) - net μ u p =
      μ.expect fun ω ↦ kl (p ω) (policy (μ.finMixture p) u ω) := by
  simpa [show kl (μ.finMixture p) (μ.finMixture p) = 0 by simp [kl]] using
    decomposition μ u p (μ.finMixture p) (fun _ h ↦ h)

/-- Evaluating the reduced objective at a policy's marginal bounds its net payoff. -/
theorem net_le_criterion (u : Ω → J → ℝ) (p : Ω → FinDist J) :
    net μ u p ≤ criterion μ u (μ.finMixture p) := by
  rw [← sub_nonneg, net_gap]
  exact expect_nonneg_mass μ _ fun ω hw ↦
    kl_nonneg_of_dom _ _ (dom_tilt _ _ (u ω) (dom_marginal μ p ω hw))

/-- The bound binds exactly when the rule agrees with its tilt on the prior support. -/
theorem net_eq_iff (u : Ω → J → ℝ) (p : Ω → FinDist J) :
    net μ u p = criterion μ u (μ.finMixture p) ↔
      ∀ ω, 0 < μ.pmf ω → p ω = policy (μ.finMixture p) u ω := by
  rw [eq_comm, ← sub_eq_zero, net_gap,
    expect_zero_mass μ (fun ω ↦ kl (p ω) (policy (μ.finMixture p) u ω)) (fun ω hw ↦
    kl_nonneg_of_dom _ _ (dom_tilt _ _ (u ω) (dom_marginal μ p ω hw)))]
  exact forall_congr' fun ω ↦ forall_congr' fun hw ↦
    kl_zero_iff_of_dom _ _ (dom_tilt _ _ (u ω) (dom_marginal μ p ω hw))

end MathEconLib.Choice.RI
