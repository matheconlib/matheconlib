/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellman sensitivity from supplied row couplings

A coupling of two transition rows can account for the cost of moving outcomes
rather than just the mass moved. We require explicit joint finite laws with
the specified marginals and a pointwise continuation difference estimate
against a nonnegative cost. This is a row-wise certificate, not a global
joint uncertainty-budget model or an assertion of a Wasserstein optimizer.
The discounted result needs regularity only of the reference model's value.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Expected transportation cost of an explicitly supplied coupling. -/
def rowTransportCost (J : FinDist (S × S)) (c : S → S → ℝ) : ℝ :=
  J.expect (fun z ↦ c z.1 z.2)

/-- Exact comparison of expectations using the common joint law. -/
theorem expect_sub_eq_joint (p q : FinDist S) (J : FinDist (S × S))
    (hp : J.map Prod.fst = p) (hq : J.map Prod.snd = q) (v : S → ℝ) :
    p.expect v - q.expect v = J.expect (fun z ↦ v z.1 - v z.2) := by
  simp only [← hp, ← hq, FinDist.expect_map, FinDist.expect_sub, Function.comp_def]

/-- A coupling cost bounds the change in expected continuation. -/
theorem abs_expect_sub_le_transport (p q : FinDist S) (J : FinDist (S × S))
    (hp : J.map Prod.fst = p) (hq : J.map Prod.snd = q)
    (v : S → ℝ) (c : S → S → ℝ) (L : ℝ)
    (hv : ∀ x y, |v x - v y| ≤ L * c x y) :
    |p.expect v - q.expect v| ≤ L * rowTransportCost J c := by
  have h₁ := J.expect_mono (fun z ↦ v z.1 - v z.2) (fun z ↦ L * c z.1 z.2)
    (fun z ↦ (le_abs_self _).trans (hv z.1 z.2))
  have h₂ := J.expect_mono (fun z ↦ v z.2 - v z.1) (fun z ↦ L * c z.1 z.2)
    (fun z ↦ by have h := (abs_le.mp (hv z.1 z.2)).1; linarith)
  have he : J.expect (fun z ↦ L * c z.1 z.2) = L * rowTransportCost J c := by
    have heq : (fun z : S × S ↦ L * c z.1 z.2) = L • (fun z ↦ c z.1 z.2) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [heq, FinDist.expect_smul, rowTransportCost, smul_eq_mul]
  rw [he, ← expect_sub_eq_joint p q J hp hq v] at h₁
  rw [he, FinDist.expect_sub] at h₂
  have hf : J.expect (fun z ↦ v z.1) = p.expect v := by
    simp only [← hp, FinDist.expect_map, Function.comp_def]
  have hg : J.expect (fun z ↦ v z.2) = q.expect v := by
    simp only [← hq, FinDist.expect_map, Function.comp_def]
  rw [hf, hg] at h₂
  rw [abs_le]
  exact ⟨by linarith, h₁⟩

/-- For one action, reward error and the discounted row cost bound the score error. -/
theorem score_transport (M N : Model S A) (β : ℝ≥0) (v : S → ℝ)
    (c : S → S → ℝ) {L ε ρ : ℝ} (hL : 0 ≤ L)
    (hv : ∀ x y, |v x - v y| ≤ L * c x y) (s : S) (a : A)
    (J : FinDist (S × S)) (hM : J.map Prod.fst = M.row s a)
    (hN : J.map Prod.snd = N.row s a) (hc : rowTransportCost J c ≤ ε)
    (hr : |M.reward s a - N.reward s a| ≤ ρ) :
    |score M β v s a - score N β v s a| ≤ ρ + (β : ℝ) * L * ε := by
  have h := (abs_expect_sub_le_transport _ _ J hM hN v c L hv).trans
    (mul_le_mul_of_nonneg_left hc hL)
  have ht := mul_le_mul_of_nonneg_left h β.coe_nonneg
  rw [score, score, show M.reward s a + (β : ℝ) * (M.row s a).expect v -
      (N.reward s a + (β : ℝ) * (N.row s a).expect v) =
      (M.reward s a - N.reward s a) +
        (β : ℝ) * ((M.row s a).expect v - (N.row s a).expect v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg β.coe_nonneg]
  calc
    _ ≤ ρ + (β : ℝ) * (L * ε) := add_le_add hr ht
    _ = _ := by ring

/-- With a common feasible menu, optimization preserves a uniform row-coupling
error bound. No common adversarial law across all rows is asserted. -/
theorem bellman_transport (M N : Model S A) (β : ℝ≥0) (v : S → ℝ)
    (c : S → S → ℝ) {L ε ρ : ℝ} (hL : 0 ≤ L)
    (hv : ∀ x y, |v x - v y| ≤ L * c x y)
    (hm : ∀ s, M.menu s = N.menu s) (J : S → A → FinDist (S × S))
    (hM : ∀ s a, a ∈ M.menu s → (J s a).map Prod.fst = M.row s a)
    (hN : ∀ s a, a ∈ M.menu s → (J s a).map Prod.snd = N.row s a)
    (hc : ∀ s a, a ∈ M.menu s → rowTransportCost (J s a) c ≤ ε)
    (hr : ∀ s a, a ∈ M.menu s → |M.reward s a - N.reward s a| ≤ ρ) (s : S) :
    |bellman M β v s - bellman N β v s| ≤ ρ + (β : ℝ) * L * ε := by
  obtain ⟨a, ha, hMa⟩ := attained M β v s
  obtain ⟨b, hb, hNb⟩ := attained N β v s
  have ha' : a ∈ N.menu s := hm s ▸ ha
  have hb' : b ∈ M.menu s := (hm s).symm ▸ hb
  have hNa := score_le_bellman N β v s ha'
  have hMb := score_le_bellman M β v s hb'
  have hsa := abs_le.mp (score_transport M N β v c hL hv s a (J s a)
    (hM s a ha) (hN s a ha) (hc s a ha) (hr s a ha))
  have hsb := abs_le.mp (score_transport M N β v c hL hv s b (J s b)
    (hM s b hb') (hN s b hb') (hc s b hb') (hr s b hb'))
  rw [abs_le]
  exact ⟨by linarith only [hsb.1, hNb, hMb], by linarith only [hsa.2, hMa, hNa]⟩

/-- The sup-norm residual at one reference continuation. -/
theorem norm_bellman_transport (M N : Model S A) (β : ℝ≥0) (v : S → ℝ)
    (c : S → S → ℝ) {L ε ρ : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hv : ∀ x y, |v x - v y| ≤ L * c x y)
    (hm : ∀ s, M.menu s = N.menu s) (J : S → A → FinDist (S × S))
    (hM : ∀ s a, a ∈ M.menu s → (J s a).map Prod.fst = M.row s a)
    (hN : ∀ s a, a ∈ M.menu s → (J s a).map Prod.snd = N.row s a)
    (hc : ∀ s a, a ∈ M.menu s → rowTransportCost (J s a) c ≤ ε)
    (hr : ∀ s a, a ∈ M.menu s → |M.reward s a - N.reward s a| ≤ ρ) :
    ‖bellman M β v - bellman N β v‖ ≤ ρ + (β : ℝ) * L * ε := by
  rw [pi_norm_le_iff_of_nonneg (add_nonneg hρ
    (mul_nonneg (mul_nonneg β.coe_nonneg hL) hε))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact bellman_transport M N β v c hL hv hm J hM hN hc hr s

/-- Discounted value sensitivity. Only the reference model N's continuation
must satisfy the stated cost-Lipschitz bound; no dependence across rows or
regularity of the perturbed model's optimizer is assumed. -/
theorem fixed_transport (M N : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (c : S → S → ℝ) {L ε ρ : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hv : ∀ x y, |valueFunction N β hβ x - valueFunction N β hβ y| ≤ L * c x y)
    (hm : ∀ s, M.menu s = N.menu s) (J : S → A → FinDist (S × S))
    (hM : ∀ s a, a ∈ M.menu s → (J s a).map Prod.fst = M.row s a)
    (hN : ∀ s a, a ∈ M.menu s → (J s a).map Prod.snd = N.row s a)
    (hc : ∀ s a, a ∈ M.menu s → rowTransportCost (J s a) c ≤ ε)
    (hr : ∀ s a, a ∈ M.menu s → |M.reward s a - N.reward s a| ≤ ρ) :
    ‖valueFunction N β hβ - valueFunction M β hβ‖ ≤
      (ρ + (β : ℝ) * L * ε) / (1 - (β : ℝ)) := by
  have he := norm_bellman_transport M N β (valueFunction N β hβ) c hL hε hρ hv
    hm J hM hN hc hr
  rw [fixed N β hβ] at he
  have hres : ‖valueFunction N β hβ - valueFunction M β hβ‖ ≤
      ‖valueFunction N β hβ - bellman M β (valueFunction N β hβ)‖ /
        (1 - (β : ℝ)) := by
    simpa only [dist_eq_norm, valueFunction] using
      (contracts M β hβ).dist_fixedPoint_le (valueFunction N β hβ)
  rw [norm_sub_rev (valueFunction N β hβ) (bellman M β (valueFunction N β hβ))] at hres
  exact hres.trans (div_le_div_of_nonneg_right he
    (sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hβ.le)))

/-- Finite-horizon composition with an explicit scalar error ledger. At each
step only the reference model's continuation must satisfy the cost bound. -/
theorem horizon_transport (M N : Model S A) (β : ℝ≥0) (hβ : β < 1)
    (v w : S → ℝ) (c : S → S → ℝ) {L ε ρ : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hv : ∀ n : ℕ, ∀ x y,
      |((bellman N β)^[n] w) x - ((bellman N β)^[n] w) y| ≤ L * c x y)
    (hm : ∀ s, M.menu s = N.menu s) (J : S → A → FinDist (S × S))
    (hM : ∀ s a, a ∈ M.menu s → (J s a).map Prod.fst = M.row s a)
    (hN : ∀ s a, a ∈ M.menu s → (J s a).map Prod.snd = N.row s a)
    (hc : ∀ s a, a ∈ M.menu s → rowTransportCost (J s a) c ≤ ε)
    (hr : ∀ s a, a ∈ M.menu s → |M.reward s a - N.reward s a| ≤ ρ)
    (E : ℕ → ℝ) (hinit : ‖v - w‖ ≤ E 0)
    (hrec : ∀ n, (β : ℝ) * E n + (ρ + (β : ℝ) * L * ε) ≤ E (n+1)) :
    ∀ n, ‖(bellman M β)^[n] v - (bellman N β)^[n] w‖ ≤ E n := by
  intro n
  induction n with
  | zero => simpa only [Function.iterate_zero_apply] using hinit
  | succ n ih =>
      let x := (bellman M β)^[n] v
      let y := (bellman N β)^[n] w
      have hcon := (contracts M β hβ).2.dist_le_mul x y
      rw [dist_eq_norm, dist_eq_norm] at hcon
      have hrow := norm_bellman_transport M N β y c hL hε hρ (hv n) hm J hM hN hc hr
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change ‖bellman M β x - bellman N β y‖ ≤ E (n+1)
      calc
        _ ≤ ‖bellman M β x - bellman M β y‖ +
            ‖bellman M β y - bellman N β y‖ := by
          simpa only [dist_eq_norm] using
            dist_triangle (bellman M β x) (bellman M β y) (bellman N β y)
        _ ≤ (β : ℝ) * E n + (ρ + (β : ℝ) * L * ε) :=
          add_le_add (hcon.trans (mul_le_mul_of_nonneg_left ih β.coe_nonneg)) hrow
        _ ≤ _ := hrec n

end MathEconLib.DynamicProgramming.StochasticBellman
