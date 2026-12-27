/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.RecoveryControl
public import MathEconLibExamples.Process.RecoveryRisk
import Mathlib.Tactic.Linarith

/-!
# When can a report change the value of a plant?

Follow an old optimal rule, even if the better report would change the
law of motion. The exact gain from a starting state is positive iff this
old chain can reach a state where the transferred decision is strictly
suboptimal at the new continuation value. Initial states count as reachable.
No mixing or irreducibility is required for this test.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Probability NNReal

noncomputable section

variable {X : Type*} [Fintype X]

/-- A path of positive-probability transitions, including a zero-length path. -/
def Reaches (P : X → FinDist X) : X → X → Prop :=
  Relation.ReflTransGen (fun i j ↦ 0 < (P i).pmf j)

/-- Strict positivity for any discounted nonnegative reward recursion. -/
theorem positive_iff_reaches {P : X → FinDist X} {v r : X → ℝ} {t : ℝ}
    (ht : 0 < t) (hlt : t < 1) (hv : ∀ i, 0 ≤ v i) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, v i = r i + t * (P i).expect v) (i : X) :
    0 < v i ↔ ∃ j, Reaches P i j ∧ 0 < r j := by
  classical
  constructor
  · intro hi
    by_contra hn
    let S := Finset.univ.filter (Reaches P i)
    have hmem (j : X) : j ∈ S ↔ Reaches P i j := by simp [S]
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S v
      ⟨i, (hmem i).mpr Relation.ReflTransGen.refl⟩
    have hp := hi.trans_le (hmax i ((hmem i).mpr Relation.ReflTransGen.refl))
    have hz : r m ≤ 0 := le_of_not_gt fun e ↦ hn ⟨m, (hmem m).mp hm, e⟩
    have he := (P m).expect_mono_of_support v (fun _ ↦ v m) (fun j hj ↦
      hmax j ((hmem j).mpr (Relation.ReflTransGen.tail ((hmem m).mp hm)
        (Finset.mem_filter.mp hj).2)))
    rw [FinDist.expect_const] at he
    linarith only [h m, hz, mul_le_mul_of_nonneg_left he ht.le, mul_lt_mul_of_pos_right hlt hp]
  · rintro ⟨j, hij, hj⟩
    have hp : 0 < v j :=
      (hj.trans_le (le_add_of_nonneg_right
        (mul_nonneg ht.le ((P j).expect_nonneg v hv)))).trans_eq (h j).symm
    clear hj
    unfold Reaches at hij
    induction hij with
    | refl => exact hp
    | @tail a b _ hab ih =>
      apply ih
      have he : 0 < (P a).expect v := by
        rw [FinDist.expect_eq_sum]
        exact (mul_pos hab hp).trans_le (Finset.single_le_sum
          (f := fun j ↦ (P a).pmf j • v j)
          (fun j _ ↦ mul_nonneg ((P a).nonneg j) (hv j)) (Finset.mem_univ b))
      rw [h a]
      exact add_pos_of_nonneg_of_pos (hr a) (mul_pos ht he)

variable {I S J R K U V : Type*} [Fintype I] [Fintype S] [Fintype U] [Fintype V]
  [Finite J] [Finite R] [Finite K] (D : X → Routing I S J R K U V X)
  (β : ℝ≥0) (hβ : β < 1)

/-- The old optimal chain, evaluated without the improved signal. -/
def incumbent (i : X) : FinDist X :=
  let L := fun j ↦ (D j).before
  (D i).before.row (dispatch L β (worth L β hβ) i)

/-- Value of the improved report at each initial state. -/
def premium (i : X) : ℝ :=
  worth (fun j ↦ (D j).after) β hβ i - worth (fun j ↦ (D j).before) β hβ i

/-- Opportunity cost of the old dispatch, at the new continuation values. -/
def regret (i : X) : ℝ :=
  let L := fun j ↦ (D j).before
  let w := worth (fun j ↦ (D j).after) β hβ
  w i - (D i).after.returnOf β w ((D i).simulate (dispatch L β (worth L β hβ) i))

theorem regret_nonneg (i : X) : 0 ≤ regret D β hβ i := by
  let L := fun j ↦ (D j).after
  apply sub_nonneg.mpr
  exact (return_le_update L β (worth L β hβ) i _).trans (congrFun (worth_fixed L β hβ) i).le

/-- The entire gain is the discounted sum of local opportunity costs
along the original transition law. -/
theorem premium_recursion (i : X) :
    premium D β hβ i = regret D β hβ i +
      (β : ℝ) * (incumbent D β hβ i).expect (premium D β hβ) := by
  let L := fun j ↦ (D j).before
  let v := worth L β hβ
  let w := worth (fun j ↦ (D j).after) β hβ
  let x := dispatch L β v i
  have he : (D i).before.returnOf β v x = v i := congrFun (worth_fixed L β hβ) i
  change w i - v i = w i - (D i).after.returnOf β w ((D i).simulate x) +
    (β : ℝ) * ((D i).before.row x).expect (fun j ↦ w j - v j)
  rw [(D i).simulate_return β w x, FinDist.expect_sub]
  unfold Menu.returnOf at he ⊢
  linarith

/-- No gain is possible from changes confined to unreachable states. -/
theorem premium_positive (hb : 0 < β) (i : X) :
    0 < premium D β hβ i ↔
      ∃ j, Reaches (incumbent D β hβ) i j ∧ 0 < regret D β hβ j :=
  positive_iff_reaches (t := (β : ℝ)) hb hβ
    (fun j ↦ sub_nonneg.mpr (controlled_refinement β D hβ j))
    (regret_nonneg D β hβ) (premium_recursion D β hβ) i

/-- Annualized value is exactly mean regret under an invariant old law. -/
theorem invariant_premium (μ : FinDist X)
    (hμ : FinDist.finMixture μ (incumbent D β hβ) = μ) :
    (1 - (β : ℝ)) * μ.expect (premium D β hβ) = μ.expect (regret D β hβ) := by
  have h : premium D β hβ = regret D β hβ +
      (β : ℝ) • (fun i ↦ (incumbent D β hβ i).expect (premium D β hβ)) :=
    funext (premium_recursion D β hβ)
  have he := congrArg (fun f ↦ μ.expect f) h
  rw [FinDist.expect_add, FinDist.expect_smul, ← FinDist.expect_finMixture, hμ,
    smul_eq_mul] at he
  linarith

open Filter Topology

/-- At the annualized premium, cumulative opportunity costs less the fee
have zero mean and an intrinsic limiting variance per period. These are
Bellman opportunity costs, not realized cash payments. -/
theorem regret_risk (μ : FinDist X) (hμ : FinDist.finMixture μ (incumbent D β hβ) = μ)
    {k : ℝ} (hk : 0 ≤ k) (hlt : k < 1)
    (mix : ∀ i j, i ≠ j → MathEconLib.DynamicProgramming.StochasticBellman.tv
      (incumbent D β hβ i) (incumbent D β hβ j) ≤ k) :
    let P := incumbent D β hβ
    let r := regret D β hβ
    let fee := (1 - (β : ℝ)) * μ.expect (premium D β hβ)
    (∀ n, μ.expect (fun i ↦ cash P r fee id n i 0) = 0) ∧
      ∃ v, Balances P μ r v ∧ Tendsto
        (fun n : ℕ ↦ μ.expect (fun i ↦ cash P r fee (fun z ↦ z ^ 2) n i 0) / n)
        atTop (𝓝 (innovation P μ v)) := by
  intro P r fee
  have he : fee = μ.expect r := invariant_premium D β hβ μ hμ
  constructor
  · intro n
    rw [cash_mean P μ r hμ, he, sub_self, mul_zero]
  · obtain ⟨o, _⟩ := μ.exists_pmf_pos
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ r ⟨o, Finset.mem_univ o⟩
    have hr (i j) : r i - r j ≤ r m :=
      (sub_le_self _ (regret_nonneg D β hβ j)).trans (hm i (Finset.mem_univ i))
    obtain ⟨v, hv, _⟩ := balance_exists P μ r hμ hk hlt mix hr
    refine ⟨v, hv, ?_⟩
    have hc (n i) : cash P r fee (fun z ↦ z ^ 2) n i 0 = riskMoment P μ r n i 0 := by
      simpa only [mul_zero, add_zero] using cash_center P μ r fee 0 (by rw [he, add_zero]) n i 0
    simp_rw [hc]
    exact risk_rate P μ r hμ hv

end

end MathEconLibExamples.Recovery
