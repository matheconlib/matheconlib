/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.RewardVariance
import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Ring

/-!
# Covariance rates for transition costs

Observe the chain on successive pairs. A potential v for expected row rewards
lifts to r(i,j) + v(j). The next innovation therefore includes the realized
transition shock. Polarization keeps both costs on the same trajectory.
-/

namespace MathEconLib.Probability.FinDist

open Filter Topology

variable {α : Type*} [Fintype α] {μ : FinDist α} {P : α → FinDist α}
  {r s : α → α → ℝ} {v w : α → ℝ}

@[expose] public noncomputable section

/-- Conditional product of two cumulative rewards, with initial balances x,y. -/
def edgeProduct (P : α → FinDist α) (r s : α → α → ℝ) : ℕ → α → ℝ → ℝ → ℝ
  | 0, _, x, y => x * y
  | n + 1, i, x, y => (P i).expect fun j ↦ edgeProduct P r s n j (x + r i j) (y + s i j)

/-- Stationary second moment rate for centered transition rewards. -/
theorem edge_variance_rate (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → (P i).expect (r i + v) = v i) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ edgeProduct P r r n i 0 0) / n) atTop
      (𝓝 (μ.expect fun i ↦ (P i).expect fun j ↦ (r i j + v j - v i) ^ 2)) := by
  classical
  let L := fun i ↦ (P i).map (Prod.mk i)
  let d := finMixture μ L
  let K := fun e : α × α ↦ L e.2
  let u := fun e : α × α ↦ r e.1 e.2 + v e.2
  have marginal (f : α → ℝ) : d.expect (fun e ↦ f e.2) = μ.expect f := by
    unfold d L
    simp only [expect_finMixture, expect_map, Function.comp_def]
    exact (expect_finMixture μ P f).symm.trans (by rw [hμ])
  have hd : finMixture d K = d := by
    apply FinDist.ext
    intro e
    exact marginal (fun i ↦ (L i).pmf e)
  have pos (e : α × α) (he : 0 < d.pmf e) : 0 < μ.pmf e.2 := by
    have h := marginal (fun i ↦ if i = e.2 then (1 : ℝ) else 0)
    simp only [expect_eq_sum, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [← h]
    exact lt_of_lt_of_le (by simpa using he : 0 < if e.2 = e.2 then d.pmf e else 0)
      (Finset.single_le_sum (f := fun a ↦ if a.2 = e.2 then d.pmf a else 0)
        (fun a _ ↦ by split <;> [exact d.nonneg a; exact le_rfl]) (Finset.mem_univ e))
  have hu (e : α × α) (he : 0 < d.pmf e) : (K e).expect u = v e.2 := by
    unfold K L
    rw [expect_map]
    exact hv _ (pos e he)
  let F : ℕ → α × α → ℝ → ℝ := Nat.rec (fun _ z ↦ z ^ 2)
    (fun _ f e z ↦ (K e).expect fun a ↦ f a (z + r e.1 e.2))
  have hf (n : ℕ) (i : α) (z : ℝ) :
      (L i).expect (fun e ↦ F n e z) = edgeProduct P r r n i z z := by
    induction n generalizing i z with
    | zero => exact (expect_const _ (z ^ 2)).trans (sq z)
    | succ n ih =>
      rw [edgeProduct, show L i = (P i).map (Prod.mk i) from rfl, expect_map]
      exact congrArg (P i).expect (funext fun j ↦ ih j (z + r i j))
  have h := reward_variance_rate hd (c := fun e ↦ r e.1 e.2) (v := u)
    (fun e he ↦ by rw [hu e he]; unfold u; ring) F (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have rate : d.expect (fun e ↦ (K e).expect fun a ↦ (u a - (K e).expect u) ^ 2) =
      μ.expect (fun i ↦ (P i).expect fun j ↦ (r i j + v j - v i) ^ 2) := by
    refine Eq.trans ?_ (marginal (fun i ↦ (P i).expect fun j ↦ (r i j + v j - v i) ^ 2))
    rw [expect_eq_sum_support, expect_eq_sum_support]
    apply Finset.sum_congr rfl
    intro e he
    rw [hu e (Finset.mem_filter.mp he).2]
    unfold K L
    rw [expect_map]
    rfl
  rw [rate] at h
  simp only [show d = finMixture μ L from rfl, expect_finMixture, hf] at h
  exact h

/-- Cross moment per period converges to the stationary product of compensated
edge increments. Each row equation centers its stream under stationarity. -/
theorem edge_covariance_rate (hμ : finMixture μ P = μ)
    (hv : ∀ i, 0 < μ.pmf i → (P i).expect (r i + v) = v i)
    (hw : ∀ i, 0 < μ.pmf i → (P i).expect (s i + w) = w i) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ edgeProduct P r s n i 0 0) / n) atTop
      (𝓝 (μ.expect fun i ↦ (P i).expect fun j ↦
        (r i j + v j - v i) * (s i j + w j - w i))) := by
  have hp (i : α) (hi : 0 < μ.pmf i) :
      (P i).expect ((r + s) i + (v + w)) = (v + w) i := by
    rw [Pi.add_apply, add_add_add_comm, expect_add, hv i hi, hw i hi, Pi.add_apply]
  have hm (i : α) (hi : 0 < μ.pmf i) :
      (P i).expect ((r - s) i + (v - w)) = (v - w) i := by
    rw [Pi.sub_apply, sub_add_sub_comm,
      show r i + v - (s i + w) = (fun j ↦ (r i + v) j - (s i + w) j) from rfl,
      expect_sub, hv i hi, hw i hi, Pi.sub_apply]
  have h := ((edge_variance_rate hμ hp).sub (edge_variance_rate hμ hm)).div_const 4
  have pol (n : ℕ) (i : α) (x y : ℝ) :
      edgeProduct P (r + s) (r + s) n i (x + y) (x + y) -
      edgeProduct P (r - s) (r - s) n i (x - y) (x - y) =
      4 * edgeProduct P r s n i x y := by
    induction n generalizing i x y with
    | zero => simp only [edgeProduct]; ring
    | succ n ih =>
      rw [edgeProduct, edgeProduct, edgeProduct, ← expect_sub, ← smul_eq_mul, ← expect_smul]
      apply congrArg (P i).expect
      funext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_add_add_comm x y, sub_add_sub_comm x y]
      exact ih j _ _
  have limit : (μ.expect (fun i ↦ (P i).expect fun j ↦
          ((r + s) i j + (v + w) j - (v + w) i) ^ 2) -
      μ.expect (fun i ↦ (P i).expect fun j ↦
          ((r - s) i j + (v - w) j - (v - w) i) ^ 2)) / 4 =
      μ.expect (fun i ↦ (P i).expect fun j ↦
        (r i j + v j - v i) * (s i j + w j - w i)) := by
    simp only [expect_eq_sum, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_eq_mul_inv, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub, mul_assoc, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply congrArg (μ.pmf i * ·)
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [limit] at h
  apply h.congr'
  filter_upwards with n
  rw [← sub_div, ← expect_sub]
  have eq : (fun i ↦ edgeProduct P (r + s) (r + s) n i 0 0 -
      edgeProduct P (r - s) (r - s) n i 0 0) =
      (4 : ℝ) • (fun i ↦ edgeProduct P r s n i 0 0) := by
    funext i
    simpa using pol n i 0 0
  rw [eq, expect_smul, smul_eq_mul]
  ring

/-- State rewards recover the innovation of the original state potential. -/
theorem edge_state_innovation {c : α → ℝ} {i : α}
    (h : c i + ((P i).expect v - v i) = 0) :
    (P i).expect ((fun _ ↦ c i) + v) = v i ∧
    ∀ j, c i + v j - v i = v j - (P i).expect v := by
  rw [expect_add, expect_const]
  exact ⟨by linarith, fun j ↦ by linarith⟩

/-- Specializing to departure-state rewards gives the rate of #1315 with
its original conditional moment interface and support restriction. -/
theorem edge_variance_rate_state (hμ : finMixture μ P = μ) {c : α → ℝ}
    (hv : ∀ i, 0 < μ.pmf i → c i + ((P i).expect v - v i) = 0)
    (F : ℕ → α → ℝ → ℝ) (h0 : ∀ i z, F 0 i z = z ^ 2)
    (hs : ∀ n i z, F (n + 1) i z = (P i).expect fun j ↦ F n j (z + c i)) :
    Tendsto (fun n : ℕ ↦ μ.expect (fun i ↦ F n i 0) / n) atTop
      (𝓝 (μ.expect fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2)) := by
  let f := fun i (_ : α) ↦ c i
  have eq (n : ℕ) (i : α) (z : ℝ) : edgeProduct P f f n i z z = F n i z := by
    induction n generalizing i z with
    | zero => rw [edgeProduct, h0, sq]
    | succ n ih => rw [edgeProduct, hs]; exact congrArg (P i).expect (funext fun j ↦ ih j _)
  have h := edge_variance_rate hμ (r := f) (v := v)
    (fun i hi ↦ (edge_state_innovation (hv i hi)).1)
  simp only [eq] at h
  suffices μ.expect (fun i ↦ (P i).expect fun j ↦ (f i j + v j - v i) ^ 2) =
      μ.expect (fun i ↦ (P i).expect fun j ↦ (v j - (P i).expect v) ^ 2) by
    rwa [this] at h
  rw [expect_eq_sum_support, expect_eq_sum_support]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [f, (edge_state_innovation (hv i (Finset.mem_filter.mp hi).2)).2]

end

end MathEconLib.Probability.FinDist
