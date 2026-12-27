/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Poisson conditioning from a common transition component

A lower bound on each transition mass gives a sharp inverse bound modulo
constants. The same estimate makes the anchored Poisson operator injective
and hence surjective. No stationary distribution needs to be computed.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] {P : α → FinDist α} {ν : FinDist α} {p : ℝ}

public section

/-- All rows include the same subprobability p times ν. -/
def Minorizes (P : α → FinDist α) (ν : FinDist α) (p : ℝ) : Prop :=
  ∀ i j, p * ν.pmf j ≤ (P i).pmf j

/-- Compare any two values using the oscillation of the residual.
The maximum and minimum states incur opposite residual errors. -/
theorem Minorizes.oscillation (h : Minorizes P ν p) (hp : 0 < p)
    (f : α → ℝ) {A : ℝ}
    (res : ∀ i j, (f i - (P i).expect f) - (f j - (P j).expect f) ≤ A)
    (i j : α) : p * (f i - f j) ≤ A := by
  classical
  have ne : (Finset.univ : Finset α).Nonempty := ⟨i, Finset.mem_univ _⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ f ne
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ f ne
  have dom (k : α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
      p * ν.expect g ≤ (P k).expect g := by
    simp only [expect_eq_sum, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (h k a) (hg a)
  have hi := dom u (fun a ↦ f u - f a) fun a ↦ sub_nonneg.mpr (hu a (Finset.mem_univ _))
  have lo := dom l (fun a ↦ f a - f l) fun a ↦ sub_nonneg.mpr (hl a (Finset.mem_univ _))
  simp only [expect_sub, expect_const] at hi lo
  refine (mul_le_mul_of_nonneg_left
    (sub_le_sub (hu i (Finset.mem_univ _)) (hl j (Finset.mem_univ _))) hp.le).trans ?_
  linarith only [hi, lo, res u l]

/-- Direct witness for the inverse bound with arbitrary residual offset b. -/
theorem Minorizes.poisson_bound (h : Minorizes P ν p) (hp : 0 < p)
    (f : α → ℝ) (b M : ℝ) (res : ∀ k, |f k - (P k).expect f - b| ≤ M)
    (i j : α) : |f j - f i| ≤ 2 / p * M := by
  have r (a d : α) : (f a - (P a).expect f) - (f d - (P d).expect f) ≤ 2 * M := by
    linarith only [(abs_le.mp (res a)).2, (abs_le.mp (res d)).1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm, ← abs_of_pos hp, ← abs_mul, abs_le]
  constructor
  · linarith only [h.oscillation hp f r i j]
  · exact h.oscillation hp f r j i

/-- Any reward admits a gain and a potential vanishing at the chosen anchor. -/
theorem Minorizes.solve (h : Minorizes P ν p) (hp : 0 < p) (a : α) (r : α → ℝ) :
    ∃ (g : ℝ) (v : α → ℝ), v a = 0 ∧ ∀ i, v i - (P i).expect v = r i - g := by
  let T : (α → ℝ) →ₗ[ℝ] (α → ℝ) := {
    toFun := fun f i ↦ f i - (P i).expect f + f a
    map_add' := by
      intro f g
      funext i
      simp only [Pi.add_apply, expect_add]
      ring
    map_smul' := by
      intro t f
      funext i
      simp only [RingHom.id_apply, expect_smul, Pi.smul_apply, smul_eq_mul]
      ring }
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro f hf
    have e (i : α) : f i - (P i).expect f + f a = 0 :=
      congrFun (LinearMap.mem_ker.mp hf) i
    have same (i : α) : f i = f a := by
      have b := h.poisson_bound hp f (-f a) 0 (by
        intro k
        rw [sub_neg_eq_add, e, abs_zero]) a i
      rw [mul_zero] at b
      exact sub_eq_zero.mp (abs_nonpos_iff.mp b)
    have eq : f = fun _ ↦ f a := funext same
    have z := e a
    rw [show (P a).expect f = f a from
      (congrArg (P a).expect eq).trans (expect_const _ _)] at z
    change f = 0
    funext i
    change f i = 0
    linarith [same i]
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.mp inj) r
  refine ⟨f a, fun i ↦ f i - f a, sub_self _, ?_⟩
  intro i
  rw [expect_sub, expect_const]
  have e : f i - (P i).expect f + f a = r i := congrFun hf i
  linarith only [e]

/-- Stationary centering supplies exactly the transport equation for any
row statistic, including the conditional product of two innovations. -/
theorem Minorizes.stationary_solution (h : Minorizes P ν p) (hp : 0 < p)
    {μ : FinDist α} (stat : finMixture μ P = μ) (a : α) (r : α → ℝ)
    {M : ℝ} (bound : ∀ i, |r i| ≤ M) :
    ∃ v : α → ℝ, (∀ i, v i - (P i).expect v = r i - μ.expect r) ∧
      ∀ i, |v i| ≤ 2 / p * M := by
  obtain ⟨g, v, ha, hv⟩ := h.solve hp a r
  have e := congrArg μ.expect (funext hv)
  rw [expect_sub, ← expect_finMixture, stat, expect_sub, expect_const] at e
  refine ⟨v, fun i ↦ by rw [hv, show μ.expect r = g by linarith], ?_⟩
  intro i
  have b := h.poisson_bound hp v (-g) M (by
    intro j
    rw [hv, sub_neg_eq_add, sub_add_cancel]
    exact bound j) a i
  rwa [ha, sub_zero] at b

/-- Sharpness at every positive refresh weight. Keep the sign unless a
common fair redraw occurs. Its residual has magnitude p and its span is two. -/
theorem minorization_sharp (q : unitInterval) (hq : 0 < (q : ℝ)) :
    ∃ (Q : Bool → FinDist Bool) (f : Bool → ℝ),
      Minorizes Q FinDist.uniform q ∧ (∀ i, |f i - (Q i).expect f| = (q : ℝ)) ∧
      |f true - f false| = 2 / (q : ℝ) * (q : ℝ) := by
  let Q := fun i : Bool ↦ mixture q FinDist.uniform (FinDist.pure i)
  let f := fun i : Bool ↦ if i then (1 : ℝ) else -1
  refine ⟨Q, f, ?_, ?_, ?_⟩
  · intro i j
    unfold Q
    rw [mixture_pmf]
    exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr q.2.2) ((FinDist.pure i).nonneg j))
  · intro i
    have hz : FinDist.uniform.expect f = 0 := by
      norm_num [expect_eq_sum, uniform_pmf, Fintype.sum_bool, f]
    unfold Q
    rw [expect_mixture, hz, expect_pure, smul_zero, zero_add, smul_eq_mul,
      show f i - (1 - (q : ℝ)) * f i = (q : ℝ) * f i by ring,
      abs_mul, abs_of_pos hq]
    cases i <;> norm_num [f]
  · rw [div_mul_cancel₀ _ hq.ne']
    norm_num [f]

end

end MathEconLib.Probability.FinDist
