/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Interaction
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of an independent logit quantal response equilibrium

The inputs are bounds on differences of pure-action profits, one for each
ordered pair of firms. A positive vector of weights certifies uniqueness.
Existence follows by minimizing the weighted response residual on the compact
product of probability simplices.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing

theorem compact_simplex (B : Type*) [Fintype B] : IsCompact {p : B → ℝ | Simplex p} := by
  refine (isCompact_Icc (a := (0 : B → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · simp only [Simplex, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro p hp
    exact ⟨hp.1, fun a ↦ (Finset.single_le_sum (f := p)
      (fun b _ ↦ hp.1 b) (Finset.mem_univ a)).trans hp.2.le⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Payoff from i choosing a given action against a draw of the profile.
For a simultaneous game use the payoff at the profile with i's draw replaced. -/
abbrev Payoff (A : I → Type*) := ∀ i, A i → (∀ k, A k) → ℝ

/-- Turn ordinary pure-profile profits into a deviation payoff table. -/
def deviations (π : I → (∀ k, A k) → ℝ) : Payoff A :=
  fun i a x ↦ π i (Function.update x i a)

/-- Independent expected-profit logit responses, evaluated simultaneously. -/
def reply (U : Payoff A) (τ : I → ℝ) (p : Profile A) : Profile A :=
  fun i ↦ response (τ i) (fun a ↦ mean p (U i a))

theorem reply_simplex (U : Payoff A) (τ : I → ℝ) (p : Profile A) (i : I) :
    Simplex (reply U τ p i) := response_simplex _ _

theorem continuous_reply (U : Payoff A) (τ : I → ℝ) : Continuous (reply U τ) := by
  refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
  have h (b : A i) : Continuous (fun p : Profile A ↦ Real.exp (mean p (U i b) / τ i)) := by
    apply Real.continuous_exp.comp
    unfold mean
    fun_prop
  exact (h a).div (continuous_finsetSum _ fun b _ ↦ h b)
    fun p ↦ (denominator_pos (τ i) (fun b ↦ mean p (U i b))).ne'

/-- A pure payoff certificate for the effect of a change of opponents' play. -/
theorem reply_bound {U : Payoff A} {τ : I → ℝ} {C : I → I → ℝ}
    (ht : ∀ i, 0 < τ i) (hC : ∀ i a b, BoundedDiff (fun x ↦ U i a x - U i b x) (C i))
    {p q : Profile A} (hp : ∀ i, Simplex (p i)) (hq : ∀ i, Simplex (q i)) (i : I) :
    2 * τ i * gap (reply U τ p i) (reply U τ q i) ≤ ∑ j, C i j / 2 * gap (p j) (q j) := by
  apply response_bound (ht i)
  intro a b
  rw [← mean_sub, ← mean_sub]
  exact mean_bound hp hq (hC i a b)

variable [Nonempty I]

/-- Maximum of twice the total variation distances divided by the given weights. -/
def radius (w : I → ℝ) (p q : Profile A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ gap (p i) (q i) / w i

omit [DecidableEq I] [∀ i, Nonempty (A i)] in
theorem radius_pos {w : I → ℝ} (hw : ∀ i, 0 < w i) {p q : Profile A} (hne : p ≠ q) :
    0 < radius w p q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hi' := lt_of_le_of_ne (gap_nonneg (p i) (q i)) (Ne.symm (mt gap_eq_zero.mp hi))
  exact lt_of_lt_of_le (div_pos hi' (hw i))
    (Finset.le_sup' (fun j ↦ gap (p j) (q j) / w j) (Finset.mem_univ i))

/-- Positively weighted row bounds on pure interactions force strict shrinkage. -/
theorem reply_strict {U : Payoff A} {τ w : I → ℝ} {C : I → I → ℝ}
    (ht : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i) (hc : ∀ i j, 0 ≤ C i j)
    (hC : ∀ i a b, BoundedDiff (fun x ↦ U i a x - U i b x) (C i))
    (hsmall : ∀ i, ∑ j, C i j * w j < 4 * τ i * w i)
    {p q : Profile A} (hp : ∀ i, Simplex (p i)) (hq : ∀ i, Simplex (q i)) (hne : p ≠ q) :
    radius w (reply U τ p) (reply U τ q) < radius w p q := by
  have hr := radius_pos hw hne
  have hb (j : I) : gap (p j) (q j) ≤ radius w p q * w j :=
    (div_le_iff₀ (hw j)).mp (Finset.le_sup' (fun k ↦ gap (p k) (q k) / w k)
      (Finset.mem_univ j))
  apply (Finset.sup'_lt_iff _).mpr
  intro i _
  apply (div_lt_iff₀ (hw i)).mpr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * τ i from mul_nonneg (by norm_num) (ht i).le)
  calc
    _ ≤ ∑ j, C i j / 2 * gap (p j) (q j) := reply_bound ht hC hp hq i
    _ ≤ (∑ j, C i j * w j) * (radius w p q / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (hb j) (div_nonneg (hc i j) (by norm_num))).trans_eq ?_
      ring
    _ < 4 * τ i * w i * (radius w p q / 2) :=
      mul_lt_mul_of_pos_right (hsmall i) (half_pos hr)
    _ = _ := by ring

omit [DecidableEq I] [∀ i, Nonempty (A i)] in
/-- A continuous strict decrease of the distance between distinct profiles
yields a unique fixed point, by minimization of the response residual. -/
theorem unique_of_radius_decrease (F : Profile A → Profile A) (w : I → ℝ)
    (hF : Continuous F) (hs : ∀ p i, Simplex (F p i))
    (hd : ∀ p q, (∀ i, Simplex (p i)) → (∀ i, Simplex (q i)) → p ≠ q →
      radius w (F p) (F q) < radius w p q) :
    ∃! p, F p = p := by
  have hc : IsCompact {p : Profile A | ∀ i, Simplex (p i)} :=
    isCompact_pi_infinite (s := fun i ↦ {v : A i → ℝ | Simplex v})
      (fun i ↦ compact_simplex (A i))
  have hr : Continuous (fun p ↦ radius w p (F p)) := by
    apply Continuous.finset_sup'_apply
      (f := fun i (p : Profile A) ↦ gap (p i) (F p i) / w i)
    intro i _
    unfold gap
    fun_prop
  obtain ⟨p, hp, hm⟩ := hc.exists_isMinOn ⟨F 0, hs 0⟩ hr.continuousOn
  have hfix : F p = p := by
    by_contra he
    exact (not_lt_of_ge (hm (show F p ∈ {r : Profile A | ∀ i, Simplex (r i)} from hs p)))
      (hd p (F p) hp (hs p) (Ne.symm he))
  refine ⟨p, hfix, ?_⟩
  intro q hq
  by_contra hne
  have h := hd q p (by rw [← hq]; exact hs q) hp hne
  rw [hq, hfix] at h
  exact lt_irrefl _ h

/-- If inter-firm profit differences are weak enough relative to each firm's
noise, there exists exactly one independent logit equilibrium distribution. -/
theorem existsUnique_reply {U : Payoff A} {τ w : I → ℝ} {C : I → I → ℝ}
    (ht : ∀ i, 0 < τ i) (hw : ∀ i, 0 < w i) (hc : ∀ i j, 0 ≤ C i j)
    (hC : ∀ i a b, BoundedDiff (fun x ↦ U i a x - U i b x) (C i))
    (hsmall : ∀ i, ∑ j, C i j * w j < 4 * τ i * w i) :
    ∃! p, reply U τ p = p :=
  unique_of_radius_decrease _ w (continuous_reply U τ) (reply_simplex U τ)
    fun _ _ hp hq he ↦ reply_strict ht hw hc hC hsmall hp hq he

end MathEconLib.Examples.Econometrics.QuantalPricing
