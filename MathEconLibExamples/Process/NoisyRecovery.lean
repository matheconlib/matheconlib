/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.Recovery
public import MathEconLib.Probability.FinDist.Basic

/-!
# Noisy reports and reliable dispatch

A report must meet every delivery and capacity test in each state that
can emit it. An operator observing a better signal can dispatch the
conditional average of a garbled policy instead of randomizing. This
preserves each state's expected cost and all fixed investment coordinates.
The argument needs divisible activities and linear constraints.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Optimization.FiniteLP MathEconLib.Probability

variable {I S J R U V : Type*} [Fintype I] [Fintype U] [Fintype V]

/-- Mix activity levels using a report distribution. -/
noncomputable def blend (p : FinDist V) (x : V → I → ℝ) (i : I) : ℝ :=
  ∑ v, p.pmf v * x v i

omit [Fintype I] in
/-- Installed capacities chosen before the report are unchanged. -/
theorem blend_fixed (p : FinDist V) (x : V → I → ℝ) (i : I) (b : ℝ)
    (h : ∀ v, x v i = b) : blend p x i = b := by
  unfold blend
  simp_rw [h]
  rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- Every linear input, output or cost row commutes with blending. -/
theorem total_blend (p : FinDist V) (x : V → I → ℝ) (c : I → ℝ) :
    total c (blend p x) = ∑ v, p.pmf v * total c (x v) := by
  simp only [total, dotProduct, blend, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

private theorem average_le (p : FinDist V) {f g : V → ℝ}
    (h : ∀ v, 0 < p.pmf v → f v ≤ g v) :
    (∑ v, p.pmf v * f v) ≤ ∑ v, p.pmf v * g v := by
  apply Finset.sum_le_sum
  intro v _
  rcases (p.nonneg v).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (h v hp) hp.le

/-- Only actions carrying positive probability need to be safe. -/
theorem secures_blend {G : S × J → I → ℝ} {H : R → I → ℝ}
    {d : S × J → ℝ} {b : R → ℝ} (p : FinDist V) (x : V → I → ℝ)
    (h : ∀ v, 0 < p.pmf v → Secures G H d b (x v)) :
    Secures G H d b (blend p x) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun r ↦ ?_⟩
  · have ha := average_le p (f := fun _ ↦ 0) (g := fun v ↦ x v i)
      (fun v hv ↦ (h v hv).1 i)
    simpa only [blend, mul_zero, Finset.sum_const_zero] using ha
  · rw [total_blend]
    have ha := average_le p (f := fun _ ↦ d j) (g := fun v ↦ total (G j) (x v))
      (fun v hv ↦ (h v hv).2.1 j)
    rwa [← Finset.sum_mul, p.sum_one, one_mul] at ha
  · rw [total_blend]
    have ha := average_le p (g := fun _ ↦ b r) (f := fun v ↦ total (H r) (x v))
      (fun v hv ↦ (h v hv).2.2 r)
    rwa [← Finset.sum_mul, p.sum_one, one_mul] at ha

variable {G : S × J → I → ℝ} {H : S → R → I → ℝ} {d : S × J → ℝ} {b : S → R → ℝ}

/-- Each possible state/report pair must pass its own physical tests.
A zero prior on a disruption does not waive its delivery requirement. -/
def Reliable (G : S × J → I → ℝ) (H : S → R → I → ℝ)
    (d : S × J → ℝ) (b : S → R → ℝ) (p : S → FinDist V) (x : V → I → ℝ) : Prop :=
  ∀ s v, 0 < (p s).pmf v →
    Secures (fun j : Unit × J ↦ G (s, j.2)) (H s) (fun j ↦ d (s, j.2)) (b s) (x v)

/-- Blackwell transfer preserves hard delivery guarantees even for
state-dependent capacity losses. -/
theorem reliable_transfer (p : S → FinDist U) (k : U → FinDist V) (x : V → I → ℝ)
    (hx : Reliable G H d b (fun s ↦ FinDist.finMixture (p s) k) x) :
    Reliable G H d b p (fun u ↦ blend (k u) x) := by
  intro s u hu
  apply secures_blend
  intro v hv
  apply hx s v
  rw [FinDist.finMixture_pmf]
  exact lt_of_lt_of_le (mul_pos hu hv) (Finset.single_le_sum
    (f := fun w ↦ (p s).pmf w * (k w).pmf v)
    (fun w _ ↦ mul_nonneg ((p s).nonneg w) ((k w).nonneg v)) (Finset.mem_univ u))

/-- The transferred plan has identical expected cost in each state.
Thus the same dispatch works for all priors and all state-dependent
linear resource prices simultaneously. -/
theorem transfer_bill (p : FinDist U) (k : U → FinDist V) (x : V → I → ℝ) (c : I → ℝ) :
    (∑ u, p.pmf u * total c (blend (k u) x)) =
      ∑ v, (FinDist.finMixture p k).pmf v * total c (x v) := by
  simp only [total_blend, FinDist.finMixture_pmf, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- When every report can occur in every state, a blind policy can
match the expected bill under any specified prior and state-independent
prices. Its activity levels are the unconditional mean dispatch. -/
theorem blind_of_full_support [Fintype S] (π : FinDist S) (p : S → FinDist V)
    (hpos : ∀ s v, 0 < (p s).pmf v) (x : V → I → ℝ) (hx : Reliable G H d b p x) :
    let y := blend (FinDist.finMixture π p) x
    Reliable G H d b p (fun _ ↦ y) ∧
    ∀ c : I → ℝ, total c y = ∑ s, π.pmf s * ∑ v, (p s).pmf v * total c (x v) := by
  intro y
  constructor
  · intro s _ _
    exact secures_blend _ _ (fun v _ ↦ hx s v (hpos s v))
  · intro c
    unfold y
    rw [total_blend, ← transfer_bill]
    simp only [total_blend]

end MathEconLibExamples.Recovery
