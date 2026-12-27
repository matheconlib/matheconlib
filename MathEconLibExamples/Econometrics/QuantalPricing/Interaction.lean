/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Econometrics.QuantalPricing.Response
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent opponents and cross-firm profit differences

Actions may differ across firms. Each action is the firm's entire price
vector. A payoff table takes a proposed own action and a profile of draws.
In a simultaneous game, the firm's own draw is ignored. The diagonal bound
is then zero. Telescoping changes one firm's probability vector at a time.
-/

@[expose] public section
noncomputable section
namespace MathEconLib.Examples.Econometrics.QuantalPricing

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Independent mixed strategies, before imposing the simplex constraints. -/
abbrev Profile (A : I → Type*) := ∀ i, A i → ℝ

/-- Expectation under independent actions of a given profile. -/
def mean (p : Profile A) (g : (∀ i, A i) → ℝ) : ℝ :=
  ∑ x : ∀ i, A i, (∏ i, p i (x i)) * g x

omit [∀ i, Nonempty (A i)] in
theorem mean_sub (p : Profile A) (g f : (∀ i, A i) → ℝ) :
    mean p (fun x ↦ g x - f x) = mean p g - mean p f := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

/-- A payoff function changes by at most C j if only j's action changes. -/
def BoundedDiff (g : (∀ i, A i) → ℝ) (C : I → ℝ) : Prop :=
  ∀ j x y, (∀ i, i ≠ j → x i = y i) → g x - g y ≤ C j

private theorem mean_one {p q : Profile A} (hp : ∀ i, Simplex (p i))
    (hq : ∀ i, Simplex (q i)) (j : I) (he : ∀ i, i ≠ j → p i = q i)
    {g : (∀ i, A i) → ℝ} {C : I → ℝ} (hc : BoundedDiff g C) :
    mean p g - mean q g ≤ C j / 2 * gap (p j) (q j) := by
  let B := ∀ i : {i // i ≠ j}, A i.val
  let e := (Equiv.piSplitAt j A).symm
  let w (b : B) := ∏ i : {i // i ≠ j}, p i.val (b i)
  have hw (b : B) : 0 ≤ w b := Finset.prod_nonneg (fun i _ ↦ (hp i.val).1 _)
  have hw₁ : ∑ b : B, w b = 1 := by
    dsimp [w, B]
    rw [← Fintype.prod_sum (fun i : {i // i ≠ j} ↦ p i.val)]
    exact Finset.prod_eq_one fun i _ ↦ (hp i.val).2
  have ha (a : A j) (b : B) : (e (a,b)) j = a := by
    exact congrArg Prod.fst ((Equiv.piSplitAt j A).apply_symm_apply (a,b))
  have hb (a : A j) (b : B) (i : {i // i ≠ j}) : (e (a,b)) i.val = b i := by
    exact congrFun (congrArg Prod.snd ((Equiv.piSplitAt j A).apply_symm_apply (a,b))) i
  have hs (r : Profile A) (hr : ∀ i, i ≠ j → p i = r i) :
      mean r g = ∑ b : B, w b * ∑ a, r j a * g (e (a,b)) := by
    unfold mean
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, ha]
    have hw' : (∏ i : {i // i ≠ j}, r i.val (e (a,b) i.val)) = w b := by
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hb a b i, ← hr _ i.property]
    rw [hw']
    ring
  rw [hs p (fun _ _ ↦ rfl), hs q he, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ b : B, w b * (C j / 2 * gap (p j) (q j)) := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ (hw b)
      simp only [← sub_mul]
      apply expectation_le (hp j) (hq j)
      intro a a'
      exact hc j _ _ fun i hi ↦ (hb a b ⟨i, hi⟩).trans (hb a' b ⟨i, hi⟩).symm
    _ = _ := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- Integrate the single-action influence bounds under two product laws. -/
theorem mean_bound {p q : Profile A} (hp : ∀ i, Simplex (p i)) (hq : ∀ i, Simplex (q i))
    {g : (∀ i, A i) → ℝ} {C : I → ℝ} (hc : BoundedDiff g C) :
    mean p g - mean q g ≤ ∑ j, C j / 2 * gap (p j) (q j) := by
  let r (s : Finset I) : Profile A := fun i ↦ if i ∈ s then p i else q i
  have hr (s : Finset I) (i : I) : Simplex (r s i) := by
    unfold r
    split
    · exact hp i
    · exact hq i
  have ht (s : Finset I) :
      mean (r s) g - mean q g ≤ ∑ j ∈ s, C j / 2 * gap (p j) (q j) := by
    induction s using Finset.induction_on with
    | empty => simp [r]
    | @insert j s hj ih =>
      have he (i : I) (hne : i ≠ j) : r (insert j s) i = r s i := by simp [r, hne]
      have h := mean_one (hr (insert j s)) (hr s) j he hc
      rw [show r (insert j s) j = p j by simp [r], show r s j = q j by simp [r, hj]] at h
      rw [Finset.sum_insert hj]
      linarith only [h, ih]
  simpa [r] using ht Finset.univ

end MathEconLib.Examples.Econometrics.QuantalPricing
