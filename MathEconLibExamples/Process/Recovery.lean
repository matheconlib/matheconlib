/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.FiniteLP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Least-cost recovery across simultaneous disruption tests

A single nonnegative investment vector covers every scenario. Columns
can represent alternative supply contracts, recycling or reserve capacity.
Rows of G record net deliveries after each disruption, so a disabled
route can have zero delivery and recycling can consume other goods.
Rows of H bound shared inputs. Decisions are continuous and made before
the disruption. No scenario probabilities are needed.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Optimization.FiniteLP

variable {I S J R : Type*} [Fintype I] [Fintype S] [Fintype J] [Fintype R]
  {G : S × J → I → ℝ} {H : R → I → ℝ} {d : S × J → ℝ} {b : R → ℝ}
  {x : I → ℝ}

/-- Net delivery floors and common capacity ceilings. -/
def Secures (G : S × J → I → ℝ) (H : R → I → ℝ) (d : S × J → ℝ)
    (b : R → ℝ) (x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∀ j, d j ≤ total (G j) x) ∧ ∀ r, total (H r) x ≤ b r

omit [Fintype S] [Fintype J] [Fintype R] in
theorem secures_iff :
    Secures G H d b x ↔
      Feasible (Matrix.of (Sum.elim (-G) H)) (Sum.elim (-d) b) x := by
  constructor
  · rintro ⟨hn, hd, hb⟩
    refine ⟨hn, ?_⟩
    rintro (j|r)
    · change dotProduct (-G j) x ≤ -d j
      rw [neg_dotProduct]
      exact neg_le_neg (hd j)
    · exact hb r
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun j ↦ ?_, fun r ↦ h (.inr r)⟩
    have he : dotProduct (-G j) x ≤ -d j := h (.inl j)
    rwa [neg_dotProduct, neg_le_neg_iff] at he

/-- A matching price certificate gives the exact minimum and a plan.
The price of guaranteed deliveries less the rents on shared inputs is
a lower bound on every feasible bill, attained by this investment. -/
theorem least_recovery (hx : Secures G H d b x) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∃ y p q, Secures G H d b y ∧ (∀ j, 0 ≤ p j) ∧ (∀ r, 0 ≤ q r) ∧
      (∀ i, (∑ j, G j i * p j) ≤ c i + ∑ r, H r i * q r) ∧
      total c y = total d p - total b q ∧
      ∀ z, Secures G H d b z → total c y ≤ total c z := by
  obtain ⟨y, v, hy, hv, he⟩ := strong (c := -c) (secures_iff.mp hx)
    ⟨0, fun z hz ↦ by
      rw [neg_dotProduct, neg_nonpos]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hz.1 i)⟩
  refine ⟨y, v ∘ Sum.inl, v ∘ Sum.inr, secures_iff.mpr hy,
    fun j ↦ hv.1 (.inl j), fun r ↦ hv.1 (.inr r), ?_, ?_, ?_⟩
  · intro i
    have h := hv.2 i
    simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Fintype.sum_sum_type] at h
    simp only [Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at h
    simp only [Function.comp_apply]
    linarith
  · rw [neg_dotProduct] at he
    simp only [dotProduct, Fintype.sum_sum_type] at he
    simp only [Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib] at he
    simp only [total, dotProduct, Function.comp_apply]
    linarith
  · intro z hz
    have h := weak (secures_iff.mp hz) hv
    rwa [← he, neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at h

/-- Either disruption disables one of two local sources. A shared
reserve works in both but is capped at half a unit. The unique optimum
uses half a unit of all three activities at unit prices. -/
theorem reserve_mix :
    let G : Bool × Unit → Fin 3 → ℝ := fun j i ↦
      if i = 2 ∨ i = (if j.1 then 0 else 1) then 1 else 0
    let H : Unit → Fin 3 → ℝ := fun _ i ↦ if i = 2 then 1 else 0
    let safe := Secures G H 1 (fun _ ↦ 1 / 2)
    safe (fun _ ↦ 1 / 2) ∧ ∀ z, safe z → (total 1 z ≤ 3 / 2 ↔ z = fun _ ↦ 1 / 2) := by
  intro G H safe
  constructor
  · refine ⟨fun _ ↦ by norm_num, ?_, ?_⟩
    · rintro ⟨j, _⟩
      cases j <;> norm_num [total, dotProduct, G, Fin.sum_univ_succ]
    · intro r
      norm_num [total, dotProduct, H, Fin.sum_univ_succ]
  · rintro z ⟨_, hg, hh⟩
    have h₁ := hg (true, ())
    have h₂ := hg (false, ())
    have h₃ := hh ()
    norm_num [G, H, total, dotProduct, Fin.sum_univ_succ] at h₁ h₂ h₃ ⊢
    constructor
    · intro h
      funext i
      fin_cases i <;> norm_num <;> linarith
    · rintro rfl
      norm_num

end MathEconLibExamples.Recovery

