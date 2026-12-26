/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Blocks
public import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic.NormNum

/-!
# Laws of subsamples from an independent, identically distributed sequence

Injective index maps preserve the law of the sample vector. Disjoint index
ranges give independent vectors, even for observations in arbitrary measurable spaces.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace MathEconLib.Statistics.Subsampling.Disjoint
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  {X : ℕ → Ω → E}

/-- Two disjoint selections of observations give independent sample vectors. -/
theorem indepFun_vectors {I J : Type*} (a : I → ℕ) (b : J → ℕ)
    (hd : Disjoint (Set.range a) (Set.range b))
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) :
    IndepFun (fun ω i => X (a i) ω) (fun ω j => X (b j) ω) μ := by
  have h := hi.indepFun_set (Set.range a) (Set.range b) hd hX
  exact h.comp (Measurable.of_eval (fun i => measurable_pi_apply ⟨a i, ⟨i, rfl⟩⟩))
    (Measurable.of_eval (fun j => measurable_pi_apply ⟨b j, ⟨j, rfl⟩⟩))

/-- An injective selection from an i.i.d. sequence has the initial-sample law. -/
theorem identDistrib_vector {m : ℕ} (a : Fin m → ℕ) (ha : Function.Injective a)
    (hi : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    IdentDistrib (fun ω i => X (a i) ω) (fun ω (i : Fin m) => X i.val ω) μ μ := by
  exact IdentDistrib.pi (fun i => (hid (a i)).trans (hid i.val).symm)
    (hi.precomp ha) (hi.precomp Fin.val_injective)

/-- Every coordinate used lies in the original sample when the blocks fit. -/
theorem block_index_lt {n b K : ℕ} (hfit : K * b ≤ n)
    (j : Fin K) (i : Fin b) : j.val * b + i.val < n := by
  have h := Nat.mul_le_mul_right b j.isLt
  change (j.val + 1) * b ≤ K * b at h
  simp only [Nat.add_mul, Nat.one_mul] at h
  have := i.isLt
  omega

theorem ranges_disjoint {m : ℕ} {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Set.range (fun i : Fin m => j * m + i.val))
      (Set.range (fun i : Fin m => k * m + i.val)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨l, hl⟩
  have hi := i.isLt
  have hl' := l.isLt
  rcases lt_or_gt_of_ne hjk with h | h
  · have : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m h
    simp only [Nat.add_mul, Nat.one_mul] at this
    dsimp at hl
    omega
  · have : (k + 1) * m ≤ j * m := Nat.mul_le_mul_right m h
    simp only [Nat.add_mul, Nat.one_mul] at this
    dsimp at hl
    omega

end MathEconLib.Statistics.Subsampling.Disjoint
