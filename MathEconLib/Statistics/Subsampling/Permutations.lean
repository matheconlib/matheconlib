/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.Disjoint
public import MathEconLib.Statistics.Subsampling.Reindex
public import Mathlib.Logic.Equiv.Fintype

/-!
# Block indices and the small-block rate

The number of disjoint blocks diverges when block size grows and the sampling
fraction tends to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace MathEconLib.Statistics.Subsampling.Permutations
/-- Consecutive embedded blocks in a finite sample. -/
def blockEmbedding {N b K : ℕ} (hfit : K * b ≤ N) (j : Fin K) : Fin b → Fin N :=
  fun i => ⟨j.val * b + i.val, Disjoint.block_index_lt hfit j i⟩

/-- The usual small-block rate makes the integer number of fitting blocks diverge. -/
theorem floor_blocks_tendsto (N b : ℕ → ℕ)
    (hfit : ∀ n, b n ≤ N n) (hb : Tendsto b atTop atTop)
    (hratio : Tendsto (fun n => (b n : ℝ) / (N n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => N n / b n) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hsmall := (tendsto_order.1 hratio).2 (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [hsmall, (tendsto_atTop.1 hb) 1] with n hn hbpos
  have hbpos' : 0 < b n := by omega
  have hNpos : (0 : ℝ) < N n := by exact_mod_cast (lt_of_lt_of_le hbpos' (hfit n))
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hh := (div_lt_iff₀ hNpos).mp hn
  have hh' := mul_lt_mul_of_pos_right hh hkpos
  have heq : 1 / ((k : ℝ) + 1) * (N n : ℝ) * ((k : ℝ) + 1) = N n := by
    field_simp
  rw [heq] at hh'
  apply (Nat.le_div_iff_mul_le hbpos').2
  have : (k : ℝ) * (b n : ℝ) ≤ (N n : ℝ) := by nlinarith [show (0 : ℝ) ≤ b n from Nat.cast_nonneg _]
  exact_mod_cast this

/-- The first b coordinates embedded in a sample of size N. -/
def initialEmbedding {N b : ℕ} (h : b ≤ N) : Fin b → Fin N :=
  fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩

end MathEconLib.Statistics.Subsampling.Permutations
