/-
Copyright (c) 2026 Victor H. Aguiar, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar, Bo Cowgill
-/
module

public import MathEconLib.Statistics.Subsampling.Sparse
public import MathEconLib.Statistics.Subsampling.Asymptotic

/-!
# Subsampling with consecutive disjoint blocks

The first `n / b` consecutive blocks of size `b` use only the first `n`
observations. Their scores have the same law as the initial `b`-sample root
and are pairwise independent. A growing number of such blocks therefore
supplies the count-control premise of the generic subsampling transfer theorem.
With a continuous first crossing of the common limit law, the block quantile
gives pointwise asymptotic lower coverage for the full-sample root.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace MathEconLib.Statistics.Subsampling

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- A consecutive block from the full sample; leftover observations are unused. -/
def partitionBlock (P : Sample Ω E) (n b : ℕ) (ω : Ω)
    (j : Fin (n / b)) : Fin b → E :=
  fun i => P.X (j.val * b + i.val) ω

/-- Every coordinate of a partition block belongs to the original sample. -/
theorem partitionBlock_index_lt {n b : ℕ} (j : Fin (n / b)) (i : Fin b) :
    j.val * b + i.val < n :=
  Disjoint.block_index_lt (Nat.div_mul_le_self n b) j i

/-- Under the usual block rate, the consecutive-block collection is eventually
nonempty. In fact its cardinality tends to infinity. -/
theorem partition_nonempty {b : ℕ → ℕ} (hb : BlockRate b) :
    ∀ᶠ n in atTop, Nonempty (Fin (n / b n)) := by
  have hg := Permutations.floor_blocks_tendsto id b hb.fit hb.grow hb.small
  filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hn
  exact ⟨⟨0, hn⟩⟩

/-- The consecutive disjoint-block design verifies count control using its
actual i.i.d. block laws and pairwise independence. -/
theorem partition_counts (P : Sample Ω E) (R : Root E)
    (hR : ∀ n, Measurable (R n)) {b : ℕ → ℕ} (hb : BlockRate b) :
    ControlsCounts P.μ
      (fun n ω (j : Fin (n / b n)) => R (b n) (partitionBlock P n (b n) ω j))
      (fun n => rootLaw P R hR (b n)) := by
  apply controlsCounts_of_pairwise_independent
  · intro n j
    exact (hR (b n)).comp (Measurable.of_eval fun i => P.measurable (j.val * b n + i.val))
  · intro n j k hjk
    have hd := Disjoint.ranges_disjoint (m := b n) (Fin.val_injective.ne hjk)
    exact (Disjoint.indepFun_vectors (fun i : Fin (b n) => j.val * b n + i.val)
      (fun i : Fin (b n) => k.val * b n + i.val) hd P.measurable P.independent).comp
      (hR (b n)) (hR (b n))
  · simpa only [Fintype.card_fin, id_eq] using
      Permutations.floor_blocks_tendsto id b hb.fit hb.grow hb.small
  · intro c
    apply Eventually.of_forall
    intro n j
    have ha : Function.Injective (fun i : Fin (b n) => j.val * b n + i.val) := by
      intro i k h
      exact Fin.ext (Nat.add_left_cancel h)
    have hid := (Disjoint.identDistrib_vector
      (fun i : Fin (b n) => j.val * b n + i.val) ha P.independent P.identical).comp (hR (b n))
    have heq := congrArg ENNReal.toReal (hid.measure_mem_eq (s := Set.Iio c) measurableSet_Iio)
    rw [rootLaw_apply P R hR (b n) measurableSet_Iio]
    exact le_of_eq heq

/-- The empirical quantile of the root on consecutive complete blocks. -/
def partitionCutoff (P : Sample Ω E) (R : Root E) (n b : ℕ) (p : ℝ) (ω : Ω) : ℝ :=
  Quantile.empiricalCutoff (fun j => R b (partitionBlock P n b ω j)) p

/-- The disjoint-block cutoff bounds exceedance of the full-sample root
asymptotically at a continuous first quantile crossing. -/
theorem partition_pointwise_calibration (P : Sample Ω E) (R : Root E)
    (hR : ∀ n, Measurable (R n)) {b : ℕ → ℕ} (hb : BlockRate b)
    (F : ProbabilityMeasure ℝ) (hweak : Tendsto (rootLaw P R hR) atTop (𝓝 F))
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : IsLeast {x : ℝ | p ≤ (F : Measure ℝ).real (Set.Iic x)} q)
    (hcont : ContinuousAt (fun x : ℝ => (F : Measure ℝ).real (Set.Iic x)) q) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      P.μ.real {ω | partitionCutoff P R n (b n) p ω < R n (P.data n ω)} ≤ 1 - p + ε := by
  let Y (n : ℕ) (ω : Ω) (j : Fin (n / b n)) := R (b n) (partitionBlock P n (b n) ω j)
  exact transfer P.μ (fun n ω => R n (P.data n ω))
    (fun n => (hR n).comp (Measurable.of_eval fun i => P.measurable i.val))
    Y Y (partition_nonempty hb) (rootLaw P R hR) (fun n => rootLaw P R hR (b n)) F
    (fun n _ => rootLaw_apply P R hR n measurableSet_Iic) hweak (hweak.comp hb.grow)
    (partition_counts P R hR hb) (approximates_self P.μ Y) hp0 hp1 hq hcont

end MathEconLib.Statistics.Subsampling
