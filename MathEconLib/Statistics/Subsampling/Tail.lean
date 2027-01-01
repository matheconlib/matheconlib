/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.Statistics.Subsampling.AllSubsets
/-!
# The strict empirical CDF over all unordered subsamples

Average the disjoint-block rows over permutations to control the variance of
the overlapping-block mean. Each subset is evaluated in sample order. Neither
a symmetric statistic nor independent overlapping blocks are needed.
-/

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace MathEconLib.Statistics.Subsampling.AllSubsets

/-- Equally weighted average over all subsets. -/
def average {Ω : Type*} {N b : ℕ} (Y : Subset N b → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ s, Y s ω) / Fintype.card (Subset N b)

/-- Disjoint block independence controls the full all-subsets average, including
all overlapping subsets. No independence between those overlapping subsets is assumed. -/
theorem variance_allSubsets_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N b K : ℕ} [NeZero K]
    (Y : Subset N b → Ω → ℝ)
    (s : Fin K → Subset N b)
    (hs : ∀ i j, i ≠ j → Disjoint (s i).val (s j).val)
    (hY : ∀ t, MemLp (Y t) 2 μ)
    (hi : ∀ t u, Disjoint t.val u.val → IndepFun (Y t) (Y u) μ)
    (hv : ∀ t, variance (Y t) μ ≤ 1) :
    variance (average Y) μ ≤ 1 / (K : ℝ) := by
  classical
  let Z := fun (r : Equiv.Perm (Fin N)) (i : Fin K) => Y (AllSubsets.mapSubset r (s i))
  have hid : average Y = fun ω =>
      (∑ r, (∑ i, Z r i ω) / Fintype.card (Fin K)) /
        Fintype.card (Equiv.Perm (Fin N)) := by
    funext ω
    have heq : ∀ i : Fin K,
        (∑ r : Equiv.Perm (Fin N), Z r i ω) /
          Fintype.card (Equiv.Perm (Fin N)) = average Y ω :=
      fun i => AllSubsets.average_eq (s i) (fun t => Y t ω)
    calc
      average Y ω = (∑ _i : Fin K, average Y ω) / Fintype.card (Fin K) := by
        simp [NeZero.ne K]
      _ = (∑ i : Fin K, (∑ r : Equiv.Perm (Fin N), Z r i ω) /
          Fintype.card (Equiv.Perm (Fin N))) / Fintype.card (Fin K) := by
        simp_rw [heq]
      _ = _ := by
        rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
        ring
  have hz : ∀ r i j, i ≠ j → covariance (Z r i) (Z r j) μ = 0 := by
    intro r i j hij
    apply (hi _ _ ?_).covariance_eq_zero (hY _) (hY _)
    change Disjoint ((s i).val.map r.toEmbedding) ((s j).val.map r.toEmbedding)
    exact (Finset.disjoint_map _).mpr (hs i j hij)
  simpa only [Fintype.card_fin] using Blocks.variance_le_of_balanced_identity
    μ Z (average Y) hid (fun _ _ => hY _) hz (fun _ _ => hv _)

/-- Consecutive disjoint subsets exist whenever K*b ≤ N. -/
def fittingBlocks {N b K : ℕ} (hfit : K * b ≤ N) (j : Fin K) : Subset N b :=
  AllSubsets.imageSubset (Permutations.blockEmbedding hfit j) (by
    intro i l h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

theorem fittingBlocks_disjoint {N b K : ℕ} (hfit : K * b ≤ N)
    (i j : Fin K) (hij : i ≠ j) :
    Disjoint (fittingBlocks hfit i).val (fittingBlocks hfit j).val := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx
  obtain ⟨c, _, hc⟩ := Finset.mem_map.mp hy
  have heq := congrArg Fin.val (hc.trans ha.symm)
  exact Set.disjoint_left.mp (Disjoint.ranges_disjoint (Fin.val_injective.ne hij))
    ⟨a, rfl⟩ ⟨c, heq⟩

/-- Witness indicators satisfy the moment and variance premises automatically. -/
theorem witness_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E) :
    MemLp (fun ω => if ω ∈ E then (1 : ℝ) else 0) 2 μ ∧
      variance (fun ω => if ω ∈ E then (1 : ℝ) else 0) μ ≤ 1 := by
  classical
  have hm : Measurable (fun ω => if ω ∈ E then (1 : ℝ) else 0) :=
    measurable_const.ite hE measurable_const
  have hb : ∀ᵐ ω ∂μ, (0 : ℝ) ≤ (if ω ∈ E then (1 : ℝ) else 0) ∧
      (if ω ∈ E then (1 : ℝ) else 0) ≤ 1 :=
    Eventually.of_forall (fun ω => by split_ifs <;> norm_num)
  refine ⟨memLp_of_bounded hb hm.aestronglyMeasurable 2, ?_⟩
  have h := variance_le_sq_of_bounded hb hm.aemeasurable
  norm_num at h ⊢
  linarith

/-- The strict empirical CDF of all unordered subsamples has an upper tail
controlled by the number of disjoint blocks. The statistic need not be symmetric. -/
theorem lowerTail {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {N m : ℕ}
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {f : (Fin m → E) → ℝ} (hf : Measurable f) (hm : 0 < m) (hfit : m ≤ N)
    {c p δ : ℝ} (hδ : 0 < δ)
    (hprob : μ.real {ω | f (fun i => X i.val ω) < c} ≤ p - δ) :
    μ.real {ω | p ≤ (∑ s : Subset N m,
      if f (fun i => X (enum s i).val.val ω) < c then (1 : ℝ) else 0) /
        Fintype.card (Subset N m)} ≤ (1 / ((N / m : ℕ) : ℝ)) / δ ^ 2 := by
  classical
  let K := N / m
  have hK : 0 < K := Nat.div_pos hfit hm
  let : NeZero K := ⟨Nat.ne_of_gt hK⟩
  let s : Fin K → Subset N m := fittingBlocks (Nat.div_mul_le_self N m)
  let : Nonempty (Subset N m) := ⟨s ⟨0, hK⟩⟩
  let a : Subset N m → Fin m → ℕ := fun t i => (enum t i).val.val
  let Z : Subset N m → Ω → ℝ := fun t ω => f (fun i => X (a t i) ω)
  let Y : Subset N m → Ω → ℝ := fun t ω => if Z t ω < c then 1 else 0
  let q := μ.real {ω | f (fun i => X i.val ω) < c}
  have hZ : ∀ t, Measurable (Z t) := fun t => hf.comp (Measurable.of_eval fun i => hX _)
  have hY : ∀ t, MemLp (Y t) 2 μ := fun t =>
    (witness_moments μ {ω | Z t ω < c} (measurableSet_lt (hZ t) measurable_const)).1
  have hv : ∀ t, variance (Y t) μ ≤ 1 := fun t =>
    (witness_moments μ {ω | Z t ω < c} (measurableSet_lt (hZ t) measurable_const)).2
  have hind : ∀ t u, Disjoint t.val u.val → IndepFun (Y t) (Y u) μ := by
    intro t u htu
    have hd : Disjoint (Set.range (a t)) (Set.range (a u)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have he : (enum u j).val = (enum t i).val := Fin.ext hj
      exact Finset.disjoint_left.mp htu (enum t i).property (he ▸ (enum u j).property)
    have h := (Disjoint.indepFun_vectors (a t) (a u) hd hX hi).comp hf hf
    exact h.comp
      (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)
      (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)
  have hmean : ∀ t, (∫ ω, Y t ω ∂μ) = q := by
    intro t
    have ha : Function.Injective (a t) :=
      Fin.val_injective.comp (Subtype.val_injective.comp (enum t).injective)
    have hlaw := ((Disjoint.identDistrib_vector (a t) ha hi hid).comp hf).comp
      (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const :
        Measurable (fun y : ℝ => if y < c then (1 : ℝ) else 0))
    have heq := hlaw.integral_eq
    change (∫ ω, Y t ω ∂μ) = _ at heq
    rw [heq]
    exact integral_indicator_one (measurableSet_lt
      (hf.comp (Measurable.of_eval fun i => hX _)) measurable_const)
  have hLp : MemLp (average Y) 2 μ := by
    change MemLp (fun ω => (∑ t, Y t ω) / Fintype.card (Subset N m)) 2 μ
    simpa only [div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ (fun i _ => hY i)).mul_const
        ((Fintype.card (Subset N m) : ℝ)⁻¹)
  have hM : (∫ ω, average Y ω ∂μ) = q := Oracle.integral_average_eq μ Y q hY hmean
  have hV : variance (average Y) μ ≤ 1 / (K : ℝ) :=
    variance_allSubsets_le μ Y s (fittingBlocks_disjoint _) hY hind hv
  change μ.real {ω | p ≤ average Y ω} ≤ _
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | δ ≤ |average Y ω - ∫ t, average Y t ∂μ|}) ?_)
  · exact (Oracle.real_chebyshev μ hLp hδ).trans
      (div_le_div_of_nonneg_right hV (sq_nonneg _))
  · intro ω hω
    rw [hM]
    have habs := le_abs_self (average Y ω - q)
    change p ≤ average Y ω at hω
    change δ ≤ |average Y ω - q|
    change q ≤ p - δ at hprob
    linarith

end MathEconLib.Statistics.Subsampling.AllSubsets
