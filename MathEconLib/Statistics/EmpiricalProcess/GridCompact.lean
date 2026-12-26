/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Compactness from summable bounds along finite grids -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace MathEconLib.Statistics.EmpiricalProcess

/-- Summable increments along finite grids yield compactness. The grids need not
be continuous, and the index space need only be compact. -/
theorem isCompact_of_grid_bounds {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (S : Set C(T, ℝ)) (hS : IsClosed S)
    (g : ℕ → T → T) (hfin : ∀ n, (Set.range (g n)).Finite)
    (hg : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 t))
    (a : ℕ → ℝ) (ha : Summable a) (B : ℝ)
    (hfirst : ∀ f ∈ S, ∀ t, ‖f (g 0 t)‖ ≤ B)
    (hstep : ∀ f ∈ S, ∀ n t, ‖f (g (n + 1) t) - f (g n t)‖ ≤ a n) :
    IsCompact S := by
  classical
  have herr (f : C(T, ℝ)) (hf : f ∈ S) (n : ℕ) (t : T) :
      dist (f (g n t)) (f t) ≤ ∑' k, a (n + k) := by
    apply dist_le_tsum_of_dist_le_of_tendsto a _ ha
      (f.continuous.continuousAt.tendsto.comp (hg t)) n
    intro k
    change dist (f (g k t)) (f (g (k + 1) t)) ≤ a k
    rw [dist_comm, dist_eq_norm]
    exact hstep f hf k t
  let M : ℝ := max 0 (B + ∑' k, a k)
  have hM : 0 ≤ M := le_max_left _ _
  have hbound (f : C(T, ℝ)) (hf : f ∈ S) (t : T) : ‖f t‖ ≤ M := by
    have he : dist (f t) (f (g 0 t)) ≤ ∑' k, a k := by
      simpa only [zero_add, dist_comm] using herr f hf 0 t
    have hn := norm_le_norm_add_const_of_dist_le he
    have hb := hfirst f hf t
    have hm : B + ∑' k, a k ≤ M := le_max_right _ _
    linarith
  apply TotallyBounded.isCompact_of_isClosed _ hS
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  have htail : Tendsto (fun n => ∑' k, a (n + k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add a
  obtain ⟨n, hn⟩ := (htail.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  obtain ⟨c, hc, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc : IsCompact (Set.Icc (-M) M)).totallyBounded (ε / 8) (by positivity)
  let D := Set.range (g n)
  let : Fintype D := (hfin n).fintype
  let : Fintype c := hc.fintype
  have hchoose : ∀ f : S, ∀ t : D, ∃ r : c, dist (f.val t.val) r.val < ε / 8 := by
    intro f t
    have hb := hbound f.val f.property t.val
    have hi : f.val t.val ∈ Set.Icc (-M) M := by
      simpa only [Real.norm_eq_abs, abs_le, Set.mem_Icc] using hb
    obtain ⟨r, hr, hdr⟩ := Set.mem_iUnion₂.mp (hcover hi)
    exact ⟨⟨r, hr⟩, hdr⟩
  choose F hF using hchoose
  refine ⟨D → c, inferInstance, F, ?_⟩
  intro f q heq
  apply lt_of_le_of_lt
    (ContinuousMap.dist_le (by positivity : 0 ≤ 3 * ε / 4) |>.2 ?_) (by linarith)
  intro t
  let d : D := ⟨g n t, Set.mem_range_self t⟩
  have hfg := hF f d
  have hqg := hF q d
  have heqd : F f d = F q d := congrFun heq d
  rw [← heqd] at hqg
  have hmid : dist (f.val (g n t)) (q.val (g n t)) < ε / 4 := by
    have hd := dist_triangle (f.val (g n t)) (F f d).val (q.val (g n t))
    rw [dist_comm (F f d).val] at hd
    change dist (f.val (g n t)) (F f d).val < ε / 8 at hfg
    change dist (q.val (g n t)) (F f d).val < ε / 8 at hqg
    linarith
  have hferr := herr f.val f.property n t
  have hqerr := herr q.val q.property n t
  have hd := dist_triangle (f.val t) (f.val (g n t)) (q.val t)
  have hd' := dist_triangle (f.val (g n t)) (q.val (g n t)) (q.val t)
  rw [dist_comm] at hferr
  linarith

end MathEconLib.Statistics.EmpiricalProcess
