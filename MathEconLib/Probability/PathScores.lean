/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.RankedBellman
public import MathEconLib.Probability.FinDist.ObservableMixture

/-!
# Finite mixtures of path observations

`isMixture_iff_pathPotentials` uses local potential certificates on ranked graphs
with the finite mixture support theorem. Its two coverage hypotheses connect the
finite dictionary to complete source paths with the same observable vectors.
-/

@[expose] public section

namespace MathEconLib.Probability.PathScores

variable {V : Type*}

/-- The observable vector of a path is the coordinatewise sum of its edge
observations. Coordinates can already include omissions or aggregation. -/
def pathVector {E : Type*} (G : RankedGraph V) (edgeVector : V → V → E → ℝ)
    {u : V} (q : Path G u) : E → ℝ :=
  fun e => pathScore G (fun a b => edgeVector a b e) q

/-- Observable scores commute with edgewise addition. -/
lemma dot_pathVector {E : Type*} [Fintype E] (G : RankedGraph V)
    (edgeVector : V → V → E → ℝ) (w : E → ℝ) {u : V} (q : Path G u) :
    dotProduct w (pathVector G edgeVector q) =
      pathScore G (fun a b => dotProduct w (edgeVector a b)) q := by
  induction q with
  | stop u h => simp [dotProduct, pathVector, pathScore]
  | @step u v h tail ih =>
    simpa [dotProduct, pathVector, pathScore, mul_add,
      Finset.sum_add_distrib] using
      congrArg (fun z => dotProduct w (edgeVector u v) + z) ih

/-- Reuse of finite H/V separation through a path representation. Both
coverage assumptions are explicit: every dictionary vector has a source path,
and every complete source path gives a dictionary vector. They must be proved
for the economic model; this theorem does not identify rankings with paths. -/
theorem isMixture_iff_pathPotentials {I E : Type*} [Fintype I] [Fintype E]
    (G : RankedGraph V) (source : V) (edgeVector : V → V → E → ℝ)
    (dictionary : I → E → ℝ) (observed : E → ℝ)
    (dictionary_to_path : ∀ i, ∃ q : Path G source,
      dictionary i = pathVector G edgeVector q)
    (path_to_dictionary : ∀ q : Path G source, ∃ i,
      dictionary i = pathVector G edgeVector q) :
    FiniteMixture.IsMixture dictionary observed ↔
      ∀ (w : E → ℝ) (p : V → ℝ),
        IsPotential G (fun u v => dotProduct w (edgeVector u v)) p →
        dotProduct w observed ≤ p source := by
  rw [FiniteMixture.isMixture_iff_forall_exists_dot_ge]
  constructor
  · intro h w p hp
    obtain ⟨i, hi⟩ := h w
    obtain ⟨q, hq⟩ := dictionary_to_path i
    rw [hq, dot_pathVector] at hi
    exact hi.trans (pathScore_le_potential G _ p hp q)
  · intro h w
    obtain ⟨q, hq⟩ := bellman_attained G
      (fun u v => dotProduct w (edgeVector u v)) source
    obtain ⟨i, hi⟩ := path_to_dictionary q
    refine ⟨i, ?_⟩
    rw [hi, dot_pathVector, ← hq]
    exact h w _ (bellman_isPotential G _)


end MathEconLib.Probability.PathScores
