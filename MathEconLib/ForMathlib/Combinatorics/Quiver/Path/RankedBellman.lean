/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Signed scores on finite-branching decreasing-rank graphs

A maximal path ends at a node with no allowed successor. Its score is the sum
of arbitrary signed edge rewards. A local potential bounds every such score;
conversely the Bellman value attains a maximal-path score and supplies the least
potential. The vertex type need not itself be finite.

The declarations keep the `MathEconLib.Probability.PathScores` namespace,
and that module re-exports them for existing clients.

## References and provenance

Richard Bellman (1954), *The Theory of Dynamic Programming*,
Bulletin of the American Mathematical Society **60**(6), 503–516.
[DOI: 10.1090/S0002-9904-1954-09848-8](https://doi.org/10.1090/S0002-9904-1954-09848-8).
This is a deterministic, finite-branching specialization with a decreasing
natural rank; stochastic transitions and infinite-horizon problems are omitted.

Ported from Victor H. Aguiar's finite random-utility development,
module `FinitePathScores`.
-/

@[expose] public section

namespace MathEconLib.Probability.PathScores

/-- Finite branching and a strictly decreasing natural rank exclude infinite
paths. No reachability or unique-terminal assumption is hidden in this data. -/
structure RankedGraph (V : Type*) where
  /-- The finite set of allowed successors. -/
  next : V → Finset V
  /-- A natural rank used to terminate recursion. -/
  rank : V → ℕ
  /-- Every allowed edge strictly lowers the rank. -/
  decreases : ∀ (u v : V), v ∈ next u → rank v < rank u

variable {V : Type*}

/-- A complete allowed path, including its terminal node. -/
inductive Path (G : RankedGraph V) : V → Type _
  | stop (u : V) (h : G.next u = ∅) : Path G u
  | step {u v : V} (h : v ∈ G.next u) (tail : Path G v) : Path G u

/-- Additive signed reward along a complete path. -/
def pathScore (G : RankedGraph V) (reward : V → V → ℝ) {u : V} : Path G u → ℝ
  | .stop _ _ => 0
  | @Path.step _ _ a b _ tail => reward a b + pathScore G reward tail

/-- A Bellman upper certificate. Terminal values may be nonnegative rather
than zero; this is the weakest boundary condition needed for an upper bound. -/
def IsPotential (G : RankedGraph V) (reward : V → V → ℝ) (p : V → ℝ) : Prop :=
  (∀ u, G.next u = ∅ → 0 ≤ p u) ∧
  ∀ u v, v ∈ G.next u → reward u v + p v ≤ p u

/-- Every local certificate bounds every complete path, without sign
restrictions on the edge rewards. -/
theorem pathScore_le_potential (G : RankedGraph V) (reward : V → V → ℝ)
    (p : V → ℝ) (hp : IsPotential G reward p) {u : V} (q : Path G u) :
    pathScore G reward q ≤ p u := by
  induction q with
  | stop u h => exact hp.1 u h
  | @step u v h tail ih =>
    exact (add_le_add_right ih (reward u v)).trans (hp.2 u v h)

/-- Bellman recursion over allowed successors. The attached finite set carries
exactly the rank-decrease evidence used by the recursive definition. -/
noncomputable def bellman (G : RankedGraph V) (reward : V → V → ℝ) (u : V) : ℝ :=
  if h : (G.next u).Nonempty then
    (G.next u).attach.sup' (Finset.attach_nonempty_iff.mpr h)
      (fun v => reward u v.val + bellman G reward v.val)
  else 0
termination_by G.rank u
decreasing_by exact G.decreases u v.val v.property

/-- The Bellman value vanishes at a terminal node. -/
lemma bellman_terminal (G : RankedGraph V) (reward : V → V → ℝ)
    (u : V) (hu : G.next u = ∅) : bellman G reward u = 0 := by
  rw [bellman]
  simp [hu]

/-- Each allowed successor gives a lower bound on the Bellman value. -/
lemma step_le_bellman (G : RankedGraph V) (reward : V → V → ℝ)
    (u v : V) (hv : v ∈ G.next u) :
    reward u v + bellman G reward v ≤ bellman G reward u := by
  rw [bellman.eq_def G reward u, dite_eq_left ⟨v, hv⟩]
  exact Finset.le_sup' (fun z : {z // z ∈ G.next u} =>
    reward u z.val + bellman G reward z.val) (Finset.mem_attach _ ⟨v, hv⟩)

/-- The Bellman equation stated on the ordinary successor set. -/
theorem bellman_recursion (G : RankedGraph V) (reward : V → V → ℝ)
    (u : V) (hu : (G.next u).Nonempty) :
    bellman G reward u =
      (G.next u).sup' hu (fun v => reward u v + bellman G reward v) := by
  rw [bellman.eq_def G reward u, dite_eq_left hu]
  apply le_antisymm
  · apply Finset.sup'_le
    intro v _
    exact Finset.le_sup' (fun z => reward u z + bellman G reward z) v.property
  · apply Finset.sup'_le
    intro v hv
    exact Finset.le_sup' (fun z : {z // z ∈ G.next u} =>
      reward u z.val + bellman G reward z.val) (Finset.mem_attach _ ⟨v, hv⟩)

/-- An implementation satisfying the terminal and Bellman equations computes
the same value. This theorem does not assert that an unchecked implementation
satisfies those equations. -/
theorem bellman_unique (G : RankedGraph V) (reward : V → V → ℝ) (p : V → ℝ)
    (terminal : ∀ u, G.next u = ∅ → p u = 0)
    (recursion : ∀ u (hu : (G.next u).Nonempty),
      p u = (G.next u).sup' hu (fun v => reward u v + p v)) :
    p = bellman G reward := by
  funext u
  induction u using (measure G.rank).wf.induction with
  | h u ih =>
    by_cases hu : (G.next u).Nonempty
    · rw [recursion u hu, bellman_recursion G reward u hu]
      apply Finset.sup'_congr hu rfl
      intro v hv
      rw [ih v (G.decreases u v hv)]
    · have he : G.next u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      rw [terminal u he, bellman_terminal G reward u he]

/-- The Bellman values satisfy every local potential inequality. -/
lemma bellman_isPotential (G : RankedGraph V) (reward : V → V → ℝ) :
    IsPotential G reward (bellman G reward) := by
  exact ⟨fun u hu => by rw [bellman_terminal G reward u hu],
    step_le_bellman G reward⟩

/-- Bellman values are attained, so every node has a complete path. In
particular a zero terminal boundary does not silently permit early stopping. -/
theorem bellman_attained (G : RankedGraph V) (reward : V → V → ℝ) (u : V) :
    ∃ q : Path G u, bellman G reward u = pathScore G reward q := by
  induction u using (measure G.rank).wf.induction with
  | h u ih =>
    classical
    by_cases hu : (G.next u).Nonempty
    · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup'
        (Finset.attach_nonempty_iff.mpr hu)
        (fun v => reward u v.val + bellman G reward v.val)
      obtain ⟨tail, htail⟩ := ih v.val (G.decreases u v.val v.property)
      refine ⟨Path.step v.property tail, ?_⟩
      rw [bellman.eq_def G reward u, dite_eq_left hu, hv, htail]
      rfl
    · have he : G.next u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      exact ⟨Path.stop u he, bellman_terminal G reward u he⟩

/-- The Bellman value is the pointwise least feasible upper certificate. -/
theorem bellman_le_potential (G : RankedGraph V) (reward : V → V → ℝ)
    (p : V → ℝ) (hp : IsPotential G reward p) (u : V) :
    bellman G reward u ≤ p u := by
  obtain ⟨q, hq⟩ := bellman_attained G reward u
  rw [hq]
  exact pathScore_le_potential G reward p hp q

/-- A scalar bound on every source path has an exact local-potential
certificate. The converse uses an attained optimum, not a duality assumption. -/
theorem all_paths_le_iff_potential (G : RankedGraph V) (reward : V → V → ℝ)
    (source : V) (bound : ℝ) :
    (∀ q : Path G source, pathScore G reward q ≤ bound) ↔
      ∃ p : V → ℝ, IsPotential G reward p ∧ p source ≤ bound := by
  constructor
  · intro h
    refine ⟨bellman G reward, bellman_isPotential G reward, ?_⟩
    obtain ⟨q, hq⟩ := bellman_attained G reward source
    rw [hq]
    exact h q
  · rintro ⟨p, hp, hb⟩ q
    exact (pathScore_le_potential G reward p hp q).trans hb

end MathEconLib.Probability.PathScores
