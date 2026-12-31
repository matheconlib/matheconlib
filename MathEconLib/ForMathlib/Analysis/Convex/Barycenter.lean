/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import Mathlib

/-! # Barycenters of countably supported measures

A probability measure on a finite-dimensional real space with countable support `S` and a finite
mean has its mean in `conv(S)` (the convex hull itself, not its closure). The measure is given by
weights `ν i ≥ 0` with `Σ ν i = 1` on points `x i`; the support is `{x i : ν i > 0}`. The proof is
by induction on the dimension: if the mean `0` is not in the hull, a nonzero functional `ℓ` is `≤ 0`
on the support (separation, or flatness of the support), hence `= 0` there because
`Σ ν i ℓ(x i) = 0`, and the support lies in the smaller space `ker ℓ`.
-/

@[expose] public section

open Filter Topology

section Sep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point outside the convex hull of a nonempty set is weakly separated from it, or the set lies
in an affine hyperplane `{ℓ = c}`. -/
private theorem sep_or_flat {Y : Set E} (hY : Y.Nonempty) (h0 : (0 : E) ∉ convexHull ℝ Y) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧ ((∀ y ∈ Y, ℓ y ≤ 0) ∨ ∃ c, ∀ y ∈ Y, ℓ y = c) := by
  by_cases hA : affineSpan ℝ Y = ⊤
  · have hint : (interior (convexHull ℝ Y)).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.2 hA
    have hC : Convex ℝ (convexHull ℝ Y) := convex_convexHull ℝ Y
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior
      (fun h => h0 (interior_subset h))
    refine ⟨f, ?_, Or.inl fun y hy => ?_⟩
    · obtain ⟨a, ha⟩ := hint
      intro hf0
      have := hf a ha
      rw [hf0] at this
      simp at this
    · have hcl : y ∈ closure (interior (convexHull ℝ Y)) := by
        rw [hC.closure_interior_eq_closure_of_nonempty_interior hint]
        exact subset_closure (subset_convexHull ℝ Y hy)
      have hsub : closure (interior (convexHull ℝ Y)) ⊆ {a | f a ≤ f 0} :=
        closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
      have := hsub hcl
      simpa using this
  · have hne : ((affineSpan ℝ Y : AffineSubspace ℝ E) : Set E).Nonempty :=
      (affineSpan_nonempty ℝ).2 hY
    have hD : (affineSpan ℝ Y).direction ≠ ⊤ := fun h =>
      hA ((AffineSubspace.direction_eq_top_iff_of_nonempty hne).1 h)
    obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hD)
    let ℓ : E →L[ℝ] ℝ := ⟨f, LinearMap.continuous_of_finiteDimensional f⟩
    obtain ⟨y0, hy0⟩ := hY
    refine ⟨ℓ, ?_, Or.inr ⟨ℓ y0, fun y hy => ?_⟩⟩
    · intro h
      apply hf0
      ext v
      have := congrArg (fun g : E →L[ℝ] ℝ => g v) h
      simpa [ℓ] using this
    · have hmem : y -ᵥ y0 ∈ (affineSpan ℝ Y).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hy hy0
      have := hfk hmem
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at this
      exact this

end Sep

/-- The induction on the dimension, for a measure with mean `0`. Only convergence of the partial
sums of `ν i • y i` is used. -/
private theorem mean_mem_aux (d : ℕ) : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E ≤ d → ∀ (ν : ℕ → ℝ) (y : ℕ → E),
    (∀ i, 0 ≤ ν i) → HasSum ν 1 →
    Tendsto (fun n => ∑ i ∈ Finset.range n, ν i • y i) atTop (𝓝 0) →
    (0 : E) ∈ convexHull ℝ (y '' {i | 0 < ν i}) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro E _ _ _ hd ν y hν0 hν hy
  by_contra h0
  have hS : (y '' {i | 0 < ν i}).Nonempty := by
    by_contra hne
    have hall : ∀ i, ν i = 0 := fun i => by
      by_contra hi
      exact hne ⟨y i, i, lt_of_le_of_ne (hν0 i) (Ne.symm hi), rfl⟩
    have h1 : HasSum ν 0 := by
      have : ν = fun _ => 0 := funext hall
      rw [this]; exact hasSum_zero
    exact one_ne_zero (hν.unique h1)
  obtain ⟨ℓ, hℓ0, hℓ⟩ := sep_or_flat hS h0
  have hlim : Tendsto (fun n => ∑ i ∈ Finset.range n, ν i * ℓ (y i)) atTop (𝓝 0) := by
    have := (ℓ.continuous.tendsto 0).comp hy
    rw [map_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
  have hzero : ∀ i, 0 < ν i → ℓ (y i) = 0 := by
    rcases hℓ with hle | ⟨c, hc⟩
    · have hterm : ∀ i, ν i * ℓ (y i) ≤ 0 := fun i => by
        rcases (hν0 i).lt_or_eq with hi | hi
        · exact mul_nonpos_of_nonneg_of_nonpos (hν0 i) (hle _ ⟨i, hi, rfl⟩)
        · rw [← hi, zero_mul]
      have hanti : Antitone fun n => ∑ i ∈ Finset.range n, ν i * ℓ (y i) :=
        antitone_nat_of_succ_le fun n => by
          change ∑ i ∈ Finset.range (n + 1), ν i * ℓ (y i) ≤ ∑ i ∈ Finset.range n, ν i * ℓ (y i)
          rw [Finset.sum_range_succ]; linarith [hterm n]
      have hge := hanti.le_of_tendsto hlim
      intro i hi
      have h1 : 0 ≤ ∑ j ∈ Finset.range (i + 1), ν j * ℓ (y j) := hge (i + 1)
      have h2 : ∑ j ∈ Finset.range i, ν j * ℓ (y j) ≤ 0 := Finset.sum_nonpos fun j _ => hterm j
      rw [Finset.sum_range_succ] at h1
      have h3 : ν i * ℓ (y i) = 0 := le_antisymm (hterm i) (by linarith)
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h hi.ne'
      · exact h
    · have hsum : ∀ n, ∑ i ∈ Finset.range n, ν i * ℓ (y i) = c * ∑ i ∈ Finset.range n, ν i :=
        fun n => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases (hν0 i).lt_or_eq with hi | hi
        · rw [hc _ ⟨i, hi, rfl⟩, mul_comm]
        · rw [← hi]; ring
      have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, ν i * ℓ (y i)) atTop (𝓝 (c * 1)) := by
        simp_rw [hsum]; exact hν.tendsto_sum_nat.const_mul c
      have hc0 : c = 0 := by have := tendsto_nhds_unique h2 hlim; linarith
      intro i hi
      rw [hc _ ⟨i, hi, rfl⟩, hc0]
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ E, W = LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := ⟨_, rfl⟩
  have hWtop : W ≠ ⊤ := by
    intro htop
    apply hℓ0
    ext v
    have : v ∈ W := by rw [htop]; exact Submodule.mem_top
    rw [hW, LinearMap.mem_ker] at this
    simpa using this
  have hrank : Module.finrank ℝ W < d := lt_of_lt_of_le (Submodule.finrank_lt hWtop) hd
  have hmem : ∀ i, 0 < ν i → y i ∈ W := fun i hi => by
    rw [hW, LinearMap.mem_ker]; simpa using hzero i hi
  classical
  let y' : ℕ → W := fun i => if hi : 0 < ν i then ⟨y i, hmem i hi⟩ else 0
  have hcoe : ∀ i, ν i • (y' i : E) = ν i • y i := fun i => by
    by_cases hi : 0 < ν i
    · simp [y', hi]
    · have : ν i = 0 := le_antisymm (not_lt.1 hi) (hν0 i)
      simp [this]
  have h2 : Tendsto (fun n => ((∑ i ∈ Finset.range n, ν i • y' i : W) : E)) atTop
      (𝓝 ((0 : W) : E)) := by
    change Tendsto _ atTop (𝓝 (0 : E))
    refine hy.congr fun n => ?_
    change ∑ i ∈ Finset.range n, ν i • y i = W.subtype (∑ i ∈ Finset.range n, ν i • y' i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact (hcoe i).symm
  have hy' : Tendsto (fun n => ∑ i ∈ Finset.range n, ν i • y' i) atTop (𝓝 0) :=
    tendsto_subtype_rng.2 h2
  have hW0 := ih (Module.finrank ℝ W) hrank W le_rfl ν y' hν0 hν hy'
  have himg := LinearMap.image_convexHull W.subtype (y' '' {i | 0 < ν i})
  have hset : W.subtype '' (y' '' {i | 0 < ν i}) = y '' {i | 0 < ν i} := by
    rw [Set.image_image]
    refine Set.image_congr fun i hi => ?_
    simp [y', show 0 < ν i from hi]
  apply h0
  rw [← hset, ← himg]
  exact ⟨0, hW0, map_zero _⟩

/-- **Barycenters of countably supported measures.** Let `ν i ≥ 0` with `Σ ν i = 1` be weights on
points `x i` of a finite-dimensional real normed space, with finite mean `z = Σ ν i • x i`. Then `z`
lies in the convex hull of the support `{x i : ν i > 0}`. -/
theorem HasSum.mem_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ν : ℕ → ℝ} {x : ℕ → E} {z : E} (hν0 : ∀ i, 0 ≤ ν i)
    (hν : HasSum ν 1) (hz : HasSum (fun i => ν i • x i) z) :
    z ∈ convexHull ℝ (x '' {i | 0 < ν i}) := by
  have hy : Tendsto (fun n => ∑ i ∈ Finset.range n, ν i • (x i - z)) atTop (𝓝 0) := by
    have h1 := hz.tendsto_sum_nat.sub (hν.tendsto_sum_nat.smul_const z)
    rw [one_smul, sub_self] at h1
    refine h1.congr fun n => ?_
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  have h0 := mean_mem_aux _ E le_rfl ν (fun i => x i - z) hν0 hν hy
  have himg := AffineMap.image_convexHull (AffineEquiv.constVAdd ℝ E z).toAffineMap
    ((fun i => x i - z) '' {i | 0 < ν i})
  have hset : (AffineEquiv.constVAdd ℝ E z).toAffineMap '' ((fun i => x i - z) '' {i | 0 < ν i}) =
      x '' {i | 0 < ν i} := by
    rw [Set.image_image]
    refine Set.image_congr fun i _ => ?_
    simp
  rw [← hset, ← himg]
  exact ⟨0, h0, by simp⟩
