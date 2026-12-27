/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.Edmonds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Marginal prices for divisible polymatroid allocations

At a candidate allocation, evaluate one linear greedy problem at the positive
parts of the marginal utilities. Its support minus the actual marginal valuation
bounds welfare regret, and vanishes exactly at optimality. For divisible
allocation, the test evaluates prices at the candidate itself.
-/

@[expose] public section
namespace MathEconLib.Optimization.Edmonds

open Finset MathEconLib.Preferences Filter
variable {V : Type*} [Fintype V] [DecidableEq V]
  {f : Finset V → ℝ} {u : V → ℝ → ℝ} {x y p : V → ℝ}

/-- Separable welfare for divisible allocations. -/
noncomputable def utility (u : V → ℝ → ℝ) (x : V → ℝ) : ℝ := ∑ i, u i (x i)

/-- The linear oracle may discard units with negative marginal utility. -/
noncomputable def marginalGap (f : Finset V → ℝ) (p x : V → ℝ) : ℝ :=
  let q := fun i => max (p i) 0
  support f (order q) q - value p x

omit [DecidableEq V] in
private theorem tangent (hc : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i))
    (hd : ∀ i, HasDerivAt (u i) (p i) (x i))
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    utility u y - utility u x ≤ value p y - value p x := by
  simp only [utility, value, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  rcases lt_trichotomy (x i) (y i) with h | h | h
  · have ht := (hc i).slope_le_deriv (hx i) (hy i) h (hd i).differentiableAt
    rw [slope_def_field, (hd i).deriv] at ht
    exact (div_le_iff₀ (sub_pos.mpr h)).mp ht
  · simp [h]
  · have ht := (hc i).deriv_le_slope (hy i) (hx i) h (hd i).differentiableAt
    rw [slope_def_field, (hd i).deriv] at ht
    have hl := (le_div_iff₀ (sub_pos.mpr h)).mp ht
    linarith

omit [DecidableEq V] in
private theorem firstOrder (hd : ∀ i, HasDerivAt (u i) (p i) (x i))
    (hx : x ∈ polymatroid f) (hy : y ∈ polymatroid f)
    (hm : IsMaxOn (utility u) (polymatroid f) x) : value p y ≤ value p x := by
  let a := fun (t : ℝ) i => x i + t * (y i - x i)
  have hder : HasDerivAt (fun t => utility u (a t)) (value p y - value p x) 0 := by
    have hi : ∀ i ∈ univ, HasDerivAt (fun t => u i (a t i)) (p i * (y i - x i)) 0 := by
      intro i _
      have hu : HasDerivAt (u i) (p i) (a 0 i) := by simpa [a] using hd i
      have ha : HasDerivAt (fun t => a t i) (y i - x i) 0 := by
        simpa [a] using (((hasDerivAt_id' (0 : ℝ)).mul_const (y i - x i)).const_add (x i))
      exact hu.comp 0 ha
    simpa [utility, value, mul_sub, sum_sub_distrib] using
      (HasDerivAt.fun_sum (A := fun i t => u i (a t i)) hi)
  apply sub_nonpos.mp
  apply le_of_tendsto hder.tendsto_slope_zero_right
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by exact zero_lt_one)] with t ht
  have ha : a t ∈ polymatroid f := by
    constructor
    · intro i
      dsimp [a]
      linarith [mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 i), mul_nonneg ht.1.le (hy.1 i)]
    · intro s
      simp only [a, sum_add_distrib, ← mul_sum, sum_sub_distrib]
      linarith [mul_le_mul_of_nonneg_left (hx.2 s) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (hy.2 s) ht.1.le]
  have h0 : a 0 = x := by ext; simp [a]
  rw [zero_add, h0, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr (hm ha))

/-- One Edmonds call bounds the utility gain from any feasible deviation. -/
theorem regret_le_marginalGap (h0 : f ∅ = 0) (hf : Monotone f)
    (hs : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b)
    (hc : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i))
    (hd : ∀ i, HasDerivAt (u i) (p i) (x i))
    (hx : x ∈ polymatroid f) (hy : y ∈ polymatroid f) :
    utility u y - utility u x ≤ marginalGap f p x := by
  let q := fun i => max (p i) 0
  have hg := polymatroid_optimal f (order q) q h0 hs hf (sorted q) (fun _ => le_max_right _ _)
  rw [Choice.mem_maximizers_ofUtility] at hg
  apply (tangent hc hd hx.1 hy.1).trans
  unfold marginalGap
  refine sub_le_sub ?_ le_rfl
  have hle : value p y ≤ value q y :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hy.1 i)
  exact hle.trans ((hg.2 hy).trans_eq (optimal f (order q) q h0 hs (sorted q)).2)

/-- A zero marginal gap is necessary and sufficient, including at boundary allocations. -/
theorem utility_optimal_iff (h0 : f ∅ = 0) (hf : Monotone f)
    (hs : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b)
    (hc : ∀ i, ConcaveOn ℝ (Set.Ici 0) (u i))
    (hd : ∀ i, HasDerivAt (u i) (p i) (x i)) (hx : x ∈ polymatroid f) :
    x ∈ Choice.maximizers (Preference.ofUtility (utility u)) (polymatroid f) ↔
      marginalGap f p x = 0 := by
  rw [Choice.mem_maximizers_ofUtility]
  constructor
  · intro hm
    have hn := regret_le_marginalGap h0 hf hs hc hd hx hx
    rw [sub_self] at hn
    refine le_antisymm (sub_nonpos.mpr ?_) hn
    let q := fun i => max (p i) 0
    let g := greedy f (order q)
    let b := fun i => if 0 ≤ p i then g i else 0
    have hg : ∀ i, 0 ≤ g i := greedy_nonneg f _ hf
    have hb : b ∈ polymatroid f := by
      refine ⟨fun i => ?_, fun s => ?_⟩
      · unfold b
        split <;> simp [hg]
      · apply le_trans _ ((greedy_mem f (order q) h0 hs).1 s)
        apply sum_le_sum
        intro i _
        change b i ≤ g i
        unfold b
        split <;> simp [hg]
    have he : value q g = value p b := by
      apply sum_congr rfl
      intro i _
      by_cases hi : 0 ≤ p i
      · simp [q, b, hi]
      · simp [q, b, hi, max_eq_right (le_of_not_ge hi)]
    exact (optimal f (order q) q h0 hs (sorted q)).2.symm.trans_le
      (he.trans_le (firstOrder hd hx hb hm.2))
  · intro he
    refine ⟨hx, fun y hy => sub_nonpos.mp ?_⟩
    exact (regret_le_marginalGap h0 hf hs hc hd hx hy).trans_eq he

end MathEconLib.Optimization.Edmonds
