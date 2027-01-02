/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Canonical gain and bias for finite Markov rewards

Permanent jobs can have different wages. In that case a single number cannot
describe long-run earnings from every initial state. The harmonic gain gives
each initial state's expected average reward. The bias accounts for transients.

The operator I − P has complementary kernel and range. Indeed, a harmonic
difference would accumulate linearly under iteration, while averaging keeps
every iterate bounded. Applying the splitting twice normalizes the bias to
lie in the range, so every stationary law assigns it mean zero.
-/

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (P : α → FinDist α)

private noncomputable def diffOp : (α → ℝ) →ₗ[ℝ] (α → ℝ) :=
  LinearMap.id - {
    toFun := fun v i ↦ (P i).expect v
    map_add' := fun v w ↦ funext fun i ↦ (P i).expect_add v w
    map_smul' := fun c v ↦ funext fun i ↦ (P i).expect_smul c v }

private theorem trivial_intersection (h : α → ℝ) (hh : h ∈ LinearMap.ker (diffOp P))
    (hr : h ∈ LinearMap.range (diffOp P)) : h = 0 := by
  obtain ⟨v, hv⟩ := hr
  have eh (i : α) : (P i).expect h = h i :=
    (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hh) i : h i - (P i).expect h = 0)).symm
  have ev (i : α) : v i - (P i).expect v = h i := congrFun hv i
  let B := ∑ i, |v i|
  have bound (n : ℕ) (i : α) : |v i - n * h i| ≤ B := by
    induction n generalizing i with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact Finset.single_le_sum (f := fun j ↦ |v j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    | succ n ih =>
      have e := (P i).abs_expect_sub_le_of_forall v ((n : ℝ) • h) (C := B) ih
      rw [expect_smul, smul_eq_mul, eh] at e
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, ← sub_sub, sub_eq_iff_eq_add.mp (ev i),
        add_sub_cancel_left]
      exact e
  funext i
  change h i = 0
  by_contra ne
  obtain ⟨n, hn⟩ := exists_nat_gt ((|v i| + B) / |h i|)
  have e := abs_sub (v i) (v i - n * h i)
  rw [sub_sub_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at e
  exact (not_lt_of_ge (e.trans (add_le_add_right (bound n i) _)))
    ((div_lt_iff₀ (abs_pos.mpr ne)).mp hn)

private theorem split_reward (r : α → ℝ) :
    ∃ g v, g ∈ LinearMap.ker (diffOp P) ∧ diffOp P v + g = r := by
  let D := diffOp P
  have hi : LinearMap.range D ⊓ LinearMap.ker D = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun h hh ↦ trivial_intersection P h hh.2 hh.1
  have ht : LinearMap.range D ⊔ LinearMap.ker D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have e := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range D) (LinearMap.ker D)
    rw [hi, finrank_bot, add_zero, LinearMap.finrank_range_add_finrank_ker] at e
    exact e
  obtain ⟨_, ⟨v, rfl⟩, g, hg, e⟩ := Submodule.mem_sup.mp
    (show r ∈ LinearMap.range D ⊔ LinearMap.ker D by rw [ht]; trivial)
  exact ⟨g, v, hg, e⟩

public section

/-- Every finite reward has a unique harmonic gain and normalized bias.
The last equation puts the bias in the range of I − P. -/
theorem existsUnique_gain_bias (r : α → ℝ) :
    ∃! p : (α → ℝ) × (α → ℝ),
      (∀ i, (P i).expect p.1 = p.1 i) ∧
      (∀ i, r i + ((P i).expect p.2 - p.2 i) = p.1 i) ∧
      ∃ w : α → ℝ, ∀ i, p.2 i = w i - (P i).expect w := by
  obtain ⟨g, v, hg, e⟩ := split_reward P r
  obtain ⟨k, w, hk, ew⟩ := split_reward P v
  let D := diffOp P
  have eq : D (D w) + g = r := by
    rw [← ew, map_add, LinearMap.mem_ker.mp hk, add_zero] at e
    exact e
  refine ⟨(g, D w), ⟨?_, ?_, w, fun _ ↦ rfl⟩, ?_⟩
  · intro i
    exact (sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp hg) i :
      g i - (P i).expect g = 0)).symm
  · intro i
    change r i + ((P i).expect (D w) - D w i) = g i
    linarith only [show D w i - (P i).expect (D w) + g i = r i from congrFun eq i]
  · rintro ⟨a,b⟩ ⟨ha,hb,z,hz⟩
    have ka : a ∈ LinearMap.ker D := LinearMap.mem_ker.mpr
      (funext fun i ↦ sub_eq_zero.mpr (ha i).symm)
    have eb : D b + a = r := by
      funext i
      change b i - (P i).expect b + a i = r i
      have h : r i + ((P i).expect b - b i) = a i := hb i
      linarith only [h]
    have ag : a - g = 0 := by
      apply trivial_intersection P _ ((LinearMap.ker D).sub_mem ka hg)
      refine ⟨D w - b, ?_⟩
      rw [map_sub, eq_sub_iff_add_eq.mpr eq, eq_sub_iff_add_eq.mpr eb]
      abel
    have bg : b - D w = 0 := by
      apply trivial_intersection P
      · rw [LinearMap.mem_ker, map_sub, eq_sub_iff_add_eq.mpr eq, eq_sub_iff_add_eq.mpr eb,
          sub_eq_zero.mp ag, sub_self]
      · exact ⟨z - w, by rw [map_sub, show D z = b from (funext hz).symm]⟩
    exact Prod.ext (sub_eq_zero.mp ag) (sub_eq_zero.mp bg)

/-- Even without normalizing the biases, the harmonic gain is unique. -/
theorem harmonic_gain_unique {r g h v w : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i) (hh : ∀ i, (P i).expect h = h i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    (hw : ∀ i, r i + ((P i).expect w - w i) = h i) : g = h := by
  apply sub_eq_zero.mp
  apply trivial_intersection P
  · apply LinearMap.mem_ker.mpr
    funext i
    change (g i - h i) - (P i).expect (fun j ↦ g j - h j) = 0
    rw [expect_sub, hg, hh, sub_self]
  · refine ⟨w - v, ?_⟩
    funext i
    change w i - v i - (P i).expect (fun j ↦ w j - v j) = g i - h i
    rw [expect_sub, ← hv, ← hw]
    abel

/-- Expected cumulative earnings equal the initial expected gain times the
horizon plus the change in expected bias. The initial law is arbitrary. -/
theorem sum_reward_eq_gain {r g v : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    (d : ℕ → FinDist α) (hd : ∀ n, finMixture (d n) P = d (n + 1)) (N : ℕ) :
    ∑ n ∈ Finset.range N, (d n).expect r =
      N * (d 0).expect g + ((d 0).expect v - (d N).expect v) := by
  have fixed (n : ℕ) : (d n).expect g = (d 0).expect g := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← hd, expect_finMixture, funext hg, ih]
  have step (n : ℕ) : (d n).expect r =
      (d 0).expect g + ((d n).expect v - (d (n + 1)).expect v) := by
    have e := congrArg (d n).expect (funext hv)
    change (d n).expect (r + fun i ↦ (P i).expect v - v i) = (d n).expect g at e
    rw [expect_add, expect_sub, ← expect_finMixture, hd, fixed] at e
    rw [← e]
    abel
  simp_rw [step]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' (fun n ↦ (d n).expect v)]

/-- The span of the bias controls the cumulative error at every horizon,
even when different closed classes earn different average rewards. -/
theorem sum_reward_gain_error {r g v : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    (d : ℕ → FinDist α) (hd : ∀ n, finMixture (d n) P = d (n + 1))
    {B : ℝ} (span : ∀ i j, |v i - v j| ≤ B) (N : ℕ) :
    |(∑ n ∈ Finset.range N, (d n).expect r) - N * (d 0).expect g| ≤ B := by
  rw [sum_reward_eq_gain P hg hv d hd, add_sub_cancel_left]
  have b (i : α) : |v i - (d N).expect v| ≤ B := by
    simpa only [expect_const] using
      (d N).abs_expect_sub_le_of_forall (fun _ ↦ v i) v (span i)
  simpa only [expect_const] using
    (d 0).abs_expect_sub_le_of_forall v (fun _ ↦ (d N).expect v) b

open Filter Topology in
/-- Expected average earnings converge from every initial law, including
for periodic chains whose one-period expected rewards oscillate. -/
theorem average_reward_tendsto_gain {r g v : α → ℝ}
    (hg : ∀ i, (P i).expect g = g i)
    (hv : ∀ i, r i + ((P i).expect v - v i) = g i)
    (d : ℕ → FinDist α) (hd : ∀ n, finMixture (d n) P = d (n + 1)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (d n).expect r) / N) atTop
      (𝓝 ((d 0).expect g)) := by
  let B := ∑ i, |v i|
  have b (i : α) : |v i| ≤ B :=
    Finset.single_le_sum (f := fun j ↦ |v j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have nat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    obtain ⟨k, hk⟩ := exists_nat_gt a
    exact (eventually_ge_atTop k).mono fun n hn ↦ hk.le.trans (Nat.cast_le.mpr hn)
  let a := (d 0).expect g
  have close : ∀ᶠ N : ℕ in atTop,
      |(∑ n ∈ Finset.range N, (d n).expect r) / N - a| ≤ (B + B) / N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (sum_reward_gain_error P hg hv d hd
      (fun i j ↦ (abs_sub _ _).trans (add_le_add (b i) (b j))) N) hp.le
  have lo : Tendsto (fun n : ℕ ↦ a - (B + B) / n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub (nat.const_div_atTop (B + B))
  have hi : Tendsto (fun n : ℕ ↦ a + (B + B) / n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (nat.const_div_atTop (B + B))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (close.mono fun n hn ↦ by linarith only [(abs_le.mp hn).1])
    (close.mono fun n hn ↦ by linarith only [(abs_le.mp hn).2])

end

end MathEconLib.Probability.FinDist
