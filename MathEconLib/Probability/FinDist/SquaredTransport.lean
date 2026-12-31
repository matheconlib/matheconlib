/-
Copyright (c) 2026 Sven Hardy Benson and Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared transport on finite laws

A comonotone support maximizes the cross moment. Build separable upper bounds by
adding one point at a time. The last supporting line remains tight to the right,
so a single hinge suffices to extend the bound. Marginals are tested against
real functions to allow different sample spaces and repeated payoff values.

For a reference coupling tight under separable potentials, a competitor with the same
marginals has squared-cost gap equal to twice its expected dual slack. Nonnegative slack
identifies exactly which competitors tie the reference cost. A positive lower bound on
nontight slack bounds the probability of nontight cells.

## Main statements

* `FinDist.squaredCost_sub_eq_two_mul_expect_slack`: squared-cost gap for supplied potentials.
* `FinDist.squaredCost_eq_iff_of_potential`: equality exactly on tight competitor support.
* `FinDist.probEvent_nontight_le_of_squaredCost_gap`: bound on nontight mass.
* `FinDist.squaredCost_le`: optimality of a comonotone support.
-/

@[expose] public section

namespace MathEconLib.Probability.FinDist

open Finset

variable {I J : Type*}

private theorem envelope (s : Finset I) (x y : I → ℝ) (M : ℝ)
    (hs : s.Nonempty)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i < x j → y i ≤ y j) :
    ∃ (f g : ℝ → ℝ) (b : ℝ),
      (∀ u v, |v| ≤ M → u * v ≤ f u + g v) ∧
      (∀ i ∈ s, x i * y i = f (x i) + g (y i)) ∧
      (∀ i ∈ s, x i ≤ b) ∧ (∃ i ∈ s, b = x i) ∧
      ∀ v, (∀ i ∈ s, y i ≤ v) → b * v = f b + g v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨a, ha, ham⟩ := s.exists_max_image (fun i ↦ x i + y i) hs
    have top (i) (hi : i ∈ s) : x i ≤ x a ∧ y i ≤ y a := by
      have hh : x i + y i ≤ x a + y a := ham i hi
      constructor
      · by_contra! hp
        linarith [h a ha i hi hp]
      · by_contra! hp
        exact hp.not_ge (h i hi a ha (by linarith))
    by_cases hn : (s.erase a).Nonempty
    · obtain ⟨f, g, b, hub, he, hb, ⟨j, hj, hjb⟩, hr⟩ :=
        ih (s.erase a) (erase_ssubset ha) hn
          (fun i hi k hk ↦ h i (mem_of_mem_erase hi) k (mem_of_mem_erase hk))
      have ba : b ≤ x a := hjb.le.trans (top j (mem_of_mem_erase hj)).1
      let d := fun u : ℝ ↦ min (max (u - b) 0) (x a - b)
      have da : d (x a) = x a - b := by simp [d, max_eq_left (sub_nonneg.mpr ba)]
      have db (u) (hu : u ≤ b) : d u = 0 := by
        simp [d, max_eq_right (sub_nonpos.mpr hu), min_eq_left (sub_nonneg.mpr ba)]
      refine ⟨fun u ↦ f (u - d u) + d u * y a,
        fun v ↦ g v + (x a - b) * max (v - y a) 0, x a, ?_, ?_,
        fun i hi ↦ (top i hi).1, ⟨a, ha, rfl⟩, ?_⟩
      · intro u v hv
        have hd : 0 ≤ d u := le_min (le_max_right _ _) (sub_nonneg.mpr ba)
        have hq := mul_le_mul_of_nonneg_left (le_max_left (v - y a) 0) hd
        have ht := mul_le_mul_of_nonneg_right (show d u ≤ x a - b from min_le_right _ _)
          (le_max_right (v - y a) 0)
        linarith only [hub (u - d u) v hv, hq, ht]
      · intro i hi
        change x i * y i = f (x i - d (x i)) + d (x i) * y a +
          (g (y i) + (x a - b) * max (y i - y a) 0)
        rw [max_eq_right (sub_nonpos.mpr (top i hi).2)]
        by_cases e : i = a
        · subst i
          rw [da, sub_sub_cancel]
          linarith only [hr (y a) (fun k hk ↦ (top k (mem_of_mem_erase hk)).2)]
        · have hi' := mem_erase.mpr ⟨e, hi⟩
          rw [db _ (hb i hi'), sub_zero]
          linarith only [he i hi']
      · intro v hv
        change x a * v = f (x a - d (x a)) + d (x a) * y a +
          (g v + (x a - b) * max (v - y a) 0)
        rw [da, sub_sub_cancel, max_eq_left (sub_nonneg.mpr (hv a ha))]
        linarith only [hr v (fun k hk ↦ hv k (mem_of_mem_erase hk))]
    · refine ⟨fun u ↦ |u - x a| * M, fun v ↦ x a * v, x a, ?_, ?_,
        fun i hi ↦ (top i hi).1, ⟨a, ha, rfl⟩, ?_⟩
      · intro u v hv
        have hp := le_trans (le_abs_self ((u - x a) * v))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
            : |(u - x a) * v| ≤ |u - x a| * M)
        linarith
      · intro i hi
        have e : i = a := by
          by_contra ne
          exact hn ⟨i, mem_erase.mpr ⟨ne, hi⟩⟩
        simp [e]
      · intro v _
        simp

variable [Fintype I] [Fintype J]

private theorem expect_sq_sub_eq (d : FinDist I) (x y : I → ℝ) (f g : ℝ → ℝ) :
    d.expect (fun i ↦ (x i - y i) ^ 2) =
      d.expect (fun i ↦ x i ^ 2 - 2 * f (x i)) + d.expect (fun i ↦ y i ^ 2 - 2 * g (y i)) +
        2 * d.expect (fun i ↦ f (x i) + g (y i) - x i * y i) := by
  have h :
      (fun i ↦ (x i - y i) ^ 2) =
        ((fun i ↦ x i ^ 2 - 2 * f (x i)) + (fun i ↦ y i ^ 2 - 2 * g (y i))) +
          (2 : ℝ) • (fun i ↦ f (x i) + g (y i) - x i * y i) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, expect_add, expect_add, expect_smul, smul_eq_mul]

/-- With matching payoff marginals and a reference plan tight under the supplied potentials,
the competitor's squared-cost gap is twice its expected dual slack. -/
theorem squaredCost_sub_eq_two_mul_expect_slack (p : FinDist I) (q : FinDist J)
    (x y : I → ℝ) (u v : J → ℝ) (f g : ℝ → ℝ)
    (hx : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (x i)) = q.expect (fun j ↦ φ (u j)))
    (hy : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (y i)) = q.expect (fun j ↦ φ (v j)))
    (htight : ∀ i ∈ p.support, x i * y i = f (x i) + g (y i)) :
    q.expect (fun j ↦ (u j - v j) ^ 2) - p.expect (fun i ↦ (x i - y i) ^ 2) =
      2 * q.expect (fun j ↦ f (u j) + g (v j) - u j * v j) := by
  have hp : p.expect (fun i ↦ f (x i) + g (y i) - x i * y i) = 0 := by
    rw [expect_eq_sum_support]
    exact sum_eq_zero fun i hi ↦ by rw [sub_eq_zero.mpr (htight i hi).symm, smul_zero]
  rw [expect_sq_sub_eq q u v f g, expect_sq_sub_eq p x y f g, hp,
    hx (fun a ↦ a ^ 2 - 2 * f a), hy (fun a ↦ a ^ 2 - 2 * g a)]
  ring

/-- With matching marginals and nonnegative competitor slack, the squared costs tie exactly
when the potentials are tight at every positive-mass competitor outcome. -/
theorem squaredCost_eq_iff_of_potential (p : FinDist I) (q : FinDist J)
    (x y : I → ℝ) (u v : J → ℝ) (f g : ℝ → ℝ)
    (hx : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (x i)) = q.expect (fun j ↦ φ (u j)))
    (hy : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (y i)) = q.expect (fun j ↦ φ (v j)))
    (htight : ∀ i ∈ p.support, x i * y i = f (x i) + g (y i))
    (hub : ∀ j ∈ q.support, u j * v j ≤ f (u j) + g (v j)) :
    q.expect (fun j ↦ (u j - v j) ^ 2) = p.expect (fun i ↦ (x i - y i) ^ 2) ↔
      ∀ j ∈ q.support, u j * v j = f (u j) + g (v j) := by
  have he := q.expect_eq_expect_iff_of_le_on_support
    (f := fun _ ↦ (0 : ℝ)) (g := fun j ↦ f (u j) + g (v j) - u j * v j)
    (fun j hj ↦ sub_nonneg.mpr (hub j hj))
  rw [expect_const] at he
  rw [← sub_eq_zero, squaredCost_sub_eq_two_mul_expect_slack p q x y u v f g hx hy htight]
  constructor
  · intro hg j hj
    have hz := (mul_eq_zero.mp hg).resolve_left (by norm_num)
    exact (sub_eq_zero.mp (he.mp hz.symm j hj).symm).symm
  · intro ht
    have hz := he.mpr (fun j hj ↦ (sub_eq_zero.mpr (ht j hj).symm).symm)
    rw [← hz, mul_zero]

open scoped Classical in
/-- If every nontight competitor outcome with positive mass has slack at least `δ > 0`,
the probability of nontightness is at most the squared-cost gap divided by `2 * δ`. -/
theorem probEvent_nontight_le_of_squaredCost_gap (p : FinDist I) (q : FinDist J)
    (x y : I → ℝ) (u v : J → ℝ) (f g : ℝ → ℝ)
    (hx : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (x i)) = q.expect (fun j ↦ φ (u j)))
    (hy : ∀ φ : ℝ → ℝ, p.expect (fun i ↦ φ (y i)) = q.expect (fun j ↦ φ (v j)))
    (htight : ∀ i ∈ p.support, x i * y i = f (x i) + g (y i))
    (hub : ∀ j ∈ q.support, u j * v j ≤ f (u j) + g (v j))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ j ∈ q.support, u j * v j < f (u j) + g (v j) →
      δ ≤ f (u j) + g (v j) - u j * v j) :
    q.probEvent {j | u j * v j < f (u j) + g (v j)} ≤
      (q.expect (fun j ↦ (u j - v j) ^ 2) - p.expect (fun i ↦ (x i - y i) ^ 2)) /
        (2 * δ) := by
  let e : Set J := {j | u j * v j < f (u j) + g (v j)}
  have hmono := q.expect_mono_of_support (fun j ↦ if j ∈ e then δ else 0)
    (fun j ↦ f (u j) + g (v j) - u j * v j) (fun j hj ↦ by
      by_cases he : j ∈ e
      · simpa only [ite_eq_left he] using hsep j hj he
      · simpa only [ite_eq_right he] using sub_nonneg.mpr (hub j hj))
  have hevent : q.expect (fun j ↦ if j ∈ e then δ else 0) = δ * q.probEvent e := by
    rw [expect_eq_sum, q.probEvent_eq_sum_ite, Finset.mul_sum]
    exact sum_congr rfl fun j _ ↦ by
      by_cases hj : j ∈ e <;> simp [hj, smul_eq_mul, mul_comm]
  rw [hevent] at hmono
  apply (le_div_iff₀ (by positivity)).mpr
  rw [squaredCost_sub_eq_two_mul_expect_slack p q x y u v f g hx hy htight]
  calc
    q.probEvent e * (2 * δ) = 2 * (δ * q.probEvent e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by norm_num)

/-- Any finite comonotone support minimizes squared cost for its payoff marginals. -/
theorem squaredCost_le (p : FinDist I) (q : FinDist J) (x y : I → ℝ) (u v : J → ℝ)
    (h : ∀ i j, 0 < p i → 0 < p j → x i < x j → y i ≤ y j)
    (hx : ∀ f : ℝ → ℝ, p.expect (fun i ↦ f (x i)) = q.expect (fun j ↦ f (u j)))
    (hy : ∀ f : ℝ → ℝ, p.expect (fun i ↦ f (y i)) = q.expect (fun j ↦ f (v j))) :
    p.expect (fun i ↦ (x i - y i)^2) ≤ q.expect (fun j ↦ (u j - v j)^2) := by
  classical
  obtain ⟨i, hi⟩ := p.exists_pmf_pos
  have hs : p.support.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨f, g, _, hub, he, _⟩ := envelope p.support x y (∑ j, |v j|) hs
    (fun i hi k hk ↦ h i k (mem_filter.mp hi).2 (mem_filter.mp hk).2)
  have hslack := q.expect_mono_of_support (fun _ ↦ (0 : ℝ))
    (fun j ↦ f (u j) + g (v j) - u j * v j) (fun j _ ↦
      sub_nonneg.mpr (hub (u j) (v j) (single_le_sum (f := fun k ↦ |v k|)
        (fun k _ ↦ abs_nonneg _) (mem_univ j))))
  rw [expect_const] at hslack
  apply sub_nonneg.mp
  rw [squaredCost_sub_eq_two_mul_expect_slack p q x y u v f g hx hy he]
  exact mul_nonneg (by norm_num) hslack

end MathEconLib.Probability.FinDist
