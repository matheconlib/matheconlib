/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.DynamicProgramming.StochasticBellman
public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.Linarith

/-!
# Paired comparisons for stochastic Bellman problems

A relation R compares the sum of the values at x and y with that at u and v.
For instance, u and v can redistribute stock from the larger of x and y to
the smaller. Feasible actions can change with the state. Matching just the
immediate rewards would miss the effect on the distribution of future states.
-/

@[expose] public noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A Ω : Type*} [Fintype S] [DecidableEq S] [Fintype Ω]
  (M : Model S A) (R : S → S → S → S → Prop)

/-- Each original pair of actions can be matched within ε in current reward.
The four rows are realized on the same shock space and preserve R pointwise.
Both the coupling and the alternative actions may depend on the original pair. -/
def Exchange (Ω : Type*) [Fintype Ω] (ε : ℝ) : Prop :=
  ∀ x y u v, R x y u v → ∀ a ∈ M.menu x, ∀ b ∈ M.menu y,
    ∃ c ∈ M.menu u, ∃ d ∈ M.menu v,
      M.reward x a + M.reward y b ≤ M.reward u c + M.reward v d + ε ∧
      ∃ (p : FinDist Ω) (f g h k : Ω → S),
        M.row x a = p.map f ∧ M.row y b = p.map g ∧
        M.row u c = p.map h ∧ M.row v d = p.map k ∧
        ∀ i, R (f i) (g i) (h i) (k i)

variable {M R} {ε D : ℝ} (β : ℝ≥0)

/-- One Bellman update discounts the previous comparison error. -/
theorem Exchange.step (hex : Exchange M R Ω ε) (w : S → ℝ)
    (hw : ∀ x y u v, R x y u v → w x + w y ≤ w u + w v + D)
    {x y u v : S} (hr : R x y u v) :
    bellman M β w x + bellman M β w y ≤
      bellman M β w u + bellman M β w v + (ε + (β : ℝ) * D) := by
  obtain ⟨a, ha, hx⟩ := attained M β w x
  obtain ⟨b, hb, hy⟩ := attained M β w y
  obtain ⟨c, hc, d, hd, hrew, p, f, g, h, k, hf, hg, hh, hk, hs⟩ :=
    hex x y u v hr a ha b hb
  have he := p.expect_mono ((w ∘ f) + (w ∘ g)) (((w ∘ h) + (w ∘ k)) + fun _ ↦ D)
    (fun i ↦ hw _ _ _ _ (hs i))
  rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_add, FinDist.expect_const] at he
  have hu := score_le_bellman M β w u hc
  have hv := score_le_bellman M β w v hd
  rw [hx, hy]
  unfold score at hu hv ⊢
  rw [hh, FinDist.expect_map] at hu
  rw [hk, FinDist.expect_map] at hv
  rw [hf, hg, FinDist.expect_map, FinDist.expect_map]
  linarith only [hrew, hu, hv, mul_le_mul_of_nonneg_left he β.coe_nonneg]

/-- At the discounted fixed point, a one-period loss ε costs at most ε / (1 − β).
Maximize the comparison defect only over tuples in R. -/
theorem Exchange.discounted (hex : Exchange M R Ω ε) (hβ : β < 1)
    {x y u v : S} (hr : R x y u v) :
    let V := valueFunction M β hβ
    V x + V y ≤ V u + V v + ε / (1 - (β : ℝ)) := by
  classical
  intro V
  let F := Finset.univ.filter fun t : S × S × S × S ↦ R t.1 t.2.1 t.2.2.1 t.2.2.2
  have mem {a b c d : S} (h : R a b c d) : (a, b, c, d) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  let loss := fun t : S × S × S × S ↦ V t.1 + V t.2.1 - (V t.2.2.1 + V t.2.2.2)
  obtain ⟨⟨a, b, c, d⟩, hm, hmax⟩ := F.exists_max_image loss ⟨_, mem hr⟩
  let L := V a + V b - (V c + V d)
  have bound (i j k l : S) (h : R i j k l) : V i + V j ≤ V k + V l + L := by
    have hi : V i + V j - (V k + V l) ≤ L := hmax _ (mem h)
    linarith only [hi]
  have hab : R a b c d := (Finset.mem_filter.mp hm).2
  have he := hex.step β V bound hab
  rw [show bellman M β V = V from fixed M β hβ] at he
  have hp : 0 < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  have hL : L ≤ ε / (1 - (β : ℝ)) := by
    apply (le_div_iff₀ hp).mpr
    dsimp only [L] at he ⊢
    linarith only [he]
  exact (bound x y u v hr).trans (add_le_add_right hL _)

end MathEconLib.DynamicProgramming.StochasticBellman
