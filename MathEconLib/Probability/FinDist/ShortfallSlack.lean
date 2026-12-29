/-
Copyright (c) 2026 Jingyuan Li and Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li, Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.IncreasingConcave

public import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic.LinearCombination

/-!
# Sharp shortfall slack for finite lotteries

Jingyuan Li's one-sided test from issue #771 reduces all thresholds to the first
lottery's payoffs. Maximizing the gap there gives an attained least slack.
-/

@[expose] public section

open Finset
namespace MathEconLib.Probability.FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A shortfall bound with slack `ε` holds at every threshold if it holds at the payoffs of `x`. -/
theorem shortfall_le_add_iff (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ)
    (ε : ℝ) :
    (∀ t, e.expect (fun b ↦ max (t - y b) 0) ≤ d.expect (fun a ↦ max (t - x a) 0) + ε) ↔
      ∀ i, e.expect (fun b ↦ max (x i - y b) 0) ≤ d.expect (fun a ↦ max (x i - x a) 0) + ε := by
  refine ⟨fun h i ↦ h (x i), fun h t ↦ ?_⟩
  have mono : ∀ s u : ℝ, s ≤ u →
      e.expect (fun b ↦ max (s - y b) 0) ≤ e.expect (fun b ↦ max (u - y b) 0) := fun s u hsu ↦
    e.expect_mono _ _ fun b ↦ max_le_max (by linarith) le_rfl
  have zero : ∀ s : ℝ, (∀ a, s ≤ x a) → d.expect (fun a ↦ max (s - x a) 0) = 0 := by
    intro s hs
    have : (fun a ↦ max (s - x a) 0) = fun _ ↦ (0 : ℝ) :=
      funext fun a ↦ max_eq_right (by linarith [hs a])
    rw [this, FinDist.expect_const]
  have : Nonempty α := ⟨d.exists_pmf_pos.choose⟩
  by_cases hL : ∃ a, x a ≤ t
  swap
  · -- below the first knot
    obtain ⟨m, -, hm⟩ := exists_min_image univ x univ_nonempty
    have htm : t ≤ x m := by
      by_contra! hc
      exact hL ⟨m, hc.le⟩
    have h1 := h m
    rw [zero (x m) fun a ↦ hm a (mem_univ a)] at h1
    have h2 : 0 ≤ d.expect (fun a ↦ max (t - x a) 0) :=
      d.expect_nonneg _ fun _ ↦ le_max_right _ _
    linarith [mono t (x m) htm]
  by_cases hU : ∃ a, t ≤ x a
  swap
  · -- above the last knot
    obtain ⟨m, -, hm⟩ := exists_max_image univ x univ_nonempty
    have hmt : x m ≤ t := by
      by_contra! hc
      exact hU ⟨m, hc.le⟩
    have hx : d.expect (fun a ↦ max (t - x a) 0) =
        d.expect (fun a ↦ max (x m - x a) 0) + (t - x m) := by
      have : (fun a ↦ max (t - x a) 0) =
          (fun a ↦ max (x m - x a) 0) + fun _ ↦ t - x m := by
        funext a
        have := hm a (mem_univ a)
        rw [Pi.add_apply, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      rw [this, expect_add, FinDist.expect_const]
    have hy : e.expect (fun b ↦ max (t - y b) 0) ≤
        e.expect (fun b ↦ max (x m - y b) 0) + (t - x m) := by
      have := e.expect_mono (fun b ↦ max (t - y b) 0)
        ((fun b ↦ max (x m - y b) 0) + fun _ ↦ t - x m) fun b ↦ by
          rw [Pi.add_apply]
          refine max_le ?_ (by linarith [le_max_right (x m - y b) 0])
          linarith [le_max_left (x m - y b) 0]
      rwa [expect_add, FinDist.expect_const] at this
    linarith [h m]
  -- between two consecutive knots
  obtain ⟨a₀, ha₀⟩ := hL
  obtain ⟨a₁, ha₁⟩ := hU
  obtain ⟨l, hl, hlmax⟩ := exists_max_image (univ.filter fun a ↦ x a ≤ t) x
    ⟨a₀, mem_filter.mpr ⟨mem_univ _, ha₀⟩⟩
  obtain ⟨u, hu, humin⟩ := exists_min_image (univ.filter fun a ↦ t ≤ x a) x
    ⟨a₁, mem_filter.mpr ⟨mem_univ _, ha₁⟩⟩
  have hlt : x l ≤ t := (mem_filter.mp hl).2
  have htu : t ≤ x u := (mem_filter.mp hu).2
  rcases (hlt.trans htu).eq_or_lt with heq | hlu
  · have : t = x l := le_antisymm (heq ▸ htu) hlt
    rw [this]
    exact h l
  set w := (t - x l) / (x u - x l) with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have ht : t = (1 - w) * x l + w * x u := by
    have : w * (x u - x l) = t - x l := div_mul_cancel₀ _ (by linarith : x u - x l ≠ 0)
    linear_combination -this
  have hy : e.expect (fun b ↦ max (t - y b) 0) ≤
      (1 - w) * e.expect (fun b ↦ max (x l - y b) 0) +
        w * e.expect (fun b ↦ max (x u - y b) 0) := by
    have := e.expect_mono (fun b ↦ max (t - y b) 0)
      ((1 - w) • (fun b ↦ max (x l - y b) 0) + w • fun b ↦ max (x u - y b) 0) fun b ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine max_le ?_ (add_nonneg (mul_nonneg (by linarith) (le_max_right _ _))
          (mul_nonneg hw0 (le_max_right _ _)))
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (x l - y b) 0) (sub_nonneg.mpr hw1)
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (x u - y b) 0) hw0
        have e1 : t - y b = (1 - w) * (x l - y b) + w * (x u - y b) := by
          linear_combination ht
        linarith
    rwa [expect_add, expect_smul, expect_smul, smul_eq_mul, smul_eq_mul] at this
  have hx : d.expect (fun a ↦ max (t - x a) 0) =
      (1 - w) * d.expect (fun a ↦ max (x l - x a) 0) +
        w * d.expect (fun a ↦ max (x u - x a) 0) := by
    have : (fun a ↦ max (t - x a) 0) =
        (1 - w) • (fun a ↦ max (x l - x a) 0) + w • fun a ↦ max (x u - x a) 0 := by
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ha : x a ≤ t
      · have hal : x a ≤ x l := hlmax a (mem_filter.mpr ⟨mem_univ _, ha⟩)
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
        linear_combination ht
      · have hau : x u ≤ x a := humin a (mem_filter.mpr ⟨mem_univ _, (not_le.mp ha).le⟩)
        rw [max_eq_right (by linarith [not_le.mp ha]), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
    rw [this, expect_add, expect_smul, expect_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (h l) (sub_nonneg.mpr hw1)
  have h2 := mul_le_mul_of_nonneg_left (h u) hw0
  linarith

/-- The exact finite test is the case of zero slack. -/
theorem increasingConcaveLE_iff_knots (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ) :
    IncreasingConcaveLE d x e y ↔
      ∀ i, e.expect (fun b ↦ max (x i - y b) 0) ≤ d.expect (fun a ↦ max (x i - x a) 0) := by
  simpa only [IncreasingConcaveLE, add_zero] using shortfall_le_add_iff d x e y 0


variable (d : FinDist α) (x : α → ℝ) (e : FinDist β) (y : β → ℝ)

/-- The largest excess shortfall of the second lottery over the first, maximized over
the payoffs of `x`. Zero means that `(d, x)` is below `(e, y)` in increasing concave order. -/
noncomputable def shortfallSlack : ℝ :=
  univ.sup' (show (univ : Finset α).Nonempty from ⟨d.exists_pmf_pos.choose, mem_univ _⟩) fun i ↦
    e.expect (fun b ↦ max (x i - y b) 0) - d.expect (fun a ↦ max (x i - x a) 0)

/-- Every uniform error budget is characterized by a single sharp inequality. -/
theorem shortfallSlack_le_iff (ε : ℝ) :
    shortfallSlack d x e y ≤ ε ↔
      ∀ t, e.expect (fun b ↦ max (t - y b) 0) ≤ d.expect (fun a ↦ max (t - x a) 0) + ε := by
  rw [shortfall_le_add_iff, shortfallSlack]
  rw [sup'_le_iff]
  simp only [mem_univ, forall_const, sub_le_iff_le_add']

/-- An atom of the first lottery witnesses the worst violation; it may have probability zero. -/
theorem shortfallSlack_attained :
    ∃ i, shortfallSlack d x e y =
      e.expect (fun b ↦ max (x i - y b) 0) - d.expect (fun a ↦ max (x i - x a) 0) := by
  unfold shortfallSlack
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' (s := (univ : Finset α))
    ⟨d.exists_pmf_pos.choose, mem_univ _⟩ (fun i ↦
      e.expect (fun b ↦ max (x i - y b) 0) - d.expect (fun a ↦ max (x i - x a) 0))
  exact ⟨i, hi⟩

/-- The first knot already gives a nonnegative gap. -/
theorem shortfallSlack_nonneg : 0 ≤ shortfallSlack d x e y := by
  have : Nonempty α := ⟨d.exists_pmf_pos.choose⟩
  obtain ⟨i, -, hi⟩ := exists_min_image univ x univ_nonempty
  have h := (shortfallSlack_le_iff d x e y _).mp le_rfl (x i)
  have hz : (fun a ↦ max (x i - x a) 0) = fun _ ↦ (0 : ℝ) :=
    funext fun a ↦ max_eq_right (sub_nonpos.mpr (hi a (mem_univ a)))
  rw [hz, expect_const, zero_add] at h
  exact (e.expect_nonneg _ fun _ ↦ le_max_right _ _).trans h

/-- Exact dominance is equivalent to zero minimum slack. -/
theorem shortfallSlack_eq_zero_iff :
    shortfallSlack d x e y = 0 ↔ IncreasingConcaveLE d x e y := by
  rw [le_antisymm_iff, and_iff_left (shortfallSlack_nonneg d x e y), shortfallSlack_le_iff]
  simp only [IncreasingConcaveLE, add_zero]

private theorem hinge_transfer (x' : α → ℝ) (t : ℝ) :
    d.expect (fun a ↦ max (t - x a) 0) ≤
      d.expect (fun a ↦ max (t - x' a) 0) + d.expect (fun a ↦ |x a - x' a|) := by
  rw [← expect_add]
  apply expect_mono
  intro a
  rw [Pi.add_apply]
  exact max_le (by linarith [le_max_left (t - x' a) 0, neg_le_abs (x a - x' a)])
    (add_nonneg (le_max_right _ _) (abs_nonneg _))

private theorem slack_transfer (x' : α → ℝ) (y' : β → ℝ) :
    shortfallSlack d x e y - shortfallSlack d x' e y' ≤
      d.expect (fun a ↦ |x a - x' a|) + e.expect (fun b ↦ |y b - y' b|) := by
  rw [sub_le_iff_le_add, shortfallSlack_le_iff]
  intro t
  have hx := hinge_transfer d x' x t
  simp only [abs_sub_comm (x' _) (x _)] at hx
  linarith [hinge_transfer e y y' t, (shortfallSlack_le_iff d x' e y' _).mp le_rfl t]

/-- Any pair of joint laws bounds the change in slack, even when all knots move.
Use the two coordinate projections on each coupling as the old and new payoffs. -/
theorem abs_shortfallSlack_sub_le (x' : α → ℝ) (y' : β → ℝ) :
    |shortfallSlack d x e y - shortfallSlack d x' e y'| ≤
      d.expect (fun a ↦ |x a - x' a|) + e.expect (fun b ↦ |y b - y' b|) := by
  refine abs_sub_le_iff.mpr ⟨slack_transfer d x e y x' y', ?_⟩
  simpa only [abs_sub_comm (x' _) (x _), abs_sub_comm (y' _) (y _)] using
    slack_transfer d x' e y' x y

/-- Pushing both lotteries forward preserves the certificate. -/
theorem shortfallSlack_map {γ δ : Type*} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
    (f : α → γ) (g : β → δ) (u : γ → ℝ) (v : δ → ℝ) :
    shortfallSlack (d.map f) u (e.map g) v = shortfallSlack d (u ∘ f) e (v ∘ g) := by
  apply le_antisymm
  · rw [shortfallSlack_le_iff]
    simp only [expect_map, Function.comp_def]
    exact (shortfallSlack_le_iff d (u ∘ f) e (v ∘ g) _).mp le_rfl
  · rw [shortfallSlack_le_iff]
    have h := (shortfallSlack_le_iff (d.map f) u (e.map g) v _).mp le_rfl
    simp only [expect_map, Function.comp_def] at h
    exact h

/-- Sure payoffs attain the positive part of their difference. Moving either sure
payoff while the first stays larger saturates the transport coefficient one. -/
theorem shortfallSlack_const (p q : ℝ) :
    shortfallSlack d (fun _ ↦ p) e (fun _ ↦ q) = max (p - q) 0 := by
  obtain ⟨i, hi⟩ := shortfallSlack_attained d (fun _ ↦ p) e (fun _ ↦ q)
  simpa only [expect_const, sub_self, max_self, sub_zero] using hi

end MathEconLib.Probability.FinDist
