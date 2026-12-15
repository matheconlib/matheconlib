/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.Regeneration
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring

/-!
# A separate renewable land, water, and food requirement

Population L imposes pressure b L on its own normalized renewable stock.
A uniform population ceiling preserves a stock floor of one half when its
pressure is at most maximal renewal. A limiting pressure strictly above
maximal renewal exhausts the stock in finite time.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

theorem land_safe {r R₀ b M : ℝ} {L : ℕ → ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hR : 1 / 2 ≤ R₀) (hR1 : R₀ ≤ 1)
    (hb : 0 ≤ b) (hL : ∀ t, 0 ≤ L t) (hM : ∀ t, L t ≤ M)
    (hcap : b * M ≤ r / 4) :
    ∀ t, 1 / 2 ≤ stockPath r R₀ (fun i => b * L i) t := by
  have hinvariant : ∀ t, 1 / 2 ≤ stockPath r R₀ (fun i => b * L i) t ∧
      stockPath r R₀ (fun i => b * L i) t ≤ 1 := by
    intro t
    induction t with
    | zero => exact ⟨hR, hR1⟩
    | succ t ih =>
      apply stock_bounds hr hr1 (by norm_num) ih.1 ih.2 (mul_nonneg hb (hL t))
      have hpress := (mul_le_mul_of_nonneg_left (hM t) hb).trans hcap
      dsimp [renewal]
      linarith
  exact fun t => (hinvariant t).1

private theorem stockPath_shift (r R₀ : ℝ) (D : ℕ → ℝ) (n t : ℕ) :
    stockPath r (stockPath r R₀ D n) (fun j => D (n + j)) t =
      stockPath r R₀ D (n + t) := by
  induction t with
  | zero => simp [stockPath]
  | succ t ih =>
    simp only [stockPath, ih]
    rfl

theorem land_overload {r R₀ b K : ℝ} {L : ℕ → ℝ}
    (hr : 0 ≤ r) (_hr1 : r ≤ 1) (hR : 0 < R₀) (_hR1 : R₀ ≤ 1)
    (hb : 0 < b) (_hL : ∀ t, 0 ≤ L t)
    (ht : Filter.Tendsto L Filter.atTop (nhds K)) (hbad : r / 4 < b * K) :
    ∃ t, stockPath r R₀ (fun i => b * L i) t = 0 := by
  let D := (r / 4 + b * K) / 2
  have hD : r / 4 < D := by dsimp [D]; linarith
  have hDK : D / b < K := (div_lt_iff₀ hb).mpr (by dsimp [D]; nlinarith)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (ht.eventually_const_lt hDK)
  have htail : ∀ t, D ≤ b * L (n + t) := by
    intro t
    have hh := hn (n + t) (Nat.le_add_right n t)
    have hp := (div_lt_iff₀ hb).mp hh
    nlinarith
  have hstock := stockPath_nonneg (r := r) (pressure := fun i => b * L i) hR.le n
  have hcapacity : capacity r (stockPath r R₀ (fun i => b * L i) n) ≤ r / 4 := by
    unfold capacity renewal
    nlinarith [mul_nonneg hr
      (sq_nonneg (min (stockPath r R₀ (fun i => b * L i) n) (1 / 2) - 1 / 2))]
  obtain ⟨t, htzero⟩ := finite_failure_of_overshoot hr hstock
    (hcapacity.trans_lt hD) htail
  refine ⟨n + t, ?_⟩
  simpa only [stockPath_shift] using htzero

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
