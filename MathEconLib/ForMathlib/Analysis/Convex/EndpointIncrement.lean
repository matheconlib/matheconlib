/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Sharp bounded increments of a monotone convex curve

The endpoint bound abstracts the supporting-line argument in
EnergyLib's `tests/MeteredPump.lean`, revision
32ae560027c6d28ccc5d4ffa67fe594bdb95261b (0BSD, Sven Hardy Benson).
Here ordinary interval convexity replaces global supporting lines.
The proof is an independent two-point interpolation argument.
AI-assisted formalization.
-/

@[expose] public section

/-- The largest increase of a monotone convex curve over a step of length at most
`δ` in `[0,G]` occurs at the right endpoint. -/
theorem ConvexOn.sub_le_endpoint_increment {F : ℝ → ℝ} {G δ a b : ℝ}
    (hcv : ConvexOn ℝ (Set.Icc 0 G) F)
    (hm : MonotoneOn F (Set.Icc 0 G))
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ G)
    (hstep : b - a ≤ δ) :
    F b - F a ≤ F G - F (max 0 (G - δ)) := by
  let u := max 0 (G - δ)
  change F b - F a ≤ F G - F u
  have hG : 0 ≤ G := ha.trans (hab.trans hb)
  have hu0 : 0 ≤ u := le_max_left _ _
  have huG : u ≤ G := max_le hG (sub_le_self _ hδ)
  have ham : a ∈ Set.Icc 0 G := ⟨ha, hab.trans hb⟩
  have hbm : b ∈ Set.Icc 0 G := ⟨ha.trans hab, hb⟩
  have hGm : G ∈ Set.Icc 0 G := ⟨hG, le_rfl⟩
  have hum : u ∈ Set.Icc 0 G := ⟨hu0, huG⟩
  rcases le_total u a with h | h
  · exact sub_le_sub (hm hbm hGm hb) (hm hum ham h)
  have hlen : b - a ≤ G - u := by
    dsimp [u]
    rcases le_total (G - δ) 0 with e | e
    · rw [max_eq_left e]
      linarith
    · rw [max_eq_right e]
      linarith
  let v := G - u + a
  have hbv : b ≤ v := by dsimp [v]; linarith
  have hvG : v ≤ G := by dsimp [v]; linarith
  have hvm : v ∈ Set.Icc 0 G := ⟨hbm.1.trans hbv, hvG⟩
  have hv := hm hbm hvm hbv
  by_cases hag : a = G
  · have hba : b = a := le_antisymm (by linarith) hab
    rw [hba, sub_self]
    exact sub_nonneg.mpr (hm hum hGm huG)
  have hD : 0 < G - a := sub_pos.mpr (lt_of_le_of_ne ham.2 hag)
  let t := (u - a) / (G - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) hD.le
  have ht1 : t ≤ 1 := (div_le_one hD).2 (by linarith)
  have ht : t * (G - a) = u - a := div_mul_cancel₀ _ hD.ne'
  have h1 : (1 - t) * a + t * G = u := by nlinarith only [ht]
  have h2 : t * a + (1 - t) * G = v := by
    dsimp [v]
    nlinarith only [ht]
  have hsum : 1 - t + t = 1 := by linarith
  have hsum' : t + (1 - t) = 1 := by linarith
  have hU := hcv.2 ham hGm (sub_nonneg.mpr ht1) ht0 hsum
  have hV := hcv.2 ham hGm ht0 (sub_nonneg.mpr ht1) hsum'
  simp only [smul_eq_mul, h1] at hU
  simp only [smul_eq_mul, h2] at hV
  linarith only [hU, hV, hv]

/-- The rightmost allowed interval is feasible, including a zero step or a step
longer than the whole domain. This makes the preceding bound an exact maximum. -/
theorem ConvexOn.endpoint_increment_le_iff {F : ℝ → ℝ} {G δ W : ℝ}
    (hcv : ConvexOn ℝ (Set.Icc 0 G) F)
    (hm : MonotoneOn F (Set.Icc 0 G))
    (hG : 0 ≤ G) (hδ : 0 ≤ δ) :
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ G → b - a ≤ δ → F b - F a ≤ W) ↔
      F G - F (max 0 (G - δ)) ≤ W := by
  constructor
  · intro h
    exact h _ G (le_max_left _ _) (max_le hG (sub_le_self _ hδ)) le_rfl
      (by linarith [le_max_right (0 : ℝ) (G - δ)])
  · intro h a b ha hab hb hstep
    exact (hcv.sub_le_endpoint_increment hm hδ ha hab hb hstep).trans h
