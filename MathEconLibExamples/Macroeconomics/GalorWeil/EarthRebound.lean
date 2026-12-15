/-
Copyright (c) 2026 Victor H. Aguiar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Victor H. Aguiar
-/
module

public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthLimits
public import MathEconLibExamples.Macroeconomics.GalorWeil.EarthFamily

/-!
# Fertility rebound rules out permanent affluence under low skill challenges

If income remains at least two and the schooling challenge remains at most
one, household choice yields fertility three halves. Positive population then
exceeds the finite land stock's per-person threshold. Thus a permanently
positive land stock excludes this combination of eventual conditions.
-/

@[expose] public section
noncomputable section
namespace MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth

theorem no_permanent_affluence_of_low_challenge {r R₀ b : ℝ}
    {N z d : ℕ → ℝ} (_hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hR : 0 < R₀) (hR1 : R₀ ≤ 1) (hb : 0 < b)
    (hN : ∀ t, 0 < N t)
    (hnext : ∀ t, N (t + 1) = N t * births (z t) (d t))
    (hd : ∀ t, 0 ≤ d t) (hlow : ∃ T, ∀ t, T ≤ t → d t ≤ 1)
    (hsafe : ∀ t, 0 < stockPath r R₀ (fun i => b * N i) t) :
    ¬ ∃ T, ∀ t, T ≤ t → 2 ≤ z t := by
  rintro ⟨Tz, hz⟩
  obtain ⟨Td, hTd⟩ := hlow
  let T := max Tz Td
  have hstep (t : ℕ) : N (T + t + 1) = N (T + t) * (3 / 2) := by
    rw [hnext, births_eq (hz _ (by dsimp [T]; omega)) (hd _),
      replacement_low (hd _) (hTd _ (by dsimp [T]; omega))]
  have hlower (t : ℕ) : N T + (t : ℝ) * (N T / 2) ≤ N (T + t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht0 : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
      have hNT := hN T
      have hidx : T + (t + 1) = T + t + 1 := by omega
      rw [hidx, hstep, Nat.cast_add, Nat.cast_one]
      nlinarith [mul_nonneg ht0 hNT.le]
  have hhalf : 0 < N T / 2 := div_pos (hN T) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / b) / (N T / 2))
  have hkprod := (div_lt_iff₀ hhalf).mp hk
  have hlarge : 1 / b < N (T + k) := by linarith [hlower k, hN T]
  have hzero := stock_zero_after_population_threshold hr1 hR.le hR1
    (fun t => mul_nonneg hb.le (hN t).le) hb (fun _ => le_rfl) (T + k) hlarge
  exact (hsafe (T + k + 1)).ne' hzero

end MathEconLibExamples.Macroeconomics.GalorWeil.Ecology.Earth
end
