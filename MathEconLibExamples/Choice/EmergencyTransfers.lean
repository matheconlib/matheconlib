/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.BankUncertainty

/-!
# Emergency transfers between regional reserves

One stock per region is chosen before observing demand. After observation,
regions may transfer reserves at no loss, subject to caps on net imports.
The capital saving is the smaller of the pooling gain and the sum of usable
import limits. No probabilities or ordering on the stress menu are needed.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.EmergencyTransfers

open RobustBankCapital

variable {R S : Type*} [Fintype R]

/-- Signed net inflows conserve capital. A donor must still meet local demand. -/
def canFund (stock cap demand : R → ℝ) : Prop :=
  ∃ t : R → ℝ, (∑ r, t r) = 0 ∧ t ≤ cap ∧ demand ≤ stock + t

/-- A total resource check and one import check per region suffice.
Distribute any unused stock in proportion to remaining slack. -/
theorem canFund_iff (stock cap demand : R → ℝ) (hc : ∀ r, 0 ≤ cap r) :
    canFund stock cap demand ↔
      (∑ r, demand r) ≤ ∑ r, stock r ∧ demand ≤ stock + cap := by
  constructor
  · rintro ⟨t, balance, limit, cover⟩
    have h := Finset.sum_le_sum (s := Finset.univ) fun r _ => cover r
    simp only [Pi.add_apply, Finset.sum_add_distrib, balance, add_zero] at h
    exact ⟨h, fun r => (cover r).trans (add_le_add_right (limit r) _)⟩
  rintro ⟨total, localCap⟩
  let slack := fun r => stock r + cap r - demand r
  let extra := (∑ r, stock r) - ∑ r, demand r
  have hn : 0 ≤ extra := sub_nonneg.mpr total
  have hs (r) : 0 ≤ slack r := sub_nonneg.mpr (localCap r)
  have bound : extra ≤ ∑ r, slack r := by
    simp only [extra, slack, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ => hc r]
  let a := extra / ∑ r, slack r
  have ha : 0 ≤ a := div_nonneg hn (hn.trans bound)
  have hb : a ≤ 1 := div_le_one_of_le₀ bound (hn.trans bound)
  have distribute : a * ∑ r, slack r = extra := by
    by_cases h : ∑ r, slack r = 0
    · rw [h, mul_zero]
      exact le_antisymm hn (bound.trans h.le)
    exact div_mul_cancel₀ _ h
  refine ⟨fun r => demand r - stock r + a * slack r, ?_, fun r => ?_, fun r => ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, distribute]
    unfold extra
    linarith
  · have h := mul_le_of_le_one_left (hs r) hb
    unfold slack at h ⊢
    linarith
  · simp only [Pi.add_apply]
    linarith [mul_nonneg ha (hs r)]

variable [Fintype S] [Nonempty S] (d : S → R → ℝ)

/-- Capital required if the entire stock is mobile. -/
def pooled : ℝ := Finset.univ.sup' Finset.univ_nonempty fun s => ∑ r, d s r

/-- Larger of the pooled cost and the sum of unavoidable local holdings. -/
def cost (cap : R → ℝ) : ℝ :=
  max (pooled d) (∑ r, max 0 (peak d r - cap r))

/-- Exact minimum including attainment with nonnegative initial stocks. -/
theorem cost_le_iff [Nonempty R] (cap : R → ℝ) (hc : ∀ r, 0 ≤ cap r) (B : ℝ) :
    cost d cap ≤ B ↔ ∃ b : R → ℝ, (∀ r, 0 ≤ b r) ∧ (∑ r, b r) ≤ B ∧
      ∀ s, canFund b cap (d s) := by
  classical
  let m := fun r => max 0 (peak d r - cap r)
  constructor
  · intro h
    obtain ⟨pool, floor⟩ := max_le_iff.mp h
    let u := Classical.arbitrary R
    let b := fun r => m r + if r = u then B - ∑ j, m j else 0
    have lower (r) : m r ≤ b r := by
      unfold b
      exact le_add_of_nonneg_right (by split <;> first | exact sub_nonneg.mpr floor | exact le_rfl)
    have sum : ∑ r, b r = B := by
      simp [b, Finset.sum_add_distrib]
    refine ⟨b, fun r => (le_max_left _ _).trans (lower r), sum.le, fun s =>
      (canFund_iff _ _ _ hc).mpr ⟨?_, fun r => ?_⟩⟩
    · rw [sum]
      exact (Finset.le_sup' (fun t => ∑ r, d t r) (Finset.mem_univ s)).trans pool
    · exact (le_peak d s r).trans (sub_le_iff_le_add.mp ((le_max_right _ _).trans (lower r)))
  · rintro ⟨b, nn, budget, ok⟩
    have h (s) := (canFund_iff _ _ _ hc).mp (ok s)
    refine max_le (Finset.sup'_le _ _ fun s _ => (h s).1.trans budget)
      ((Finset.sum_le_sum fun r _ => max_le (nn r) ?_).trans budget)
    obtain ⟨s, eq⟩ := peak_eq d r
    rw [eq]
    exact sub_le_iff_le_add.mpr ((h s).2 r)

/-- Relative to immobile regional stocks, usable import limits save one unit
per unit of capacity until the pooled budget binds. -/
theorem saving (hd : ∀ s r, 0 ≤ d s r) (cap : R → ℝ) :
    cost d 0 - cost d cap =
      min ((∑ r, peak d r) - pooled d) (∑ r, min (peak d r) (cap r)) := by
  have nn (r) : 0 ≤ peak d r := (hd (Classical.arbitrary S) r).trans (le_peak d _ r)
  have pool : pooled d ≤ ∑ r, peak d r :=
    Finset.sup'_le _ _ fun s _ => Finset.sum_le_sum fun r _ => le_peak d s r
  have zero : cost d 0 = ∑ r, peak d r := by
    simp [cost, max_eq_right pool, max_eq_right (nn _)]
  have split (r) : max 0 (peak d r - cap r) = peak d r - min (peak d r) (cap r) := by
    grind
  rw [zero, cost, show (∑ r, max 0 (peak d r - cap r)) =
    ∑ r, (peak d r - min (peak d r) (cap r)) from Finset.sum_congr rfl fun r _ => split r,
    Finset.sum_sub_distrib]
  grind

end MathEconLib.Examples.Choice.EmergencyTransfers
