/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.PortfolioCover
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum

/-!
# The cost of indivisible projects

Price each obligation subject to the setup charges of its providers. The best
price bound pays for an optimal fractional cover. Buying whole projects can
cost arbitrarily more, but the number of providers per obligation bounds the loss.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover

open Optimization.FiniteLP Finset

variable {J W : Type*} [Fintype J] [Fintype W]
  {hits : J → W → Prop} [∀ j w, Decidable (hits j w)] {f : J → ℝ}

/-- A divisible purchase supplies at least one unit to each obligation. -/
def Fractional (hits : J → W → Prop) [∀ j w, Decidable (hits j w)] (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ w, 1 ≤ ∑ j with hits j w, x j

/-- Total value served by any one project fits its charge. -/
def Priced (hits : J → W → Prop) [∀ j w, Decidable (hits j w)] (f : J → ℝ)
    (v : W → ℝ) : Prop :=
  (∀ w, 0 ≤ v w) ∧ ∀ j, (∑ w with hits j w, v w) ≤ f j

private def incidence (hits : J → W → Prop) [∀ j w, Decidable (hits j w)] : Matrix J W ℝ :=
  Matrix.of fun j w => if hits j w then 1 else 0

omit [Fintype J] in
private theorem price_iff {v : W → ℝ} :
    Priced hits f v ↔ Feasible (incidence hits) f v := by
  simp [Priced, Feasible, incidence, Matrix.mulVec, dotProduct, ite_mul, sum_filter]

omit [Fintype W] in
private theorem purchase_iff {x : J → ℝ} :
    Fractional hits x ↔ Covers (incidence hits) (fun _ => 1) x := by
  simp [Fractional, Covers, incidence, Matrix.mulVec, dotProduct, ite_mul, sum_filter]

theorem Priced.le_fractional {v : W → ℝ} {x : J → ℝ} (hv : Priced hits f v)
    (hx : Fractional hits x) : ∑ w, v w ≤ dotProduct f x := by
  simpa [dotProduct] using weak (price_iff.mp hv) (purchase_iff.mp hx)

omit [Fintype J] in
theorem Priced.le_whole {v : W → ℝ} {s : Finset J} (hv : Priced hits f v)
    (hs : CoversAll univ hits s) : ∑ w, v w ≤ bill f s := by
  apply value_le_bill hs f v (fun w _ => hv.1 w)
  intro j _
  rw [← sum_filter]
  exact hv.2 j

/-- Both extrema are attained. Nonnegative charges allow a zero price system,
and serving every obligation bounds the price objective even with free projects. -/
theorem fractional_strong (hf : ∀ j, 0 ≤ f j) (h : CoversAll univ hits univ) :
    ∃ x v, Fractional hits x ∧ Priced hits f v ∧ dotProduct f x = ∑ w, v w := by
  have hz : Priced hits f (fun _ => 0) := ⟨fun _ => le_rfl, fun j => by simpa using hf j⟩
  obtain ⟨v, x, hv, hx, he⟩ := strong (c := fun _ => 1) (price_iff.mp hz)
    ⟨bill f univ, fun v hv => by simpa [dotProduct] using (price_iff.mpr hv).le_whole h⟩
  exact ⟨x, v, purchase_iff.mpr hx, price_iff.mpr hv, by simpa [dotProduct] using he.symm⟩

/-- Buy projects at or above the reciprocal frequency threshold. The bound
uses multiplication so a zero optimum needs no special case. -/
theorem round_fractional {x : J → ℝ} (hx : Fractional hits x) (hf : ∀ j, 0 ≤ f j)
    (k : ℕ) (hk : ∀ w, (univ.filter fun j => hits j w).card ≤ k) :
    ∃ s, CoversAll univ hits s ∧ bill f s ≤ k * dotProduct f x := by
  let s := univ.filter fun j => 1 ≤ (k : ℝ) * x j
  refine ⟨s, ?_, ?_⟩
  · intro w _
    let t := univ.filter fun j => hits j w
    have h : 1 ≤ ∑ j ∈ t, x j := hx.2 w
    have ht : t.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at h
      exact one_pos.not_ge h
    by_contra! hn
    have hlt : (∑ j ∈ t, (k : ℝ) * x j) < ∑ _j ∈ t, (1 : ℝ) := by
      apply sum_lt_sum_of_nonempty ht
      intro j hj
      exact lt_of_not_ge fun he => hn j (mem_filter.mpr ⟨mem_univ _, he⟩) (mem_filter.mp hj).2
    rw [← mul_sum, sum_const, nsmul_eq_mul, mul_one] at hlt
    have hc : (t.card : ℝ) ≤ k := by exact_mod_cast hk w
    exact hlt.not_ge (hc.trans (le_mul_of_one_le_right (by positivity) h))
  · unfold bill dotProduct
    rw [mul_sum]
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := s)
      (fun j => mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (hf j) (hx.1 j))))
    apply sum_le_sum
    intro j hj
    rw [mul_left_comm]
    exact le_mul_of_one_le_right (hf j) (mem_filter.mp hj).2

/-- The same prices bound every whole portfolio from below and certify
an attainable whole budget within the provider frequency factor. -/
theorem price_bounds (hf : ∀ j, 0 ≤ f j) (h : CoversAll univ hits univ)
    (k : ℕ) (hk : ∀ w, (univ.filter fun j => hits j w).card ≤ k) :
    ∃ v s, Priced hits f v ∧ CoversAll univ hits s ∧
      bill f s ≤ k * ∑ w, v w ∧ ∀ u, CoversAll univ hits u → (∑ w, v w) ≤ bill f u := by
  obtain ⟨x, v, hx, hv, he⟩ := fractional_strong hf h
  obtain ⟨s, hs, hb⟩ := round_fractional hx hf k hk
  rw [he] at hb
  exact ⟨v, s, hv, hs, hb, fun _ hu => hv.le_whole hu⟩

namespace Complete

variable {m k : ℕ}

/-- Each group of k projects is the full provider list of one obligation. -/
abbrev Group (m k : ℕ) := ↥(powersetCard k (univ : Finset (Fin m × Fin k)))

/-- A project serves precisely the groups containing it. -/
abbrev serves (j : Fin m × Fin k) (w : Group m k) : Prop := j ∈ w.val

theorem frequency (w : Group m k) : (univ.filter fun j => serves j w).card = k := by
  simpa [serves, filter_mem_eq_inter] using (mem_powersetCard.mp w.property).2

/-- Whole projects must leave fewer than k projects unselected. -/
theorem whole_iff (s : Finset (Fin m × Fin k)) :
    CoversAll univ serves s ↔ m * k < s.card + k := by
  have hc : sᶜ.card = m * k - s.card := by simp [card_compl]
  have hs : s.card ≤ m * k := by simpa using card_le_univ s
  constructor
  · intro h
    by_contra! hn
    obtain ⟨t, ht, he⟩ := exists_subset_card_eq (show k ≤ sᶜ.card by omega)
    obtain ⟨j, hj, hjt⟩ := h ⟨t, mem_powersetCard.mpr ⟨subset_univ _, he⟩⟩ (mem_univ _)
    exact mem_compl.mp (ht hjt) hj
  · intro h w _
    by_contra! hn
    have hw : w.val ⊆ sᶜ := fun j hj => mem_compl.mpr fun hjs => hn j hjs hj
    have hl := card_le_card hw
    rw [(mem_powersetCard.mp w.property).2] at hl
    omega

/-- Equal shares attain cost m. Summing over m disjoint groups proves optimality. -/
theorem divisible (hk : 0 < k) :
    Fractional (serves (m := m) (k := k)) (fun _ => 1 / k) ∧
      (∑ _ : Fin m × Fin k, (1 : ℝ) / k) = m ∧
      ∀ x : Fin m × Fin k → ℝ, Fractional serves x → (m : ℝ) ≤ ∑ j, x j := by
  have h : (k : ℝ) ≠ 0 := by positivity
  refine ⟨⟨fun _ => by positivity, fun w => ?_⟩, ?_, ?_⟩
  · rw [sum_const, frequency, nsmul_eq_mul, one_div, mul_inv_cancel₀ h]
  · simp [nsmul_eq_mul, h]
  · intro x hx
    rw [Fintype.sum_prod_type]
    calc
      (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        let t := ({i} : Finset (Fin m)) ×ˢ (univ : Finset (Fin k))
        have ht : t ∈ powersetCard k univ :=
          mem_powersetCard.mpr ⟨subset_univ _, by simp [t]⟩
        have hi := hx.2 ⟨t, ht⟩
        simp only [serves, filter_mem_eq_inter, univ_inter, t, sum_product, sum_singleton] at hi
        exact hi

/-- At unit charges the optimal whole bill is mk - k + 1. With fractional
cost m, this misses the frequency bound km by just k - 1 for every m. -/
theorem whole (hm : 0 < m) (hk : 0 < k) :
    ∃ s : Finset (Fin m × Fin k), CoversAll univ serves s ∧
      bill (fun _ => 1) s = ((m * k - k + 1 : ℕ) : ℝ) ∧
      ∀ u : Finset (Fin m × Fin k), CoversAll univ serves u →
        bill (fun _ => 1) s ≤ bill (fun _ => 1) u := by
  have hmk : k ≤ m * k := Nat.le_mul_of_pos_left _ hm
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show m * k - k + 1 ≤ (univ : Finset (Fin m × Fin k)).card by simp; omega)
  refine ⟨s, (whole_iff s).mpr (by omega), by simp [bill, hs], fun u hu => ?_⟩
  have h := (whole_iff u).mp hu
  simpa [bill] using (show s.card ≤ u.card by omega)

/-- No constant factor works without a frequency restriction. For any n, the
best price total is two, yet every whole cover costs strictly more than 2n. -/
theorem unbounded (n : ℕ) :
    ∃ v : Group 2 (2 * n + 1) → ℝ, Priced serves (fun _ => 1) v ∧
      (∑ w, v w) = 2 ∧
      ∀ s : Finset (Fin 2 × Fin (2 * n + 1)), CoversAll univ serves s →
        (n : ℝ) * (∑ w, v w) < bill (fun _ => 1) s := by
  let k := 2 * n + 1
  have hk : 0 < k := by omega
  have hall : CoversAll univ (serves (m := 2) (k := k)) univ :=
    (whole_iff _).mpr (by simp; omega)
  obtain ⟨x, v, hx, hv, he⟩ := fractional_strong (fun _ => zero_le_one) hall
  obtain ⟨hu, hu', hmin⟩ := divisible (m := 2) hk
  have hval : (∑ w, v w) = 2 := by
    apply le_antisymm
    · have h := hv.le_fractional hu
      simp only [dotProduct, one_mul] at h
      rw [hu'] at h
      exact_mod_cast h
    · rw [← he]
      simpa [dotProduct] using hmin x hx
  refine ⟨v, hv, hval, fun s hs => ?_⟩
  rw [hval]
  have hs' := (whole_iff s).mp hs
  simp only [bill, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show n * 2 < s.card by omega)

end Complete

end MathEconLib.Examples.PortfolioCover
