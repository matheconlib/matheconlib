/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.StudyDisplacement
public import MathEconLibExamples.Choice.HouseholdLiquidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Development finance across independent programs

The donor pays part of a quoted invoice. Only the unpaid amount enters
domestic welfare and the domestic capital budget. The service program
has separate projects and receipts. The two programs share donor funds.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.DevelopmentFinance

open Finset Probability Optimization Optimization.ServiceCover Optimization.SharedStudy
  Optimization.StudyDisplacement PortfolioCover

/-- The donor may pay up to the invoice and leave budget unspent. -/
def Sponsor (P : ℝ → Prop) (q D : ℝ) : Prop :=
  ∃ z : ℝ, 0 ≤ z ∧ z ≤ q ∧ z ≤ D ∧ P (q - z)

/-- The minimum transfer is the positive part of the domestic shortfall. -/
theorem sponsor_iff {P : ℝ → Prop} {q k : ℝ} (hq : 0 ≤ q) (hk : 0 ≤ k)
    (hp : ∀ p, P p ↔ p ≤ k) (D : ℝ) :
    Sponsor P q D ↔ max 0 (q - k) ≤ D := by
  constructor
  · rintro ⟨z, hz, _, hd, he⟩
    exact max_le (hz.trans hd) (by linarith [(hp _).mp he])
  · intro hd
    exact ⟨_, le_max_left _ _, max_le hq (by linarith), hd,
      (hp _).mpr (by linarith [le_max_right (0 : ℝ) (q - k)])⟩

/-- Two independent programs must share the appropriation. -/
def Joint (P Q : ℝ → Prop) (D : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ D ∧ P x ∧ Q y

/-- At the minimum the component budgets themselves give an allocation. -/
theorem joint_iff {P Q : ℝ → Prop} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ x, P x ↔ a ≤ x) (hq : ∀ y, Q y ↔ b ≤ y) (D : ℝ) :
    Joint P Q D ↔ a + b ≤ D := by
  constructor
  · rintro ⟨x, y, _, _, hd, hx, hy⟩
    exact (add_le_add ((hp x).mp hx) ((hq y).mp hy)).trans hd
  · exact fun hd => ⟨a, b, ha, hb, hd, (hp a).mpr le_rfl, (hq b).mpr le_rfl⟩

variable {I T : Type*} [Fintype T] (π : FinDist T) (g : T → I → ℝ) (c : I → ℝ)
  {F : Finset (Finset I)} (h : F.Nonempty) (B : ℝ)

/-- Support a worthwhile study, allowing some loss of informed value. -/
theorem worthwhile_iff (hB : ∀ s ∈ F, cost c s ≤ B) {q : ℝ} (hq : 0 ≤ q) (D : ℝ) :
    Sponsor (Pays π g c h B) q D ↔ max 0 (q - threshold π g c h B) ≤ D :=
  sponsor_iff hq (threshold_nonneg π g c h B hB) (pays_iff π g c h B) D

/-- An expected-value optimum fitting a common ceiling in every report. -/
def Preserves (r : ℝ) : Prop :=
  ∃ b : T → Finset I, (∀ t, b t ∈ F ∧ cost c (b t) ≤ r) ∧
    π.expect (fun t ↦ ∑ i ∈ b t, (g t i - c i)) = π.expect (fun t ↦ best c h (g t))

/-- The cheapest ceiling supporting an optimal policy is an actual bill.
Ties and null reports are allowed. -/
theorem least_ceiling :
    ∃ s ∈ F, ∀ r, Preserves π g c h r ↔ cost c s ≤ r := by
  classical
  have hn : (univ : Finset T).Nonempty := by
    by_contra he
    have hz := π.sum_one
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hz
    exact zero_ne_one hz
  let A := F.filter fun s => Preserves π g c h (cost c s)
  have ha : A.Nonempty := by
    obtain ⟨b, hb, he⟩ := (informed_optimum π g c h).1
    obtain ⟨t, _, ht⟩ := univ.exists_max_image (fun u => cost c (b u)) hn
    exact ⟨b t, mem_filter.mpr ⟨hb t, b, fun u => ⟨hb u, ht u (mem_univ _)⟩, he⟩⟩
  obtain ⟨s, hs, hm⟩ := A.exists_min_image (cost c) ha
  obtain ⟨hf, b, hb, he⟩ := mem_filter.mp hs
  refine ⟨s, hf, fun r => ⟨?_, ?_⟩⟩
  · rintro ⟨d, hd, hv⟩
    obtain ⟨t, _, ht⟩ := univ.exists_max_image (fun u => cost c (d u)) hn
    exact (hm (d t) (mem_filter.mpr ⟨(hd t).1, d,
      fun u => ⟨(hd u).1, ht u (mem_univ _)⟩, hv⟩)).trans (hd t).2
  · exact fun hr => ⟨b, fun t => ⟨(hb t).1, (hb t).2.trans hr⟩, he⟩

/-- A full-value policy must also recover the domestic contribution. -/
def Restore (p : ℝ) : Prop :=
  Preserves π g c h (B - p) ∧ p ≤ fee π g c h

/-- The donor covers the larger of the economic and construction shortfalls. -/
theorem restoration (hB : ∀ s ∈ F, cost c s ≤ B) :
    ∃ s ∈ F, (∀ r, Preserves π g c h r ↔ cost c s ≤ r) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ D, Sponsor (Restore π g c h B) q D ↔
        max 0 (max (q - fee π g c h) (q + cost c s - B)) ≤ D := by
  obtain ⟨s, hs, hr⟩ := least_ceiling π g c h
  refine ⟨s, hs, hr, fun q hq D => ?_⟩
  have hp : ∀ p, Restore π g c h B p ↔ p ≤ min (fee π g c h) (B - cost c s) := by
    intro p
    rw [Restore, hr, le_min_iff, and_comm]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  rw [sponsor_iff hq (le_min (fee_nonneg π g c h) (sub_nonneg.mpr (hB s hs))) hp,
    max_le_iff, max_le_iff, max_le_iff, sub_le_comm, le_min_iff]
  exact and_congr_right fun _ => and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)

/-- The same funded policy witnesses domestic participation. -/
theorem restore_pays {p : ℝ} (hp : Restore π g c h B p) : Pays π g c h B p := by
  obtain ⟨⟨b, hb, he⟩, hu⟩ := hp
  refine ⟨b, fun t => ⟨(hb t).1, le_sub_iff_add_le.mp (hb t).2⟩, ?_⟩
  unfold fee at hu
  rw [he]
  linarith

/-- One donor appropriation covers research, indivisibility and household
liquidity. The same witnesses work at every quote and donor budget. -/
theorem development_budget (hB : ∀ s ∈ F, cost c s ≤ B)
    {J W : Type*} [Fintype J] [Fintype W] {hits : J → W → Prop}
    [∀ j w, Decidable (hits j w)] {f : J → ℝ} {a : W → ℝ}
    (hf : ∀ j, 0 ≤ f j) (ha : ∀ w, 0 ≤ a w) (hall : CoversAll univ hits univ) :
    ∃ s x v p, CoversAll univ hits s ∧ Fractional hits x ∧ LiquidityPrices hits f a v p ∧
      (∀ t, CoversAll univ hits t → bill f s ≤ bill f t) ∧
      (∀ y, Fractional hits y → dotProduct f x ≤ dotProduct f y) ∧
      0 ≤ bill f s - dotProduct f x ∧ 0 ≤ dotProduct f x - (∑ w, v w) ∧
      ∀ q : ℝ, 0 ≤ q → ∀ D,
        Joint (Sponsor (Pays π g c h B) q) (AffordableGrant hits f a) D ↔
          max 0 (q - threshold π g c h B) +
            ((bill f s - dotProduct f x) + (dotProduct f x - ∑ w, v w)) ≤ D := by
  obtain ⟨s, x, v, p, hs, hx, hp, hm, hl, hi, hv, _, hd⟩ := grant_decomposition hf ha hall
  exact ⟨s, x, v, p, hs, hx, hp, hm, hl, hi, hv, fun _ hq =>
    joint_iff (le_max_left _ _) (add_nonneg hi hv) (worthwhile_iff π g c h B hB hq) hd⟩

/-- A donor selects whole programs. Allocations outside the chosen set
are zero. Each program has an independent minimum financing requirement. -/
def Financed {K : Type*} (P : K → ℝ → Prop) (S : Finset K) (D : ℝ) : Prop :=
  ∃ z : K → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i ∉ S, z i = 0) ∧
    (∑ i ∈ S, z i) ≤ D ∧ ∀ i ∈ S, P i (z i)

/-- Funding a chosen set costs exactly the sum of its individual minima. -/
theorem financed_iff {K : Type*} {P : K → ℝ → Prop} {m : K → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i x, P i x ↔ m i ≤ x) (S : Finset K) (D : ℝ) :
    Financed P S D ↔ (∑ i ∈ S, m i) ≤ D := by
  classical
  constructor
  · rintro ⟨z, _, _, hd, hz⟩
    exact (sum_le_sum fun i hi => (hp i _).mp (hz i hi)).trans hd
  · intro hd
    refine ⟨fun i => if i ∈ S then m i else 0, fun i => ?_, fun i hi => ite_eq_right hi, ?_, ?_⟩
    · dsimp only
      split
      · exact hm i
      · exact le_rfl
    · exact le_trans (sum_le_sum (fun i hi => le_of_eq (ite_eq_left hi))) hd
    · intro i hi
      dsimp only
      rw [ite_eq_left hi]
      exact (hp i _).mpr le_rfl

/-- Exact reduction to finite portfolio selection with arbitrary set welfare.
An optimal portfolio and a feasible allocation exist even at zero budget. -/
theorem optimal_allocation {K : Type*} [Finite K] {P : K → ℝ → Prop} {m : K → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hp : ∀ i x, P i x ↔ m i ≤ x)
    (w : Finset K → ℝ) {D : ℝ} (hd : 0 ≤ D) :
    ∃ S, Financed P S D ∧ ∀ R, (∑ i ∈ R, m i) ≤ D → w R ≤ w S := by
  classical
  let := Fintype.ofFinite K
  let A := univ.powerset.filter fun S => (∑ i ∈ S, m i) ≤ D
  have ha : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simpa using hd⟩⟩
  obtain ⟨S, hs, hw⟩ := A.exists_max_image w ha
  exact ⟨S, (financed_iff hm hp S D).mpr (mem_filter.mp hs).2,
    fun R hr => hw R (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hr⟩)⟩

end MathEconLib.Examples.DevelopmentFinance

/-! ## A smaller project permits participation but loses informed value -/

namespace MathEconLib.Examples.DevelopmentFinance.Cliff
open MathEconLib.Probability MathEconLib.Optimization.SharedStudy
open MathEconLib.Optimization.ServiceCover MathEconLib.Optimization.StudyDisplacement
open MathEconLib.Examples.DevelopmentFinance

private def menu : Finset (Finset Bool) := {{true}, {false}, ∅}
private def c (i : Bool) : ℝ := if i then 8 else 4
private def g (t i : Bool) : ℝ := if t then (if i then 16 else 10) else 0
private theorem available : menu.Nonempty := by simp [menu]
private theorem best_eq (z : Bool → ℝ) :
    best c available z = max (z true - 8) (max (z false - 4) 0) := by
  unfold best menu
  rw [Finset.sup'_insert (by simp), Finset.sup'_insert (by simp), Finset.sup'_singleton]
  simp [c]

private theorem fits : ∀ s ∈ menu, cost c s ≤ 8 := by
  norm_num [menu, cost, c]

private theorem small : Pays FinDist.uniform g c available 8 2 := by
  refine ⟨fun t => if t then {false} else ∅, fun t => ?_, ?_⟩
  · cases t <;> norm_num [menu, cost, c]
  · norm_num [best_eq, prior, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool, g, c]

private theorem ceiling (r : ℝ) (hr : Preserves FinDist.uniform g c available r) :
    8 ≤ r := by
  by_contra! h
  obtain ⟨b, hb, he⟩ := hr
  have short (t : Bool) : b t = {false} ∨ b t = ∅ := by
    obtain ⟨hm, hc⟩ := hb t
    simp only [menu, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · rw [hm, cost, Finset.sum_singleton] at hc
      exact (h.not_ge (show (8 : ℝ) ≤ r from hc)).elim
    · exact hm
  rcases short true with ht | ht <;> rcases short false with hf | hf <;>
    norm_num [best_eq, FinDist.expect_eq_sum, Fintype.sum_bool, Fintype.card_bool,
      ht, hf, g, c] at he

/-- At quote 2 the small project breaks even without assistance. -/
private theorem participation (D : ℝ) :
    Sponsor (Pays FinDist.uniform g c available 8) 2 D ↔ 0 ≤ D := by
  constructor
  · rintro ⟨_, hz, _, hd, _⟩
    exact hz.trans hd
  · exact fun hd => ⟨0, le_rfl, by norm_num, hd, by simpa using small⟩

/-- Preserving the full informed optimum requires the entire invoice. -/
private theorem full (D : ℝ) :
    Sponsor (Restore FinDist.uniform g c available 8) 2 D ↔ 2 ≤ D := by
  obtain ⟨s, hs, hr, hd⟩ := restoration FinDist.uniform g c available 8 fits
  have hc := le_antisymm (fits s hs) (ceiling _ ((hr _).mpr le_rfl))
  rw [hd 2 (by norm_num), hc]
  have hn := fee_nonneg FinDist.uniform g c available
  rw [show (2 : ℝ) + 8 - 8 = 2 by norm_num,
    max_eq_right (by linarith : 2 - fee FinDist.uniform g c available ≤ 2)]
  norm_num
end MathEconLib.Examples.DevelopmentFinance.Cliff
