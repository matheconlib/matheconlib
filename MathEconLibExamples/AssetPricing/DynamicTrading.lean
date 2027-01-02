/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathEconLib.ForMathlib.Analysis.Convex.PositiveValuation
public import MathEconLib.Probability.FinDist.ConditionalExpect
public import Mathlib.LinearAlgebra.Prod

import MathEconLib.Probability.FinDist.Instruments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trading on information in a finite market

Index discounted gains by `i` (for example a date and a security). A trader chooses the
holding for `i` from the signal `s i` seen before that gain is realized. In a tree these
signals are the current nodes and `g i` is the next discounted price increment. A bank account
has constant discounted value one. Positions are unrestricted.

The first and second fundamental theorems for this trading rule follow from the two linear
factorization results. The pricing law gives mean zero to each increment tested against every
function of the current signal. In particular the conditional mean is zero at each node of
positive mass. We work on terminal scenarios with full support.

## References

* Hans Föllmer and Alexander Schied (2004), [Stochastic Finance](https://doi.org/10.1515/9783110212075),
  2nd ed., §§5.2 and 5.4 on martingale measures and completeness. We use a finite signal
  description of predictable trading.
* Compare Raphael Coelho (2026), the
  [finite second FTAP](https://github.com/formal-applied-math/formal-mathfin/blob/d7c8deb458c919c6bb7320b59455c94caaecd115/MathFin/Pricing/FTAP/FTAPComplete.lean)
  in formal-mathfin. Here the information is encoded by signals and a trade can correspond
  to any date and asset.
-/

@[expose] public section

open MathEconLib.Probability

namespace MathEconLib.Examples.DynamicTrading

variable {I S Ω : Type*} [Fintype I] (s : I → Ω → S) (g : I → Ω → ℝ)

/-- Terminal gains from signal-dependent positions at zero initial cost. -/
noncomputable def gains (h : I → S → ℝ) (ω : Ω) : ℝ := ∑ i, h i (s i ω) * g i ω

/-- Terminal wealth is initial cash plus cumulative discounted gains. -/
noncomputable def wealth : (ℝ × (I → S → ℝ)) →ₗ[ℝ] (Ω → ℝ) where
  toFun p ω := p.1 + gains s g p.2 ω
  map_add' p q := by
    ext ω
    simp only [gains, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  map_smul' a p := by
    ext ω
    simp [gains, mul_add, Finset.mul_sum, mul_assoc]

private theorem noArb_iff [Nonempty Ω] :
    (∀ h, 0 ≤ gains s g h → gains s g h = 0) ↔
      ∀ p : ℝ × (I → S → ℝ), p.1 ≤ 0 → 0 ≤ wealth s g p → p.1 = 0 ∧ wealth s g p = 0 := by
  constructor
  · rintro h ⟨a, z⟩ ha hp
    change a ≤ 0 at ha
    have hx (ω : Ω) : 0 ≤ a + gains s g z ω := hp ω
    have hz := h z (fun ω ↦ (hx ω).trans (add_le_of_nonpos_left ha))
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    have he : a = 0 := le_antisymm ha (by simpa [hz] using hx ω)
    refine ⟨he, funext fun w ↦ ?_⟩
    change a + gains s g z w = 0
    simp [he, hz]
  · intro h z hz
    have hx : 0 ≤ wealth s g (0, z) := fun ω ↦ by
      change 0 ≤ (0 : ℝ) + gains s g z ω
      simpa using (show 0 ≤ gains s g z ω from hz ω)
    have he := (h (0, z) le_rfl hx).2
    exact funext fun ω ↦ (zero_add _).symm.trans (congrFun he ω)

variable [Fintype Ω]

private theorem valuation_iff (q : Ω → ℝ) :
    (∀ p : ℝ × (I → S → ℝ), p.1 = q ⬝ᵥ wealth s g p) ↔
      (∑ ω, q ω) = 1 ∧ ∀ i (z : S → ℝ), (∑ ω, q ω * (z (s i ω) * g i ω)) = 0 := by
  classical
  have hsum (a : ℝ) (h : I → S → ℝ) :
      q ⬝ᵥ wealth s g (a, h) =
        (∑ ω, q ω) * a + ∑ i, ∑ ω, q ω * (h i (s i ω) * g i ω) := by
    simp only [dotProduct, wealth, LinearMap.coe_mk, AddHom.coe_mk, gains, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun ω i ↦ q ω * (h i (s i ω) * g i ω))]
  constructor
  · intro h
    constructor
    · simpa [hsum] using (h (1, 0)).symm
    · intro i z
      have he := (h (0, Pi.single i z)).symm
      rw [hsum, Finset.sum_eq_single i] at he
      · simpa using he
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
  · rintro ⟨hq, he⟩ ⟨a, h⟩
    rw [hsum]
    simp [hq, he]

/-- **First FTAP for signal-dependent trading.** A nonnegative trading gain must vanish
iff there is a full-support probability giving zero mean to all conditional trades. -/
theorem noArbitrage_iff_exists [Nonempty Ω] :
    (∀ h, 0 ≤ gains s g h → gains s g h = 0) ↔
      ∃ d : FinDist Ω, (∀ ω, 0 < d ω) ∧
        ∀ i (z : S → ℝ), d.expect (fun ω ↦ z (s i ω) * g i ω) = 0 := by
  let c := LinearMap.fst ℝ ℝ (I → S → ℝ)
  rw [noArb_iff]
  change (∀ p, c p ≤ 0 → 0 ≤ wealth s g p → c p = 0 ∧ wealth s g p = 0) ↔ _
  rw [← c.exists_pos_dotProduct_comp_iff]
  constructor
  · rintro ⟨q, hq, hv⟩
    obtain ⟨hs, he⟩ := (valuation_iff s g q).mp hv
    exact ⟨⟨q, fun ω ↦ (hq ω).le, hs⟩, hq, he⟩
  · rintro ⟨d, hd, he⟩
    exact ⟨d.pmf, hd, (valuation_iff s g _).mpr ⟨d.sum_one, he⟩⟩

/-- **Second FTAP for signal-dependent trading.** Under no arbitrage, uniqueness of
the full-support law is equivalent to replication of every terminal cash flow. -/
theorem existsUnique_iff_surjective [Nonempty Ω]
    (hna : ∀ h, 0 ≤ gains s g h → gains s g h = 0) :
    (∃! d : FinDist Ω, (∀ ω, 0 < d ω) ∧
        ∀ i (z : S → ℝ), d.expect (fun ω ↦ z (s i ω) * g i ω) = 0) ↔
      Function.Surjective (wealth s g) := by
  let c := LinearMap.fst ℝ ℝ (I → S → ℝ)
  rw [← c.existsUnique_pos_dotProduct_comp_iff _ ((noArb_iff s g).mp hna)]
  constructor
  · rintro ⟨d, ⟨hd, he⟩, hu⟩
    refine ⟨d.pmf, ⟨hd, (valuation_iff s g _).mpr ⟨d.sum_one, he⟩⟩, ?_⟩
    rintro q ⟨hq, hv⟩
    obtain ⟨hs, hz⟩ := (valuation_iff s g q).mp hv
    exact congrArg Subtype.val (hu ⟨q, fun ω ↦ (hq ω).le, hs⟩ ⟨hq, hz⟩)
  · rintro ⟨q, ⟨hq, hv⟩, hu⟩
    obtain ⟨hs, hz⟩ := (valuation_iff s g q).mp hv
    refine ⟨⟨q, fun ω ↦ (hq ω).le, hs⟩, ⟨hq, hz⟩, ?_⟩
    rintro d ⟨hd, he⟩
    exact Subtype.ext (hu d.pmf ⟨hd, (valuation_iff s g _).mpr ⟨d.sum_one, he⟩⟩)

omit [Fintype I] in
/-- Testing against the indicator of a node shows conditional fairness there.
No restriction is imposed on the conditional law at an impossible signal. -/
theorem conditional_mean_zero [DecidableEq S] (d : FinDist Ω)
    (h : ∀ i (z : S → ℝ), d.expect (fun ω ↦ z (s i ω) * g i ω) = 0)
    (i : I) (a : S) (ha : 0 < d.probEvent {ω | s i ω = a}) :
    (d.conditionalOn {ω | s i ω = a} ha).expect (g i) = 0 :=
  d.conditional_expect_eq_zero_of_forall_expect_instrument_smul_eq_zero
    (s i) (g i) (by simpa only [smul_eq_mul] using h i) a ha

omit [Fintype I] in
private theorem instrument_moments_iff_conditional_mean_zero [DecidableEq S] (d : FinDist Ω) :
    (∀ i (z : S → ℝ), d.expect (fun ω ↦ z (s i ω) * g i ω) = 0) ↔
      ∀ i (a : S), ∀ ha : 0 < d.probEvent {ω | s i ω = a},
        (d.conditionalOn {ω | s i ω = a} ha).expect (g i) = 0 := by
  refine ⟨conditional_mean_zero s g d, ?_⟩
  intro h i
  simpa only [smul_eq_mul] using
    d.forall_expect_instrument_smul_eq_zero_of_forall_conditional_expect_eq_zero (s i) (g i) (h i)

/-- No arbitrage is equivalent to existence of a full-support law with zero conditional
mean increments on every positive-probability signal cell. -/
theorem noArbitrage_iff_exists_conditional_mean_zero [Nonempty Ω] [DecidableEq S] :
    (∀ h, 0 ≤ gains s g h → gains s g h = 0) ↔
      ∃ d : FinDist Ω, (∀ ω, 0 < d ω) ∧
        ∀ i (a : S), ∀ ha : 0 < d.probEvent {ω | s i ω = a},
          (d.conditionalOn {ω | s i ω = a} ha).expect (g i) = 0 := by
  rw [noArbitrage_iff_exists s g]
  simp_rw [instrument_moments_iff_conditional_mean_zero s g]

/-- Under no arbitrage, the full-support law with zero conditional mean increments on
positive-probability cells is unique exactly when every terminal claim can be replicated. -/
theorem existsUnique_iff_surjective_conditional_mean_zero [Nonempty Ω] [DecidableEq S]
    (hna : ∀ h, 0 ≤ gains s g h → gains s g h = 0) :
    (∃! d : FinDist Ω, (∀ ω, 0 < d ω) ∧
        ∀ i (a : S), ∀ ha : 0 < d.probEvent {ω | s i ω = a},
          (d.conditionalOn {ω | s i ω = a} ha).expect (g i) = 0) ↔
      Function.Surjective (wealth s g) := by
  rw [← existsUnique_iff_surjective s g hna]
  simp_rw [instrument_moments_iff_conditional_mean_zero s g]

section Tree

/-- At date zero the signal is constant. At date one it reveals the first move. -/
def history (t : Bool) (ω : Bool × Bool) : Bool := if t then ω.1 else false

/-- The discounted increment in each period is either +1 or -1. -/
def step (t : Bool) (ω : Bool × Bool) : ℝ :=
  if (if t then ω.2 else ω.1) then 1 else -1

/-- The equally weighted law prices the two-step walk. -/
theorem fair_uniform (i : Bool) (z : Bool → ℝ) :
    (FinDist.uniform (α := Bool × Bool)).expect
      (fun ω ↦ z (history i ω) * step i ω) = 0 := by
  cases i <;>
    simp [FinDist.expect_eq_sum, Fintype.sum_prod_type, history, step]

/-- Absence of arbitrage in the two-step walk follows from the first FTAP. -/
theorem noArbitrage_tree :
    ∀ h, 0 ≤ gains history step h → gains history step h = 0 := by
  apply (noArbitrage_iff_exists history step).mpr
  refine ⟨FinDist.uniform, fun ω ↦ ?_, fair_uniform⟩
  change 0 < FinDist.uniform.pmf ω
  rw [FinDist.uniform_pmf]
  norm_num [Fintype.card_prod]

/-- Work backwards. Match each pair of successor payments by a mean and a half-spread,
then use those means as the two targets at the first date. -/
theorem replicate_tree : Function.Surjective (wealth history step) := by
  intro y
  let m (a : Bool) := (y (a, true) + y (a, false)) / 2
  let z : Bool → Bool → ℝ := fun t a ↦
    if t then (y (a, true) - y (a, false)) / 2 else (m true - m false) / 2
  refine ⟨((m true + m false) / 2, z), ?_⟩
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [wealth, gains, history, step, z, m] <;> ring

/-- Uniqueness of the law follows from replication of *every* claim. -/
theorem unique_law_tree :
    ∃! d : FinDist (Bool × Bool), (∀ ω, 0 < d ω) ∧
      ∀ i (z : Bool → ℝ), d.expect (fun ω ↦ z (history i ω) * step i ω) = 0 :=
  (existsUnique_iff_surjective history step noArbitrage_tree).mpr replicate_tree

/-- The two-step walk has a unique pricing law even with natural-number signal labels. -/
example :
    let signals (i : Bool) (ω : Bool × Bool) : ℕ := (history i ω).toNat
    ∃! d : FinDist (Bool × Bool), (∀ ω, 0 < d ω) ∧
      ∀ i (a : ℕ), ∀ ha : 0 < d.probEvent {ω | signals i ω = a},
        (d.conditionalOn {ω | signals i ω = a} ha).expect (step i) = 0 := by
  let signals (i : Bool) (ω : Bool × Bool) : ℕ := (history i ω).toNat
  have hna : ∀ h, 0 ≤ gains signals step h → gains signals step h = 0 := by
    apply (noArbitrage_iff_exists_conditional_mean_zero signals step).mpr
    refine ⟨FinDist.uniform, ?_, ?_⟩
    · intro ω
      change 0 < FinDist.uniform.pmf ω
      rw [FinDist.uniform_pmf]
      norm_num [Fintype.card_prod]
    · exact conditional_mean_zero signals step FinDist.uniform
        (fun i z ↦ fair_uniform i (fun a ↦ z a.toNat))
  apply (existsUnique_iff_surjective_conditional_mean_zero signals step hna).mpr
  intro y
  obtain ⟨⟨a, z⟩, hy⟩ := replicate_tree y
  let decode (n : ℕ) : Bool := decide (n ≠ 0)
  have hdecode (b : Bool) : decode b.toNat = b := by cases b <;> rfl
  refine ⟨(a, fun i n ↦ z i (decode n)), funext fun ω ↦ ?_⟩
  calc
    wealth signals step (a, fun i n ↦ z i (decode n)) ω = wealth history step (a, z) ω := by
      change a + (∑ i, z i (decode ((history i ω).toNat)) * step i ω) =
        a + (∑ i, z i (history i ω) * step i ω)
      simp only [hdecode]
    _ = y ω := congrFun hy ω

/-- The value of an arbitrary replicated claim equals its uniform expectation. -/
theorem price_of_replication (p : ℝ × (Bool → Bool → ℝ)) (y : Bool × Bool → ℝ)
    (hy : wealth history step p = y) :
    p.1 = (y (false, false) + y (false, true) + y (true, false) + y (true, true)) / 4 := by
  let d := FinDist.uniform (α := Bool × Bool)
  have hv := (valuation_iff history step d.pmf).mpr ⟨d.sum_one, fair_uniform⟩ p
  rw [hy] at hv
  rw [hv]
  norm_num [dotProduct, d, Fintype.sum_prod_type, Fintype.card_prod]
  ring

/-- An at-the-money Asian call on the two post-trade prices. The initial price cancels
against the strike. The up-down and down-up paths have different payments. -/
noncomputable def asianCall (ω : Bool × Bool) : ℝ :=
  max ((step false ω + (step false ω + step true ω)) / 2) 0

/-- The call is replicable and costs exactly one half. -/
theorem asianCall_price (a : ℝ) :
    (∃ h, wealth history step (a, h) = asianCall) ↔ a = 1 / 2 := by
  have hp (p : ℝ × (Bool → Bool → ℝ)) (hy : wealth history step p = asianCall) :
      p.1 = 1 / 2 := by
    rw [price_of_replication p asianCall hy]
    norm_num [asianCall, step]
  constructor
  · rintro ⟨h, hh⟩
    exact hp (a, h) hh
  · obtain ⟨⟨b, h⟩, hh⟩ := replicate_tree asianCall
    intro ha
    have hab : a = b := ha.trans (hp (b, h) hh).symm
    exact ⟨h, hab.symm ▸ hh⟩

/-- If the second position can depend on the second move, its sign can be chosen to
yield a sure gain of one. The payoff paths are unchanged. -/
theorem lookahead :
    ∃ h, gains (fun t ω ↦ if t then ω.2 else false) step h = 1 := by
  refine ⟨fun t a ↦ if t then (if a then 1 else -1) else 0, ?_⟩
  funext ⟨a, b⟩
  cases b <;> simp [gains, step]

end Tree

end MathEconLib.Examples.DynamicTrading
