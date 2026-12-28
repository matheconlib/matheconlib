/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.HarvestBridge
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Lending before uncertain harvests

Loans and contributions are chosen before the joint harvest state is known.
A full guarantee pays unrecovered principal. A separate transfer fills any
subsistence deficit already present before collection. Scenario weights give
expectations when normalized. No independence across households is required.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover.HarvestGuarantee

open Finset HarvestBridge

/-- Principal recovered without touching protected income. -/
def repay (m y z : ℝ) := min z (max 0 (y - m))

/-- State payment to the lender. -/
def loss (m y z : ℝ) := max 0 (z - max 0 (y - m))

/-- Transfer to the household when even zero collection would be insufficient. -/
def relief (m y : ℝ) := max 0 (m - y)

theorem settlement {m y z : ℝ} (hz : 0 ≤ z) :
    0 ≤ repay m y z ∧ repay m y z ≤ z ∧
    repay m y z + loss m y z = z ∧
    min m y ≤ y - repay m y z ∧ m ≤ y - repay m y z + relief m y := by
  unfold repay loss relief
  simp only [min_def, max_def]
  split_ifs
  all_goals repeat' apply And.intro
  all_goals linarith

/-- Any nonnegative transfers that fund both the floor and the loan must
jointly cover at least the two payments, even if collection is adjustable. -/
theorem minimum_transfers {m y z d g b : ℝ} (hz : 0 ≤ z) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hbank : z ≤ d + g) (hhome : m ≤ y - d + b) :
    loss m y z + relief m y ≤ g + b := by
  simp only [loss, relief, max_def]
  split_ifs <;> linarith

theorem minimum_guarantee {m y z d g : ℝ} (hg : 0 ≤ g)
    (hd : d ≤ max 0 (y - m)) (hbank : z ≤ d + g) : loss m y z ≤ g :=
  max_le hg (by linarith)

variable {J W Ω : Type*} [Fintype W] [Fintype Ω] {hits : J → W → Prop}
  {f : J → ℝ} {a c m z v : W → ℝ} {Y : Ω → W → ℝ} {π : Ω → ℝ} {K : ℝ}

/-- Financing cost plus weighted guarantee liability for one household. -/
def charge (π : Ω → ℝ) (Y : Ω → W → ℝ) (m c : W → ℝ) (i : W) (x : ℝ) :=
  c i * x + ∑ ω, π ω * loss (m i) (Y ω i) x

/-- Gross principal is a capacity constraint, not a second expenditure. -/
def outlay (π : Ω → ℝ) (Y : Ω → W → ℝ) (m c : W → ℝ) (I : ℝ) (z v : W → ℝ) :=
  I - (∑ i, v i) + (∑ i, charge π Y m c i (z i)) +
    ∑ ω, π ω * ∑ i, relief (m i) (Y ω i)

omit [Fintype W] in
theorem charge_mono (hc : ∀ i, 0 ≤ c i) (hp : ∀ ω, 0 ≤ π ω) (i : W) :
    Monotone (charge π Y m c i) := by
  intro x y h
  exact add_le_add (mul_le_mul_of_nonneg_left h (hc i))
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub h le_rfl)) (hp ω))

/-- Feasible planting decisions with advances limited by a shared credit line. -/
def Plan (hits : J → W → Prop) (f : J → ℝ) (a : W → ℝ) (K : ℝ) (z v : W → ℝ) :=
  (∀ i, 0 ≤ z i) ∧ (∑ i, z i) ≤ K ∧ Affordable hits f (a + z) v

/-- The guarantee is unnecessary in states where harvests can repay all loans. -/
theorem safe_iff {y : W → ℝ} (h : Plan hits f a K z v) :
    (∀ i, loss (m i) (y i) (z i) = 0) ↔
      Loan hits f a (fun i => max 0 (y i - m i)) K z v := by
  constructor
  · intro he
    refine ⟨fun i => ⟨h.1 i, sub_nonpos.mp ?_⟩, h.2⟩
    exact (le_max_right _ _).trans (he i).le
  · exact fun hl i => max_eq_left (sub_nonpos.mpr (hl.1 i).2)

/-- An optimal portfolio and stable schedule exist. Loan amounts equal actual
cash shortfalls even when some loans cost nothing. -/
theorem optimal [Fintype J] (hf : ∀ j, 0 ≤ f j) (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ ω, 0 ≤ π ω) (hk : 0 ≤ K)
    (hall : CoversAll univ hits univ) (Y : Ω → W → ℝ) (m : W → ℝ) :
    ∃ s v, CoversAll univ hits s ∧ Plan hits f a K (need a v) v ∧
      ∀ t z u, CoversAll univ hits t → Plan hits f a K z u →
        outlay π Y m c (bill f s) (need a v) v ≤ outlay π Y m c (bill f t) z u := by
  classical
  obtain ⟨s, _, _, hs, _, _, hm, _⟩ := minimum_grant hf hall
  let S := {u | StablePayments hits f u ∧ (∑ i, need a u i) ≤ K}
  have closed : IsClosed S := by
    simp only [S, stable_iff_priced, Priced, Set.ofPred_and, Set.ofPred_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    all_goals try unfold need
    all_goals apply isClosed_le <;> fun_prop
  have compact : IsCompact S := by
    apply (isCompact_Icc (a := (0 : W → ℝ)) (b := fun _ => bill f univ)).of_isClosed_subset closed
    intro u hu
    exact ⟨hu.1.1, fun i => (single_le_sum (f := u) (fun j _ => hu.1.1 j)
      (mem_univ i)).trans (hu.1.2 _ _ hall)⟩
  have hz : (0 : W → ℝ) ∈ S := by
    refine ⟨⟨fun _ => le_rfl, fun U t _ => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply, sum_const_zero]
      exact sum_nonneg fun j _ => hf j
    · simpa [need, max_eq_left (neg_nonpos.mpr (ha _))] using hk
  have cont : Continuous (fun u => outlay π Y m c (bill f s) (need a u) u) := by
    unfold outlay charge loss need
    fun_prop
  obtain ⟨v, hv, hmin⟩ := compact.exists_isMinOn ⟨0, hz⟩ cont.continuousOn
  refine ⟨s, v, hs, ⟨fun _ => le_max_left _ _, hv.2, hv.1,
    fun _ => sub_le_iff_le_add'.mp (le_max_right _ _)⟩, ?_⟩
  intro t z u ht hu
  have hl : ∀ i, need a u i ≤ z i :=
    fun i => max_le (hu.1 i) (sub_le_iff_le_add'.mpr (hu.2.2.2 i))
  have hus : u ∈ S := ⟨hu.2.2.1, (sum_le_sum fun i _ => hl i).trans hu.2.1⟩
  apply (hmin hus).trans
  exact add_le_add (add_le_add (sub_le_sub (hm t ht) le_rfl)
    (sum_le_sum fun i _ => charge_mono hc hp i (hl i))) le_rfl

/-- A supporting slope of the shortfall. At the repayment threshold any
slope in the unit interval is valid. -/
theorem loss_bound {m y z d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (hl : z < max 0 (y - m) → d = 0) (hr : max 0 (y - m) < z → d = 1) (x : ℝ) :
    d * (x - z) ≤ loss m y x - loss m y z := by
  unfold loss
  rcases lt_trichotomy z (max 0 (y - m)) with h | h | h
  · rw [hl h, zero_mul, max_eq_left (sub_nonpos.mpr h.le)]
    simp
  · rw [h, sub_self, max_self, sub_zero]
    rcases le_total x (max 0 (y - m)) with he | he
    · exact (mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr he)).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_left (sub_nonneg.mpr he) hu).trans (le_max_right _ _)
  · rw [hr h, one_mul, max_eq_right (sub_nonneg.mpr h.le)]
    linarith [le_max_right (0 : ℝ) (x - max 0 (y - m))]

omit [Fintype W] in
theorem marginal {i : W} {x : ℝ} {d : Ω → ℝ} (hp : ∀ ω, 0 ≤ π ω)
    (hd : ∀ ω, 0 ≤ d ω ∧ d ω ≤ 1 ∧
      (x < max 0 (Y ω i - m i) → d ω = 0) ∧ (max 0 (Y ω i - m i) < x → d ω = 1))
    (u : ℝ) :
    (c i + ∑ ω, π ω * d ω) * (u - x) ≤ charge π Y m c i u - charge π Y m c i x := by
  have he : (∑ ω, π ω * d ω) * (u - x) ≤
      ∑ ω, π ω * (loss (m i) (Y ω i) u - loss (m i) (Y ω i) x) := by
    rw [sum_mul]
    apply sum_le_sum
    intro ω _
    obtain ⟨h0, h1, hl, hr⟩ := hd ω
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (loss_bound h0 h1 hl hr u) (hp ω)
  simp only [mul_sub, sum_sub_distrib] at he
  unfold charge
  linarith

/-- Check a proposed allocation at final household prices p. Marginal cost
g includes financing and the expected shortfall slope from marginal.
The budget price r is common to all borrowers. -/
theorem optimal_of_prices {p g : W → ℝ} {r : ℝ} (hz : Plan hits f a K z v)
    (hp : LiquidityPrices hits f (a + z) v p)
    (hg : ∀ i u, g i * (u - z i) ≤ charge π Y m c i u - charge π Y m c i (z i))
    (hr : 0 ≤ r) (hb : (K - ∑ i, z i) * r = 0)
    (ht : ∀ i, p i ≤ g i + r ∧ (0 < z i → p i = g i + r))
    {y u : W → ℝ} (hy : Plan hits f a K y u) (I : ℝ) :
    outlay π Y m c I z v ≤ outlay π Y m c I y u := by
  have hl := hp.2.2 _ _ hy.2.2
  rw [add_sub_add_left_eq_sub, dotProduct] at hl
  have hs : (∑ i, (y - z) i * p i) ≤
      ∑ i, ((charge π Y m c i (y i) - charge π Y m c i (z i)) + (y i - z i) * r) := by
    apply sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    have h := hg i (y i)
    rcases (hz.1 i).eq_or_lt with he | he
    · have hn : 0 ≤ y i - z i := sub_nonneg.mpr (he.ge.trans (hy.1 i))
      linarith [mul_le_mul_of_nonneg_left (ht i).1 hn]
    · rw [(ht i).2 he]
      linarith
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_sub_distrib] at hs
  unfold outlay
  linarith [mul_le_mul_of_nonneg_right hy.2.1 hr]

end MathEconLib.Examples.PortfolioCover.HarvestGuarantee
