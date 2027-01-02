/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.EmergencyTransfers

/-!
# Regional backstops for interbank contagion

Choose regional stocks before the shock, then transfer and inject after it.
Within a region funds can go to any bank, including an unprotected debtor.

For unrestricted networks we eliminate stocks and transfers given a contingent
injection policy. For a closed formula we require cross-region debtors to pay
in full at guaranteed clearing. This permits cross-region obligations, but
rules out extra cross-region payments financed by subsidizing a debtor.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.RegionalBankCapital

open InterbankClearing ContagionCapital RobustBankCapital EmergencyTransfers

variable {I R S : Type*} [Fintype I] [DecidableEq R] (region : I → R)

/-- Total injection in one region. -/
def regional (c : I → ℝ) (r : R) := ∑ i with region i = r, c i

variable (share : I → I → ℝ) (face floor : I → ℝ)

/-- Extra incoming payments in a region cannot exceed extra payments by local
debtors when all external debtors to the region already pay in full. -/
theorem regional_lower (hs : ∀ j i, 0 ≤ share j i) (rows : ∀ j, ∑ i, share j i ≤ 1)
    {e p c : I → ℝ} (he : ∀ i, 0 ≤ e i) (hp : clears share face e floor p)
    (cross : ∀ j i, region j ≠ region i → share j i = 0 ∨ p j = face j)
    (hc : implements share face e floor c) :
    regional region (injection share e floor p) ≤ regional region c := by
  obtain ⟨nn, q, hq, target⟩ := hc
  intro r
  let J := Finset.univ.filter fun i => region i = r
  let y := excess p q
  have incoming : ∑ i ∈ J, receipts share y i ≤ ∑ j ∈ J, y j := by
    unfold receipts
    rw [Finset.sum_comm]
    have restrict : (∑ j ∈ J, ∑ i ∈ J, share j i * y j) =
        ∑ j, ∑ i ∈ J, share j i * y j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j hj out =>
        Finset.sum_eq_zero fun i hi => ?_
      have diff : region j ≠ region i := fun h =>
        out (Finset.mem_filter.mpr ⟨hj, h.trans (Finset.mem_filter.mp hi).2⟩)
      rcases cross j i diff with z | full
      · rw [z, zero_mul]
      · have zero : y j = 0 := max_eq_left (sub_nonpos.mpr (((hq.1 j).2).trans full.ge))
        rw [zero, mul_zero]
    rw [← restrict]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (le_max_left _ _)
      ((Finset.sum_le_univ_sum_of_nonneg (hs j)).trans (rows j))
  have bound := Finset.sum_le_sum (s := J) fun i _ =>
    local_bound share face e floor hs he hp nn hq target i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at bound
  change (∑ i ∈ J, injection share e floor p i) ≤ ∑ i ∈ J, c i
  unfold y at incoming
  linarith

variable [Fintype R] (cash : S → I → ℝ)

/-- Initial stocks are common to every state. Both the balanced transfers and
the allocation to banks can respond to the shock. -/
def backstop (cap : R → ℝ) (B : ℝ) : Prop :=
  ∃ b : R → ℝ, (∀ r, 0 ≤ b r) ∧ (∑ r, b r) ≤ B ∧
    ∀ s, ∃ c, safe share face (cash s) floor c ∧ canFund b cap (regional region c)

variable [Fintype S] [Nonempty S] [Nonempty R]

/-- Even with arbitrary cross-region debt, optimization over safe contingent
policies alone suffices. Stocks and transfers have been priced out. -/
theorem policy_iff (cap : R → ℝ) (hcap : ∀ r, 0 ≤ cap r) (B : ℝ) :
    backstop region share face floor cash cap B ↔
      ∃ c : S → I → ℝ, (∀ s, safe share face (cash s) floor (c s)) ∧
        cost (fun s => regional region (c s)) cap ≤ B := by
  constructor
  · rintro ⟨b, nn, budget, ok⟩
    choose c hc fund using ok
    exact ⟨c, hc, (cost_le_iff _ cap hcap B).mpr ⟨b, nn, budget, fund⟩⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨b, nn, budget, fund⟩ := (cost_le_iff _ cap hcap B).mp h
    exact ⟨b, nn, budget, fun s => ⟨c s, hc s, fund s⟩⟩

/-- Exact regional cost, fully pooled benchmark and capital saved by transfers.
The payment targets within each region may be partial. -/
theorem transfer_value (hs : ∀ j i, 0 ≤ share j i)
    (outside : ∀ j, ∑ i, share j i < 1) (he : ∀ s i, 0 ≤ cash s i)
    (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i)
    {p : S → I → ℝ} (hp : ∀ s, clears share face (cash s) floor (p s))
    (cross : ∀ s j i, region j ≠ region i → share j i = 0 ∨ p s j = face j) :
    let d := fun s => regional region (injection share (cash s) floor (p s))
    (∀ cap : R → ℝ, (∀ r, 0 ≤ cap r) → ∀ B,
      backstop region share face floor cash cap B ↔ cost d cap ≤ B) ∧
    (∀ B, BankUncertainty.adaptive share face floor cash B ↔ pooled d ≤ B) ∧
    ∀ cap : R → ℝ, cost d 0 - cost d cap =
      min ((∑ r, peak d r) - pooled d) (∑ r, min (peak d r) (cap r)) := by
  intro d
  have hf (i) := (bounds i).1.trans (bounds i).2
  have ok (s) := safe_of_cover share face floor hs outside bounds (hp s) le_rfl
  have impl (s) (c) (hc : safe share face (cash s) floor c) :
      implements share face (cash s) floor c := by
    obtain ⟨q, _, hq, _, _⟩ := extremal share face (cash s + c) 0 hs hf (fun _ => le_rfl)
    exact ⟨hc.1, q, hq, hc.2 q hq⟩
  have total (s) : ∑ r, d s r = ∑ i, injection share (cash s) floor (p s) i :=
    Finset.sum_fiberwise Finset.univ region _
  refine ⟨fun cap hcap B => ?_, fun B => ?_,
    saving d (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _)⟩
  · rw [cost_le_iff d cap hcap]
    constructor
    · rintro ⟨b, nn, budget, fund⟩
      refine ⟨b, nn, budget, fun s => ?_⟩
      obtain ⟨c, hc, t, balance, limit, cover⟩ := fund s
      exact ⟨t, balance, limit, le_trans (regional_lower region share face floor hs
        (fun j => (outside j).le) (he s) (hp s) (cross s) (impl s c hc)) cover⟩
    · rintro ⟨b, nn, budget, fund⟩
      exact ⟨b, nn, budget, fun s => ⟨_, ok s, fund s⟩⟩
  · constructor
    · intro h
      refine Finset.sup'_le _ _ fun s _ => ?_
      obtain ⟨c, hc, budget⟩ := h s
      rw [total]
      exact (lower share face _ floor hs (fun j => (outside j).le) (he s) (hp s)
        (impl s c hc)).trans budget
    · intro h s
      refine ⟨_, ok s, ?_⟩
      rw [← total]
      exact (Finset.le_sup' (fun t => ∑ r, d t r) (Finset.mem_univ s)).trans h

/-- A debtor in the first region owes half its payments to the second.
A reserve of two can support either the debtor or its local neighbour.
Ignoring the resulting cross-region payments would predict a cost of three
with zero import caps. -/
theorem debtor_channel :
    let reg := fun i : Fin 3 => decide (i = 1)
    let w := fun j i : Fin 3 => if j = 0 ∧ i = 1 then (1 : ℝ) / 2 else 0
    let f := fun i : Fin 3 => if i = 1 then (1 : ℝ) else 2
    let g := fun i : Fin 3 => if i = 0 then 0 else f i
    let e := fun (s : Bool) (i : Fin 3) =>
      if s then (if i = 1 then (1 : ℝ) else 0) else (if i = 2 then 2 else 0)
    (∀ s, clears w f (e s) g g) ∧ backstop reg w f g e 0 2 ∧
      cost (fun s => regional reg (injection w (e s) g g)) 0 = 3 := by
  intro reg w f g e
  have hs (j i) : 0 ≤ w j i := by unfold w; split <;> norm_num
  have out (j) : ∑ i, w j i < 1 := by
    fin_cases j <;> norm_num [Fin.sum_univ_succ, w]
  let c := fun (s : Bool) (i : Fin 3) =>
    if i = (if s then 2 else 0) then (2 : ℝ) else 0
  let b := fun r : Bool => if r then (0 : ℝ) else 2
  refine ⟨fun s => ⟨fun i => ?_, funext fun i => ?_⟩,
    ⟨b, fun r => ?_, ?_, fun s => ⟨c s, ⟨fun i => ?_, fun q h => ?_⟩,
      0, by simp, le_rfl, fun r => ?_⟩⟩, ?_⟩
  · fin_cases i <;> norm_num [f, g]
  · cases s <;> fin_cases i <;>
      norm_num [step, receipts, Fin.sum_univ_succ, w, e, g, f, max_def, min_def]
  · cases r <;> norm_num [b]
  · norm_num [b]
  · unfold c
    split_ifs <;> norm_num
  · let y := if s then g else f
    have fix : clears w f (e s + c s) 0 y := by
      constructor
      · intro i
        cases s <;> fin_cases i <;> norm_num [y, g, f]
      · funext i
        cases s <;> fin_cases i <;>
          norm_num [y, step, receipts, Fin.sum_univ_succ, w, e, g, f, c, max_def, min_def]
    rw [unique w f _ _ hs out h fix]
    intro i
    cases s <;> fin_cases i <;> norm_num [y, g, f]
  · cases s <;> cases r <;>
      norm_num [regional, Finset.sum_filter, Fin.sum_univ_succ, reg, c, b]
  · let x := fun s => regional reg (injection w (e s) g g)
    have entry (s r) : x s r = if s then (if r then 0 else 2) else (if r then 1 else 0) := by
      cases s <;> cases r <;> norm_num [x, regional, Finset.sum_filter, Fin.sum_univ_succ,
        injection, receipts, reg, w, e, g, f, max_def]
    have hi (r) : peak x r = if r then 1 else 2 := by
      obtain ⟨s, h⟩ := peak_eq x r
      apply le_antisymm
      · rw [h, entry]
        cases s <;> cases r <;> norm_num
      · have lo := le_peak x (!r) r
        rw [entry] at lo
        cases r <;> simpa using lo
    have pool : pooled x ≤ 3 := by
      refine Finset.sup'_le _ _ fun s _ => ?_
      cases s <;> norm_num [Fintype.sum_bool, entry]
    change cost x 0 = 3
    simp only [cost, Fintype.sum_bool, hi, Pi.zero_apply, sub_zero]
    grind

end MathEconLib.Examples.Choice.RegionalBankCapital
