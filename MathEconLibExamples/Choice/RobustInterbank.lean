/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.ContagionCapital

/-!
# Emergency capital for a convex set of interbank stress scenarios

Fix the liabilities and repayment targets. A regulator observes the stress mixture before
allocating a common reserve. It suffices to test the listed scenarios. Weighting their
rescue plans by the same coefficients protects the targets even though weighted payments
need not clear. The payment inequality below is the key to this conclusion.

This extends the proportional clearing example of Eisenberg and Noe (2001),
*Systemic Risk in Financial Systems*, https://doi.org/10.1287/mnsc.47.2.236.9835.
The scenario results are deductions in this example. They assume no bankruptcy costs,
nonnegative cash, and a strictly positive outside share at each bank.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.ContagionCapital

open InterbankClearing

variable {I S : Type*} [Fintype I] [Fintype S]
variable (share : I → I → ℝ) (face floor : I → ℝ)

/-- A feasible lower payment certificate protects every clearing selection. -/
theorem safe_of_payments (hs : ∀ j i, 0 ≤ share j i)
    (outside : ∀ j, ∑ i, share j i < 1) {cash c p : I → ℝ}
    (hc : ∀ i, 0 ≤ c i) (target : floor ≤ p) (cap : p ≤ face)
    (funded : ∀ i, p i ≤ cash i + c i + receipts share p i) :
    safe share face cash floor c := by
  refine ⟨hc, fun q hq i => (target i).trans ?_⟩
  have bound (j : I) : excess q p j ≤ receipts share (excess q p) j := by
    have h := congrFun hq.2 j
    have diff := receipts_change share hs q p j
    have hn : 0 ≤ receipts share (excess q p) j :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hs k j) (le_max_left _ _)
    have hf := funded j
    have hm := cap j
    simp only [step, Pi.add_apply, Pi.zero_apply] at h
    change max 0 (p j - q j) ≤ _
    grind
  have hz := no_recycling share outside (excess q p) (fun _ => le_max_left _ _)
    (Finset.sum_le_sum fun j _ => bound j) i
  exact sub_nonpos.mp ((le_max_right _ _).trans hz.le)

/-- Componentwise portfolio of scenario vectors. -/
def blend (w : S → ℝ) (x : S → I → ℝ) (i : I) := ∑ s, w s * x s i

private theorem blend_bound {w : S → ℝ} (hw : ∀ s, 0 ≤ w s)
    (one : ∑ s, w s = 1) {x : S → ℝ} {a : ℝ} (h : ∀ s, x s ≤ a) :
    ∑ s, w s * x s ≤ a := by
  calc
    _ ≤ ∑ s, w s * a := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hw s)
    _ = a := by rw [← Finset.sum_mul, one, one_mul]

/-- The same weights on interventions as on cash yield a safe intervention. -/
theorem safe_blend (hs : ∀ j i, 0 ≤ share j i)
    (outside : ∀ j, ∑ i, share j i < 1) (hf : ∀ i, 0 ≤ face i)
    {cash c : S → I → ℝ} (he : ∀ s i, 0 ≤ cash s i)
    (ok : ∀ s, safe share face (cash s) floor (c s))
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (one : ∑ s, w s = 1) :
    safe share face (blend w cash) floor (blend w c) := by
  have exists_pay (s : S) : ∃ p, clears share face (cash s + c s) 0 p := by
    obtain ⟨p, _, hp, _, _⟩ := extremal share face (cash s + c s) 0 hs hf (fun _ => le_rfl)
    exact ⟨p, hp⟩
  choose p hp using exists_pay
  apply safe_of_payments share face floor hs outside (p := blend w p)
  · exact fun i => Finset.sum_nonneg fun s _ => mul_nonneg (hw s) ((ok s).1 i)
  · intro i
    calc
      floor i = ∑ s, w s * floor i := by rw [← Finset.sum_mul, one, one_mul]
      _ ≤ blend w p i := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left ((ok s).2 _ (hp s) i) (hw s)
  · exact fun i => blend_bound hw one (fun s => ((hp s).1 i).2)
  · intro i
    have funded (s : S) : p s i ≤ cash s i + c s i + receipts share (p s) i := by
      have h := congrFun (hp s).2 i
      have hn : 0 ≤ cash s i + c s i + receipts share (p s) i :=
        add_nonneg (add_nonneg (he s i) ((ok s).1 i))
          (Finset.sum_nonneg fun j _ => mul_nonneg (hs j i) ((hp s).1 j).1)
      simp only [step, Pi.add_apply, Pi.zero_apply, max_eq_right hn] at h
      exact h.ge.trans (min_le_right _ _)
    have linear : (∑ s, w s * receipts share (p s) i) = receipts share (blend w p) i := by
      simp only [receipts, blend, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
        mul_left_comm _ _ _
    calc
      blend w p i ≤ ∑ s, w s * (cash s i + c s i + receipts share (p s) i) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (funded s) (hw s)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, linear, blend]

/-- Exact reserve test with recourse. Only the scenario endpoints require clearing. -/
theorem robust_budget_iff (hs : ∀ j i, 0 ≤ share j i)
    (outside : ∀ j, ∑ i, share j i < 1) (hf : ∀ i, 0 ≤ face i)
    (cash : S → I → ℝ) (he : ∀ s i, 0 ≤ cash s i) (B : ℝ) :
    (∀ w : S → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 →
      ∃ z, safe share face (blend w cash) floor z ∧ (∑ i, z i) ≤ B) ↔
    ∀ s, ∃ z, safe share face (cash s) floor z ∧ (∑ i, z i) ≤ B := by
  classical
  constructor
  · intro h s
    let w : S → ℝ := fun t => if t = s then 1 else 0
    have e : blend w cash = cash s := by funext i; simp [blend, w]
    rw [← e]
    exact h w (fun t => by unfold w; split <;> norm_num) (by simp [w])
  · intro h w hw one
    choose c ok cost using h
    refine ⟨blend w c, safe_blend share face floor hs outside hf he ok hw one, ?_⟩
    unfold blend
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact blend_bound hw one cost

/-- Committing capital before learning the scenario costs at most one reserve per
scenario. This bound is attained below, even without interbank claims. -/
theorem fixed_budget (hs : ∀ j i, 0 ≤ share j i)
    (outside : ∀ j, ∑ i, share j i < 1) (hf : ∀ i, 0 ≤ face i)
    (cash : S → I → ℝ) (he : ∀ s i, 0 ≤ cash s i) (B : ℝ)
    (h : ∀ s, ∃ z, safe share face (cash s) floor z ∧ (∑ i, z i) ≤ B) :
    ∃ z : I → ℝ, (∑ i, z i) ≤ Fintype.card S * B ∧
      ∀ w : S → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 →
        safe share face (blend w cash) floor z := by
  choose c ok cost using h
  let z := fun i => ∑ s, c s i
  refine ⟨z, ?_, ?_⟩
  · unfold z
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun s _ => cost s)
  have each (s : S) : safe share face (cash s) floor z := by
    obtain ⟨p, _, hp, _, _⟩ := extremal share face (cash s + c s) 0 hs hf (fun _ => le_rfl)
    refine safe_of_payments share face floor hs outside
      (fun i => Finset.sum_nonneg fun t _ => (ok t).1 i)
      ((ok s).2 p hp) (fun i => (hp.1 i).2) ?_
    intro i
    have le : c s i ≤ z i :=
      Finset.single_le_sum (f := fun t => c t i) (fun t _ => (ok t).1 i) (Finset.mem_univ s)
    have eq := congrFun hp.2 i
    have hn : 0 ≤ cash s i + c s i + receipts share p i :=
      add_nonneg (add_nonneg (he s i) ((ok s).1 i))
        (Finset.sum_nonneg fun j _ => mul_nonneg (hs j i) (hp.1 j).1)
    simp only [step, Pi.add_apply, Pi.zero_apply, max_eq_right hn] at eq
    have bound := eq.ge.trans (min_le_right _ _)
    linarith
  intro w hw one
  have eq : blend w (fun _ => z) = z := by
    funext i
    simp only [blend, ← Finset.sum_mul, one, one_mul]
  have result := safe_blend share face floor hs outside hf he (c := fun _ => z) each hw one
  rwa [eq] at result

/-- One bank at a time loses its unit of cash. -/
def outage [DecidableEq I] (s i : I) : ℝ := if i = s then 0 else 1

/-- The exact adaptive threshold is one for any nonempty finite number of banks. -/
theorem outage_adaptive [DecidableEq I] [Nonempty I] (B : ℝ) :
    (∀ w : I → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 →
      ∃ z, safe 0 1 (blend w outage) 1 z ∧ (∑ i, z i) ≤ B) ↔ 1 ≤ B := by
  have hs (j i : I) : 0 ≤ (0 : I → I → ℝ) j i := le_rfl
  have out (j : I) : ∑ i, (0 : I → I → ℝ) j i < 1 := by simp
  have hf (i : I) : 0 ≤ (1 : I → ℝ) i := zero_le_one
  have he (s i : I) : 0 ≤ outage s i := by unfold outage; split <;> norm_num
  rw [robust_budget_iff 0 1 1 hs out hf outage he B]
  have test (s : I) : (∃ z, safe 0 1 (outage s) 1 z ∧ (∑ i, z i) ≤ B) ↔ 1 ≤ B := by
    rw [all_banks 0 1 (outage s) hs out (he s) hf B]
    have gap (i : I) :
        max 0 ((1 : I → ℝ) i - (outage s i + receipts 0 1 i)) =
          if i = s then (1 : ℝ) else 0 := by
      by_cases h : i = s <;> simp [outage, h, receipts]
    simp only [gap]
    simp
  obtain ⟨s⟩ := (inferInstance : Nonempty I)
  exact ⟨fun h => (test s).mp (h s), fun h t => (test t).mpr h⟩

/-- A preassigned allocation must cover every bank's entire unit loss. -/
theorem outage_fixed [DecidableEq I] [Nonempty I] (B : ℝ) :
    (∃ z : I → ℝ, (∑ i, z i) ≤ B ∧
      ∀ w : I → ℝ, (∀ s, 0 ≤ w s) → ∑ s, w s = 1 →
        safe 0 1 (blend w outage) 1 z) ↔ (Fintype.card I : ℝ) ≤ B := by
  have hs (j i : I) : 0 ≤ (0 : I → I → ℝ) j i := le_rfl
  have out (j : I) : ∑ i, (0 : I → I → ℝ) j i < 1 := by simp
  have hf (i : I) : 0 ≤ (1 : I → ℝ) i := zero_le_one
  have he (s i : I) : 0 ≤ outage s i := by unfold outage; split <;> norm_num
  constructor
  · rintro ⟨z, cost, ok⟩
    have le (i : I) : 1 ≤ z i := by
      let w : I → ℝ := fun t => if t = i then 1 else 0
      have protect := ok w (fun t => by unfold w; split <;> norm_num) (by simp [w])
      obtain ⟨p, _, hp, _, _⟩ :=
        extremal 0 1 (blend w outage + z) 0 hs hf (fun _ => le_rfl)
      have h : 1 ≤ p i := protect.2 p hp i
      have eq := congrFun hp.2 i
      have hz := protect.1 i
      have lost : blend w outage i = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        by_cases e : s = i
        · subst s
          simp [outage]
        · simp [w, e]
      simp [step, receipts, lost, max_eq_right hz] at eq
      exact h.trans (eq.ge.trans (min_le_right _ _))
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)).trans cost
  · intro h
    have scenarios := (robust_budget_iff 0 1 1 hs out hf outage he 1).mp
      ((outage_adaptive (I := I) 1).mpr le_rfl)
    obtain ⟨z, cost, ok⟩ := fixed_budget 0 1 1 hs out hf outage he 1 scenarios
    rw [mul_one] at cost
    exact ⟨z, cost.trans h, ok⟩

end MathEconLib.Examples.Choice.ContagionCapital
