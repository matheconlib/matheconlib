/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.ContagionCapital
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Capital committed before a cash shock

Essential banks must pay in full. Others may default. On a fixed network the
unique least-cost reserve is the bankwise maximum of the one-shock top-ups.
A competing plan can subsidize debtors instead, but even the peak extra payments
across different shocks must be financed through the same network.
-/

@[expose] public section

noncomputable section

namespace MathEconLib.Examples.Choice.RobustBankCapital

open InterbankClearing ContagionCapital

variable {S I : Type*} [Fintype S] [Nonempty S]

/-- Peak across the finite stress menu, computed separately at each bank. -/
def peak (x : S → I → ℝ) (i : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s => x s i

theorem le_peak (x : S → I → ℝ) (s : S) : x s ≤ peak x :=
  fun i => Finset.le_sup' (fun r => x r i) (Finset.mem_univ s)

theorem peak_eq (x : S → I → ℝ) (i : I) : ∃ s, peak x i = x s i := by
  obtain ⟨s, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => x s i)
  exact ⟨s, h⟩

variable [Fintype I] (share : I → I → ℝ) (face floor : I → ℝ)
  (cash : S → I → ℝ)

/-- The same injection must work at every clearing in every stress state. -/
def protects (c : I → ℝ) : Prop := ∀ s, safe share face (cash s) floor c

/-- Any plan covering the direct top-ups works. Clear again with the original
payment vector as a floor. Monotonicity makes that guarantee redundant. -/
theorem safe_of_cover (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i)
    {e p c : I → ℝ} (hp : clears share face e floor p)
    (cover : injection share e floor p ≤ c) : safe share face e floor c := by
  obtain ⟨fix, target⟩ := realize share face e floor bounds hp
  obtain ⟨q, _, hq, _, _⟩ := extremal share face (e + c) p hs
    (fun i => (hp.1 i).1.trans (hp.1 i).2) (fun i => (hp.1 i).1)
  have above : p ≤ q := fun i =>
    (le_min (hp.1 i).2 (le_max_left _ _)).trans (congrFun hq.2 i).le
  have ordinary : clears share face (e + c) 0 q := by
    refine ⟨hq.1, funext fun i => ?_⟩
    have a := congrFun fix.2 i
    have b := congrFun hq.2 i
    have u := cover i
    have v := receipts_mono share hs above i
    simp only [step, Pi.add_apply, Pi.zero_apply] at a b ⊢
    grind
  refine ⟨fun i => (le_max_left _ _).trans (cover i), fun r hr => ?_⟩
  rw [unique share face _ 0 hs outside hr ordinary]
  exact target.trans above

/-- At a protected bank there is no extra payment. At an unprotected bank
there is no direct top-up. Thus the two peaks can be taken together locally. -/
theorem peak_bound (hs : ∀ j i, 0 ≤ share j i) (he : ∀ s i, 0 ≤ cash s i)
    (binary : ∀ i, floor i = 0 ∨ floor i = face i)
    {p q : S → I → ℝ} (hp : ∀ s, clears share face (cash s) floor (p s))
    {c : I → ℝ} (hc : protects share face floor cash c)
    (hq : ∀ s, clears share face (cash s + c) 0 (q s)) (i : I) :
    let x := fun s => injection share (cash s) floor (p s)
    let y := fun s => excess (p s) (q s)
    peak x i + peak y i ≤ c i + receipts share (peak y) i := by
  intro x y
  have each (s : S) : x s i + y s i ≤ c i + receipts share (peak y) i :=
    (local_bound share face _ floor hs (he s) (hp s) (hc s).1 (hq s)
      ((hc s).2 _ (hq s)) i).trans
        (add_le_add_right (receipts_mono share hs (le_peak y s) i) _)
  obtain ⟨s, h⟩ := peak_eq x i
  obtain ⟨t, k⟩ := peak_eq y i
  rw [h, k]
  rcases binary i with z | full
  · have zero (r : S) : x r i = 0 := by
      have nn : 0 ≤ receipts share (p r) i :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hs j i) ((hp r).1 j).1
      simp only [x, injection, z, max_eq_left (sub_nonpos.mpr (add_nonneg (he r i) nn))]
    simpa only [zero] using each t
  · have zero (r : S) : y r i = 0 := by
      have hi : face i ≤ p r i :=
        (le_min le_rfl (full ▸ le_max_left (floor i) _)).trans (congrFun (hp r).2 i).le
      exact max_eq_left (sub_nonpos.mpr (((hq r).1 i).2.trans hi))
    simpa only [zero] using each s

/-- Exact threshold and uniqueness against unrestricted nonnegative placements,
including transfers to banks outside the essential set. -/
theorem minimum_reserve (hs : ∀ j i, 0 ≤ share j i)
    (outside : ∀ j, ∑ i, share j i < 1) (he : ∀ s i, 0 ≤ cash s i)
    (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i)
    (binary : ∀ i, floor i = 0 ∨ floor i = face i)
    {p : S → I → ℝ} (hp : ∀ s, clears share face (cash s) floor (p s)) :
    let z := peak fun s => injection share (cash s) floor (p s)
    protects share face floor cash z ∧
      (∀ B : ℝ, (∑ i, z i) ≤ B ↔
        ∃ c, protects share face floor cash c ∧ (∑ i, c i) ≤ B) ∧
      ∀ c, protects share face floor cash c → (∑ i, c i) ≤ ∑ i, z i → c = z := by
  intro z
  have ok : protects share face floor cash z := fun s =>
    safe_of_cover share face floor hs outside bounds (hp s)
      (le_peak (fun r => injection share (cash r) floor (p r)) s)
  have rigid (c) (hc : protects share face floor cash c) (cost : ∑ i, c i ≤ ∑ i, z i) :
      c = z := by
    choose q _ hq _ using fun s => extremal share face (cash s + c) 0 hs
      (fun i => (bounds i).1.trans (bounds i).2) (fun _ => le_rfl)
    let y := peak fun s => excess (p s) (q s)
    have each (i) : z i + y i ≤ c i + receipts share y i :=
      peak_bound share face floor cash hs he binary hp hc hq i
    have bound := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at bound
    have nn (i) : 0 ≤ y i := by
      obtain ⟨s, h⟩ := peak_eq (fun r => excess (p r) (q r)) i
      exact h.ge.trans' (le_max_left _ _)
    have zero : y = 0 := funext (no_recycling share outside y nn (by linarith))
    have le (i) : z i ≤ c i := by simpa [zero, receipts] using each i
    have eq := le_antisymm (Finset.sum_le_sum (s := Finset.univ) fun i _ => le i) cost
    exact funext fun i =>
      ((Finset.sum_eq_sum_iff_of_le fun j _ => le j).mp eq i (Finset.mem_univ i)).symm
  refine ⟨ok, fun B => ⟨fun h => ⟨_, ok, h⟩, ?_⟩, rigid⟩
  rintro ⟨c, hc, cost⟩
  by_contra! h
  rw [rigid c hc (cost.trans h.le)] at cost
  exact h.not_ge cost

/-- A fixed set of essential banks, with no input clearing witnesses. -/
theorem essential_budget (essential : Set I) [DecidablePred (· ∈ essential)]
    (hs : ∀ j i, 0 ≤ share j i) (outside : ∀ j, ∑ i, share j i < 1)
    (he : ∀ s i, 0 ≤ cash s i) (hf : ∀ i, 0 ≤ face i) :
    let g := fun i => if i ∈ essential then face i else 0
    ∃ p : S → I → ℝ, (∀ s, clears share face (cash s) g (p s)) ∧
      ∀ B : ℝ, (∑ i, peak (fun s => injection share (cash s) g (p s)) i) ≤ B ↔
        ∃ c, protects share face g cash c ∧ (∑ i, c i) ≤ B := by
  intro g
  have bounds (i) : 0 ≤ g i ∧ g i ≤ face i := by
    unfold g
    split <;> simp [hf]
  have binary (i) : g i = 0 ∨ g i = face i := by unfold g; split <;> simp
  choose p _ hp _ using fun s => extremal share face (cash s) g hs hf (fun i => (bounds i).1)
  exact ⟨p, hp, (minimum_reserve share face g cash hs outside he bounds binary hp).2.1⟩

end MathEconLib.Examples.Choice.RobustBankCapital
