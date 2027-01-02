/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.AdaptiveRecovery
public import MathEconLibExamples.Process.NoisyRecovery
import Mathlib.Tactic.Linarith

/-!
# Optimal investment and dispatch with noisy disruption reports

Lift a policy to columns indexed by report and activity. Apply delivery
and capacity tests only on possible state/report pairs. Tie the investment
columns across all reports, so a better report cannot change the timing of
investment. Comparing attained bills gives the exact information premium.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open MathEconLib.Optimization.FiniteLP MathEconLib.Probability

variable {I S J R U V K : Type*} [Fintype I] [Fintype S] [Fintype V] [Fintype U]
  {G : S × J → I → ℝ} {H : S → R → I → ℝ} {d : S × J → ℝ} {b : S → R → ℝ}
  {π : FinDist S} {c : S → I → ℝ} {a : K → I}
  {p : S → FinDist V} {x : V → I → ℝ}

/-- A report-contingent policy with nonnegative levels even off support
and a common investment decision at all designated coordinates. -/
def Implementable (G : S × J → I → ℝ) (H : S → R → I → ℝ) (d : S × J → ℝ)
    (b : S → R → ℝ) (a : K → I) (p : S → FinDist V) (x : V → I → ℝ) : Prop :=
  (∀ v i, 0 ≤ x v i) ∧ Reliable G H d b p x ∧ ∀ v w k, x v (a k) = x w (a k)

/-- Expected bill with state-dependent activity prices. -/
noncomputable def expectedBill (π : FinDist S) (c : S → I → ℝ) (p : S → FinDist V)
    (x : V → I → ℝ) : ℝ := ∑ s, π.pmf s * ∑ v, (p s).pmf v * total (c s) (x v)

/-- An attained minimum for the specified information structure. -/
def Optimal (G : S × J → I → ℝ) (H : S → R → I → ℝ) (d : S × J → ℝ)
    (b : S → R → ℝ) (a : K → I) (π : FinDist S) (c : S → I → ℝ)
    (p : S → FinDist V) (x : V → I → ℝ) : Prop :=
  Implementable G H d b a p x ∧ ∀ z, Implementable G H d b a p z →
    expectedBill π c p x ≤ expectedBill π c p z

private theorem flatten_cost (π : FinDist S) (c : S → I → ℝ) (p : S → FinDist V)
    (x : V → I → ℝ) :
    total (fun vi : V × I ↦ ∑ s, π.pmf s * (p s).pmf vi.1 * c s vi.2) (Function.uncurry x) =
      expectedBill π c p x := by
  unfold total dotProduct expectedBill
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair, total, dotProduct, Finset.mul_sum, mul_assoc]

private theorem select_row [DecidableEq V] (v : V) (r : I → ℝ) (x : V → I → ℝ) :
    total (fun vi : V × I ↦ if vi.1 = v then r vi.2 else 0) (Function.uncurry x) =
      total r (x v) := by
  simp [total, dotProduct, Fintype.sum_prod_type_right]

/-- Finite noisy recovery has an optimum whenever feasible at nonnegative prices.
No lower probability bound or bounded feasible set is required. -/
theorem optimal_exists [Finite K] [Finite J] [Finite R]
    (hx : Implementable G H d b a p x) (π : FinDist S) (hc : ∀ s i, 0 ≤ c s i) :
    ∃ y, Optimal G H d b a π c p y := by
  classical
  let T := {sv : S × V // 0 < (p sv.1).pmf sv.2}
  let L : T × J → V × I → ℝ := fun tj vi ↦
    if vi.1 = tj.1.val.2 then G (tj.1.val.1, tj.2) vi.2 else 0
  let M : T × R → V × I → ℝ := fun tr vi ↦
    if vi.1 = tr.1.val.2 then H tr.1.val.1 tr.2 vi.2 else 0
  let e : T × J → ℝ := fun tj ↦ d (tj.1.val.1, tj.2)
  let m : T × R → ℝ := fun tr ↦ b tr.1.val.1 tr.2
  let C : V × I → ℝ := fun vi ↦ ∑ s, π.pmf s * (p s).pmf vi.1 * c s vi.2
  let A : V → K → V × I := fun v k ↦ (v, a k)
  have eqv (z : V → I → ℝ) :
      Implementable G H d b a p z ↔
      Secures L M e m (Function.uncurry z) ∧ Agrees A (fun _ ↦ ()) (Function.uncurry z) := by
    constructor
    · rintro ⟨hn, hr, he⟩
      refine ⟨⟨fun vi ↦ hn vi.1 vi.2, ?_, ?_⟩, fun v w _ k ↦ he v w k⟩
      · rintro ⟨⟨⟨s,v⟩, h⟩, j⟩
        simp only [e, L, select_row]
        exact (hr s v h).2.1 ((), j)
      · rintro ⟨⟨⟨s,v⟩, h⟩, r⟩
        simp only [m, M, select_row]
        exact (hr s v h).2.2 r
    · rintro ⟨⟨hn, hd, hb⟩, he⟩
      refine ⟨fun v i ↦ hn (v,i), fun s v h ↦ ⟨fun i ↦ hn (v,i), ?_, ?_⟩,
        fun v w k ↦ he v w rfl k⟩
      · intro j
        have t := hd (⟨(s,v),h⟩, j.2)
        simp only [L, e, select_row] at t
        exact t
      · intro r
        have t := hb (⟨(s,v),h⟩, r)
        simp only [M, m, select_row] at t
        exact t
  have hn (vi) : 0 ≤ C vi := Finset.sum_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg (π.nonneg s) ((p s).nonneg vi.1)) (hc s vi.2)
  obtain ⟨y, hy⟩ := best_exists ((eqv x).mp hx).1 ((eqv x).mp hx).2 hn
  refine ⟨Function.curry y, (eqv _).mpr ⟨hy.1, hy.2.1⟩, fun z hz ↦ ?_⟩
  rw [← flatten_cost, ← flatten_cost]
  exact hy.2.2 _ ((eqv z).mp hz).1 ((eqv z).mp hz).2

/-- A better report implements the garbled policy without changing
investment or the expected bill. -/
theorem implement_garbling (q : S → FinDist U) (k : U → FinDist V)
    (hx : Implementable G H d b a (fun s ↦ FinDist.finMixture (q s) k) x)
    (π : FinDist S) (c : S → I → ℝ) :
    Implementable G H d b a q (fun u ↦ blend (k u) x) ∧
    expectedBill π c q (fun u ↦ blend (k u) x) =
      expectedBill π c (fun s ↦ FinDist.finMixture (q s) k) x := by
  refine ⟨⟨?_, reliable_transfer q k x hx.2.1, ?_⟩, ?_⟩
  · intro u i
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg ((k u).nonneg v) (hx.1 v i)
  · intro u w j
    obtain ⟨v, _⟩ := (k u).exists_pmf_pos
    exact (blend_fixed (k u) x (a j) (x v (a j)) (fun t ↦ hx.2.2 t v j)).trans
      (blend_fixed (k w) x (a j) (x v (a j)) (fun t ↦ hx.2.2 t v j)).symm
  · unfold expectedBill
    exact Finset.sum_congr rfl fun s _ ↦ congrArg (fun z ↦ π.pmf s * z)
      (transfer_bill (q s) k x (c s))

/-- The exact premium is nonnegative. It is strictly positive iff the
transferred coarse optimum fails to be optimal with the better report.
This criterion works for any choice among tied coarse minimizers. -/
theorem information_premium (q : S → FinDist U) (k : U → FinDist V)
    (hx : Optimal G H d b a π c (fun s ↦ FinDist.finMixture (q s) k) x)
    {y : U → I → ℝ} (hy : Optimal G H d b a π c q y) :
    let gain := expectedBill π c (fun s ↦ FinDist.finMixture (q s) k) x - expectedBill π c q y
    0 ≤ gain ∧ (0 < gain ↔ ¬ Optimal G H d b a π c q (fun u ↦ blend (k u) x)) := by
  obtain ⟨hz, he⟩ := implement_garbling q k hx.1 π c
  dsimp only
  rw [← he]
  refine ⟨sub_nonneg.mpr (hy.2 _ hz), ?_, ?_⟩
  · exact fun h ho ↦ (sub_pos.mp h).not_ge (ho.2 y hy.1)
  · intro h
    by_contra! hle
    exact h ⟨hz, fun z h' ↦ (sub_nonpos.mp hle).trans (hy.2 z h')⟩

/-- A report fee is affordable exactly up to the difference between
the two attained bills. This includes ties and noncomparable experiments. -/
theorem report_fee (hx : Optimal G H d b a π c p x)
    {q : S → FinDist U} {y : U → I → ℝ} (hy : Optimal G H d b a π c q y) (fee : ℝ) :
    (∃ z, Implementable G H d b a q z ∧
      ∀ w, Implementable G H d b a p w → expectedBill π c q z + fee ≤ expectedBill π c p w) ↔
      fee ≤ expectedBill π c p x - expectedBill π c q y := by
  constructor
  · rintro ⟨z, hz, h⟩
    linarith [h x hx.1, hy.2 z hz]
  · intro h
    exact ⟨y, hy.1, fun w hw ↦ by linarith [hx.2 w hw]⟩

end MathEconLibExamples.Recovery
