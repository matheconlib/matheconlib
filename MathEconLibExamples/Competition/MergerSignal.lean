/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Competition.AdaptiveMerger
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint signal design under a capital constraint

A reliable public message is sent after observing the joint state. One
encoder serves all transactions. Fees, if any, depend on the encoder.
The rotating rescue example has no fees and uses unit mass per state,
so its welfare numbers are sums. Divide by the state count for averages.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.SupplierOwnership.SecondBest.Signal

open Adaptive Shared

variable {S J M : Type} [DecidableEq M] (C : J → Cell S)

/-- Zero out both mass and harm off-message. Zero mass alone would leave
a spurious ex post protection constraint. -/
def cell (e : S → M) (m : M) (j : J) : Cell S where
  joint := (C j).joint
  damage s := if e s = m then (C j).damage s else 0
  mass s := if e s = m then (C j).mass s else 0
  nonneg s := by
    split
    · exact (C j).nonneg s
    · exact le_rfl

variable (F : Finance)

theorem allowed_iff (e : S → M) (m : M) (j : J) (d t : ℝ) :
    Allowed (cell C e m j) F d t ↔ 0 ≤ d ∧ -F.budget ≤ t ∧
      ∀ s, e s = m → d + t ≤ (C j).joint s → (C j).damage s ≤ d := by
  constructor
  · rintro ⟨hd, ht, h⟩
    exact ⟨hd, ht, fun s hs hp ↦ by simpa [cell, hs] using h s hp⟩
  · rintro ⟨hd, ht, h⟩
    refine ⟨hd, ht, fun s hp ↦ ?_⟩
    by_cases hs : e s = m
    · simpa [cell, hs] using h s hs hp
    · simpa [cell, hs] using hd

variable [Fintype S] [Fintype M]

/-- Encoding does not change welfare when posted terms ignore the signal. -/
theorem score_sum (e : S → M) (j : J) (c t : ℝ) :
    (∑ m, score (cell C e m j) F c t) = score (C j) F c t := by
  unfold score
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (e s)]
  · simp [cell]
  · intro m _ h
    simp [cell, Ne.symm h]
  · simp

variable [Nonempty M] [Fintype J] (fee : (S → M) → ℝ)

/-- Optimize over all deterministic encoders and all continuous posted terms. -/
theorem optimal_signal {B w : ℝ} (h : reaches F (cell C) fee true B w) :
    ∃ q, cost (cell C) fee true q ≤ B ∧
      optimum F (cell C) fee true B (netGain F (cell C) fee q) :=
  maximize _ _ _ h

theorem least_capital {B w : ℝ} (h : reaches F (cell C) fee true B w) :
    ∃ q, w ≤ netGain F (cell C) fee q ∧
      minimum F (cell C) fee true w (cost (cell C) fee true q) :=
  minimize _ _ _ h

section Rotation

variable {n k : ℕ}

/-- The underlying state identifies which rescue generates one unit of
net surplus. Every other rescue breaks even. Each draws one public unit. -/
def economy (j : Fin n) : Cell (Fin n) where
  joint _ := -1
  damage s := if s = j then -3 else -2
  mass _ := 1
  nonneg _ := zero_le_one

abbrev Table (n k : ℕ) := Plan (Fin n → Fin k) (Fin k) (Fin n) (Fin n)

private theorem terms (e : Fin n → Fin k) (m : Fin k) (j : Fin n) :
    draw (cell economy e m j) (-1) = 1 ∧
    levy (cell economy e m j) unitFund (-1) = -1 := by
  have hp : protection (cell economy e m j) (-1) = 0 := by
    refine le_antisymm ((protection_iff _ _ _).mpr ⟨le_rfl, ?_⟩)
      (((protection_iff _ _ _).mp le_rfl).1)
    intro s _
    change (if e s = m then (if s = j then (-3 : ℝ) else -2) else 0) ≤ 0
    split_ifs <;> norm_num
  rw [draw_eq, levy, ceiling, hp]
  norm_num [unitFund, min_def]

private theorem payoff (e : Fin n → Fin k) (m : Fin k) (j : Fin n)
    (i : Option (Fin n)) :
    gain (cell economy e m j) unitFund i =
      if e j = m then cash (cell economy e m j) i else 0 := by
  cases i with
  | none => simp [gain, cash]
  | some i =>
    change candidate (cell economy e m j) unitFund (-1) =
      if e j = m then draw (cell economy e m j) (-1) else 0
    rw [candidate, (terms e m j).2, (terms e m j).1, score, Finset.sum_eq_single j]
    · by_cases h : e j = m <;> norm_num [cell, economy, fiscal, unitFund, h]
    · intro s _ hs
      by_cases h : e s = m <;> norm_num [cell, economy, fiscal, unitFund, h, hs]
    · simp

def served (q : Table n k) :=
  Finset.univ.filter fun j ↦ (q.2 (q.1 j) j).isSome

theorem welfare_count (q : Table n k) :
    netGain unitFund (cell economy) (fun _ ↦ 0) q = (served q).card := by
  unfold netGain served
  rw [sub_zero, Finset.sum_comm, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [payoff]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  cases q.2 (q.1 j) j with
  | none => simp [cash]
  | some i => exact (terms q.1 (q.1 j) j).1

def funded (q : Table n k) (m : Fin k) :=
  Finset.univ.filter fun j ↦ (q.2 m j).isSome

variable [NeZero k]

theorem budget_iff (q : Table n k) (b : ℕ) :
    cost (cell economy) (fun _ ↦ 0) true q ≤ b ↔ ∀ m, (funded q m).card ≤ b := by
  rw [cost, zero_add]
  change pooledNeed (draws (cell economy) q) ≤ _ ↔ _
  rw [pooled_iff]
  refine forall_congr' fun m ↦ ?_
  have he : (∑ j, draws (cell economy) q m j) = ((funded q m).card : ℝ) := by
    unfold funded
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold draws
    cases q.2 m j with
    | none => simp [cash]
    | some i => exact (terms q.1 m j).1
  rw [he]
  exact Nat.cast_le

/-- Characterize all encoders that can reach the full target. No message
may pool more states than the available number of rescue slots. -/
theorem encoder_iff (e : Fin n → Fin k) (b : ℕ) :
    (∃ q : Table n k, q.1 = e ∧ cost (cell economy) (fun _ ↦ 0) true q ≤ b ∧
      (n : ℝ) ≤ netGain unitFund (cell economy) (fun _ ↦ 0) q) ↔
      ∀ m, (Finset.univ.filter fun j ↦ e j = m).card ≤ b := by
  constructor
  · rintro ⟨q, rfl, hc, hw⟩ m
    rw [welfare_count] at hw
    have hs : served q = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_le.mp hw
    refine le_trans (Finset.card_le_card ?_) ((budget_iff q b).mp hc m)
    intro j hj
    have hj' : j ∈ served q := by rw [hs]; exact Finset.mem_univ j
    have ht := (Finset.mem_filter.mp hj').2
    rw [(Finset.mem_filter.mp hj).2] at ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  · intro h
    let q : Table n k := (e, fun m j ↦ if e j = m then some j else none)
    refine ⟨q, rfl, (budget_iff q b).mpr ?_, ?_⟩
    · intro m
      have he : funded q m = Finset.univ.filter fun j ↦ e j = m := by
        ext j
        by_cases hj : e j = m <;> simp [funded, q, hj]
      rw [he]
      exact h m
    · have hs : served q = Finset.univ := by ext j; simp [served, q]
      rw [welfare_count, hs, Finset.card_univ, Fintype.card_fin]

/-- No signal can rescue more than b valuable deals per message in total. -/
theorem count_le (q : Table n k) {b : ℕ}
    (h : cost (cell economy) (fun _ ↦ 0) true q ≤ b) :
    (served q).card ≤ min n (k * b) := by
  have hs : served q ⊆ Finset.univ.biUnion (funded q) := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨q.1 j, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩
  refine le_min (by simpa using Finset.card_le_univ (served q)) ?_
  calc
    _ ≤ (Finset.univ.biUnion (funded q)).card := Finset.card_le_card hs
    _ ≤ ∑ m, (funded q m).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, b := Finset.sum_le_sum fun m _ ↦ (budget_iff q b).mp h m
    _ = _ := by simp

/-- Pack selected states into message-slot pairs. Unselected states may
reuse any message because the corresponding rescue will be declined. -/
theorem pack (T : Finset (Fin n)) (b : ℕ) (h : T.card ≤ k * b) :
    ∃ q : Table n k, served q = T ∧ cost (cell economy) (fun _ ↦ 0) true q ≤ b := by
  have hc : Fintype.card ↥T ≤ Fintype.card (Fin k × Fin b) := by simpa using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let e (j : Fin n) : Fin k := if hj : j ∈ T then (f ⟨j, hj⟩).1 else 0
  let q : Table n k := (e, fun m j ↦ if j ∈ T ∧ e j = m then some j else none)
  refine ⟨q, ?_, (budget_iff q b).mpr ?_⟩
  · ext j
    by_cases hj : j ∈ T <;> simp [served, q, hj]
  intro m
  have mem (j : Fin n) (hj : j ∈ funded q m) : j ∈ T ∧ e j = m := by
    by_contra hn
    simp [funded, q, hn] at hj
  let slot (j : ↥(funded q m)) : Fin b := (f ⟨j.val, (mem j.val j.property).1⟩).2
  have first (j : ↥(funded q m)) : (f ⟨j.val, (mem j.val j.property).1⟩).1 = m := by
    have ht := mem j.val j.property
    simpa [e, ht.1] using ht.2
  have inj : Function.Injective slot := by
    intro i j hij
    have he : (⟨i.val, (mem i.val i.property).1⟩ : ↥T) =
        ⟨j.val, (mem j.val j.property).1⟩ :=
      f.injective (Prod.ext ((first i).trans (first j).symm) hij)
    exact Subtype.ext (congrArg (fun t : ↥T ↦ t.val) he)
  simpa using Fintype.card_le_of_injective slot inj

/-- Exact welfare over all joint signals and continuous posted policies. -/
theorem frontier (n k b : ℕ) [NeZero k] :
    optimum unitFund (cell (M := Fin k) (economy (n := n))) (fun _ ↦ 0) true b
      (min n (k * b) : ℕ) := by
  have hn : Fintype.card (Fin (min n (k * b))) ≤ Fintype.card (Fin n) := by simp
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  let T := Finset.univ.map f
  have hT : T.card = min n (k * b) := by simp [T]
  obtain ⟨q, hs, hc⟩ := pack (k := k) T b (hT.trans_le (min_le_right _ _))
  refine ⟨(reaches_iff _ _ _ _ _ _).mpr ⟨q, hc, ?_⟩, ?_⟩
  · rw [welfare_count, hs, hT]
  · intro w hw
    obtain ⟨r, hr, hl⟩ := (reaches_iff unitFund (cell (M := Fin k) (economy (n := n)))
      (fun _ ↦ 0) true b w).mp hw
    rw [welfare_count] at hl
    exact hl.trans (Nat.cast_le.mpr (count_le r hr))

def full (n k b : ℕ) [NeZero k] :=
  reaches unitFund (cell (M := Fin k) (economy (n := n))) (fun _ ↦ 0) true b n

theorem full_iff (n k b : ℕ) [NeZero k] : full n k b ↔ n ≤ k * b := by
  have h := frontier n k b
  constructor
  · intro hf
    have ht : (n : ℝ) ≤ (↑(min n (k * b)) : ℝ) := h.2 hf
    exact (Nat.cast_le.mp ht).trans (min_le_right _ _)
  · intro hl
    rw [min_eq_left hl] at h
    exact h.1

/-- A fixed-length reliable channel has at most two to the bits messages. -/
theorem bits_iff (n bits b : ℕ) : full n (2 ^ bits) b ↔ n ≤ 2 ^ bits * b :=
  full_iff _ _ _

/-- Ceiling division gives the least capital, including unused messages. -/
def required (n k : ℕ) := (n + k - 1) / k

theorem required_le (n k b : ℕ) [NeZero k] : required n k ≤ b ↔ n ≤ k * b := by
  have hk := NeZero.pos k
  rw [required, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul, Nat.mul_comm b k]
  omega

theorem capital_iff (n k b : ℕ) [NeZero k] : full n k b ↔ required n k ≤ b := by
  rw [full_iff, required_le]

/-- The minimum is sharp even against fractional intervention reserves. -/
theorem exact_capital (n k : ℕ) [NeZero n] [NeZero k] :
    minimum unitFund (cell (M := Fin k) (economy (n := n))) (fun _ ↦ 0) true n
      (required n k) := by
  refine ⟨(capital_iff n k _).mpr le_rfl, ?_⟩
  intro B h
  obtain ⟨q, hc, hw⟩ := (reaches_iff unitFund (cell (M := Fin k) (economy (n := n)))
    (fun _ ↦ 0) true B n).mp h
  by_contra! hlt
  have hn : 0 < required n k := by
    by_contra! hz
    have ht := (required_le n k 0).mp hz
    simp [NeZero.ne n] at ht
  have hq : cost (cell economy) (fun _ ↦ 0) true q ≤ (↑(required n k - 1) : ℝ) := by
    apply (budget_iff q (required n k - 1)).mpr
    intro m
    have hcost : (↑(funded q m).card : ℝ) ≤ B := by
      rw [cost, zero_add] at hc
      have hu := (pooled_iff (draws (cell economy) q) B).mp hc m
      unfold funded
      rw [← Finset.sum_boole]
      refine le_trans (Finset.sum_le_sum ?_) hu
      intro j _
      unfold draws
      cases q.2 m j with
      | none => simp [cash]
      | some i => exact (terms q.1 m j).1.ge
    have hl : (funded q m).card < required n k := Nat.cast_lt.mp (hcost.trans_lt hlt)
    omega
  have he : full n k (required n k - 1) := (reaches_iff _ _ _ _ _ _).mpr ⟨q, hq, hw⟩
  have := (capital_iff _ _ _).mp he
  omega

/-- The least number of reliable bits for a given capital allocation. -/
theorem minimum_bits (n b : ℕ) (hb : 0 < b) :
    ∃ r, IsLeast {d : ℕ | full n (2 ^ d) b} r ∧
      ∀ d : ℕ, r ≤ d ↔ n ≤ 2 ^ d * b := by
  have h : ∃ d : ℕ, n ≤ 2 ^ d * b :=
    ⟨n, (Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_right _ hb)⟩
  let r := Nat.find h
  have hr : n ≤ 2 ^ r * b := Nat.find_spec h
  refine ⟨r, ⟨(bits_iff _ _ _).mpr hr, fun {d} hd ↦
    Nat.find_min' h ((bits_iff _ _ _).mp hd)⟩, fun d ↦ ?_⟩
  exact ⟨fun hd ↦ hr.trans (Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) hd)),
    fun hd ↦ Nat.find_min' h hd⟩

end Rotation

end MathEconLibExamples.SupplierOwnership.SecondBest.Signal
