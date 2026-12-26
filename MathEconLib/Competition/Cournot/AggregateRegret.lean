/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Competition.Cournot.Linear
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FunProp

/-!
# Sharp external regret tests from aggregate Cournot output

An observer knows the total quantity on each date but not its division among firms.
Demand and common marginal cost may vary by date. The comparator is one fixed
nonnegative quantity per firm across dates. Gains are summed, without normalization
or truncation at zero, and deviations move the market price.

* `exists_allocation_regret_le_iff`: equal sharing minimizes the largest gain.
* `forall_allocation_regret_le_iff`: with at least two firms, at most one more
  test than the number of dates suffices for a bound uniform over all allocations.
* `attainable_regret_iff`: every value between these two sharp bounds is realizable.

At a fixed deviation, gain is affine in own realized output. Averaging yields the
first test. For the second, give one firm the whole market exactly on dates when
the coefficient is nonnegative. These dates form a lower level set of the
observed net price divided by the slope. Each candidate history then needs just
one constrained quadratic maximization, including the shutdown corner.

This uses the untruncated linear market in `Cournot.Linear`. It tests compatibility
of a finite record and makes no assumption about the process that generated it.
-/

@[expose] public noncomputable section

namespace MathEconLib.Competition.Cournot

open Finset

variable {T : Type*} [Fintype T] {n : ℕ}

/-- A nonnegative allocation of the observed total on each date. -/
def Allocates (Q : T → ℝ) (q : T → Fin n → ℝ) : Prop :=
  (∀ t i, 0 ≤ q t i) ∧ ∀ t, ∑ i, q t i = Q t

/-- Every firm's total gain from each fixed nonnegative quantity is at most `ε`. -/
def ExternalRegretLE (a b k : T → ℝ) (q : T → Fin n → ℝ) (ε : ℝ) : Prop :=
  ∀ (i : Fin n) (x : ℝ), 0 ≤ x →
    ∑ t, (profit (a t) (b t) (k t) i (Function.update (q t) i x) -
      profit (a t) (b t) (k t) i (q t)) ≤ ε

/-- Best fixed deviation gain for a firm with output record `z`, given net
prices `p` and demand slopes `b`. The formula applies when the slopes sum
to a positive number. -/
def fixedGain (p b z : T → ℝ) : ℝ :=
  (max (∑ t, (p t + b t * z t)) 0) ^ 2 / (4 * ∑ t, b t) - ∑ t, p t * z t

/-- A candidate extreme record. The firm gets all output up to a cutoff in
net price divided by slope. The extra index `none` gives the zero record. -/
def cutoffOutput (p b Q : T → ℝ) : Option T → T → ℝ
  | none, _ => 0
  | some s, t => if p t / b t ≤ p s / b s then Q t else 0

namespace AggregateRegret

private def gain (p b z : T → ℝ) (x : ℝ) : ℝ :=
  ∑ t, (x - z t) * (p t - b t * x)

private theorem reduce_regret {a b k Q : T → ℝ} {q : T → Fin n → ℝ} {ε : ℝ}
    (hq : Allocates Q q) :
    ExternalRegretLE a b k q ε ↔ ∀ (i : Fin n) (x : ℝ), 0 ≤ x →
      gain (fun t => a t - b t * Q t - k t) b (fun t => q t i) x ≤ ε := by
  have eq (i : Fin n) (x : ℝ) (t : T) :
      profit (a t) (b t) (k t) i (Function.update (q t) i x) -
        profit (a t) (b t) (k t) i (q t) =
        (x - q t i) * (a t - b t * Q t - k t - b t * x) := by
    have hs : (∑ j, Function.update (q t) i x j) = x + (Q t - q t i) := by
      rw [sum_update_of_mem (mem_univ i), ← hq.2 t, sdiff_singleton_eq_erase,
        ← sum_erase_add _ _ (mem_univ i), add_sub_cancel_right]
    simp only [profit, Function.update_self, hs, hq.2 t]
    ring
  simp only [ExternalRegretLE, eq, gain]

private theorem quadratic (A B C ε : ℝ) (hB : 0 < B) :
    (∀ x : ℝ, 0 ≤ x → A * x - B * x ^ 2 - C ≤ ε) ↔
      (max A 0) ^ 2 / (4 * B) - C ≤ ε := by
  rcases le_total A 0 with h | h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0), zero_div]
    constructor
    · intro H
      simpa using H 0 le_rfl
    · intro H x hx
      linarith [mul_nonpos_of_nonpos_of_nonneg h hx, mul_nonneg hB.le (sq_nonneg x)]
  rw [max_eq_left h, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 4 * B)]
  constructor
  · intro H
    have he : 2 * B * (A / (2 * B)) = A := mul_div_cancel₀ A (by positivity)
    have H' := mul_le_mul_of_nonneg_left
      (H (A / (2 * B)) (by positivity)) (show 0 ≤ 4 * B by positivity)
    have hz : (A - 2 * B * (A / (2 * B))) ^ 2 = 0 := by rw [he]; ring
    linarith
  · intro H x _
    apply le_of_mul_le_mul_left _ (show 0 < 4 * B by positivity)
    linarith [sq_nonneg (A - 2 * B * x)]

private theorem gain_le_iff (p b z : T → ℝ) (ε : ℝ) (hb : 0 < ∑ t, b t) :
    (∀ x : ℝ, 0 ≤ x → gain p b z x ≤ ε) ↔ fixedGain p b z ≤ ε := by
  have expand (x : ℝ) : gain p b z x =
      (∑ t, (p t + b t * z t)) * x - (∑ t, b t) * x ^ 2 - ∑ t, p t * z t := by
    simp only [gain, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    ring
  simp only [expand, fixedGain, quadratic _ _ _ _ hb]

private theorem average (p b : T → ℝ) (x : ℝ) {Q : T → ℝ} {q : T → Fin n → ℝ}
    (hn : 0 < n) (hq : Allocates Q q) :
    (∑ i, gain p b (fun t => q t i) x) = n * gain p b (fun t => Q t / n) x := by
  unfold gain
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← sum_mul, sum_sub_distrib, hq.2 t, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_sub (n : ℝ) x, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]

end AggregateRegret

open AggregateRegret

/-- Exact compatibility test from total output alone. For a common regret
budget, equal division on every date is always a witness when any witness exists. -/
theorem exists_allocation_regret_le_iff (n : ℕ) (hn : 0 < n) (a b k Q : T → ℝ)
    (hb : 0 < ∑ t, b t) (hQ : ∀ t, 0 ≤ Q t) (ε : ℝ) :
    (∃ q : T → Fin n → ℝ, Allocates Q q ∧ ExternalRegretLE a b k q ε) ↔
      fixedGain (fun t => a t - b t * Q t - k t) b (fun t => Q t / n) ≤ ε := by
  rw [← gain_le_iff _ _ _ _ hb]
  constructor
  · rintro ⟨q, hq, H⟩ x hx
    have h := sum_le_sum (s := univ) fun i _ => (reduce_regret hq).mp H i x hx
    rw [average _ _ _ hn hq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact le_of_mul_le_mul_left h (by positivity : (0 : ℝ) < n)
  · intro H
    let q : T → Fin n → ℝ := fun t _ => Q t / n
    have hq : Allocates Q q := by
      refine ⟨fun t _ => div_nonneg (hQ t) (by positivity), ?_⟩
      intro t
      simp [q, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    exact ⟨q, hq, (reduce_regret hq).mpr fun _ => H⟩

namespace AggregateRegret

omit [Fintype T] in
private theorem realize (hn : 2 ≤ n) (Q z : T → ℝ) (hz : ∀ t, 0 ≤ z t)
    (hle : ∀ t, z t ≤ Q t) :
    ∃ (q : T → Fin n → ℝ) (i : Fin n), Allocates Q q ∧ (fun t => q t i) = z := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hne : i ≠ j := by simp [i, j]
  let q (t : T) (l : Fin n) := (if l = i then z t else 0) +
    (if l = j then Q t - z t else 0)
  refine ⟨q, i, ⟨?_, ?_⟩, ?_⟩
  · intro t l
    unfold q
    split_ifs <;> linarith [hz t, hle t]
  · intro t
    simp [q, sum_add_distrib]
  · funext t
    simp [q, hne]

omit [Fintype T] in
private theorem realize_cutoff (hn : 2 ≤ n) (p b Q : T → ℝ) (hQ : ∀ t, 0 ≤ Q t)
    (s : Option T) :
    ∃ (q : T → Fin n → ℝ) (i : Fin n), Allocates Q q ∧
      (fun t => q t i) = cutoffOutput p b Q s := by
  have hbounds (t : T) : 0 ≤ cutoffOutput p b Q s t ∧ cutoffOutput p b Q s t ≤ Q t := by
    cases s with
    | none => exact ⟨le_rfl, hQ t⟩
    | some u =>
      simp only [cutoffOutput]
      split <;> simp [hQ t]
  exact realize hn Q (cutoffOutput p b Q s)
    (fun t => (hbounds t).1) (fun t => (hbounds t).2)

private theorem cutoff (p b Q : T → ℝ) (hb : ∀ t, 0 < b t) (x : ℝ) :
    ∃ s : Option T, ∀ z : T → ℝ, (∀ t, 0 ≤ z t) → (∀ t, z t ≤ Q t) →
      gain p b z x ≤ gain p b (cutoffOutput p b Q s) x := by
  classical
  let L := univ.filter fun t => p t / b t ≤ x
  have pick : ∃ s : Option T, ∀ t,
      cutoffOutput p b Q s t = if p t / b t ≤ x then Q t else 0 := by
    by_cases h : L.Nonempty
    · obtain ⟨s, hs, hmax⟩ := exists_max_image L (fun t => p t / b t) h
      refine ⟨some s, fun t => ?_⟩
      have hiff : p t / b t ≤ p s / b s ↔ p t / b t ≤ x :=
        ⟨fun e => e.trans (mem_filter.mp hs).2,
          fun e => hmax t (mem_filter.mpr ⟨mem_univ _, e⟩)⟩
      simp only [cutoffOutput, hiff]
    · refine ⟨none, fun t => ?_⟩
      have hn : ¬p t / b t ≤ x := fun e => h ⟨t, mem_filter.mpr ⟨mem_univ _, e⟩⟩
      simp [cutoffOutput, hn]
  obtain ⟨s, hs⟩ := pick
  refine ⟨s, fun z hz hle => sum_le_sum fun t _ => ?_⟩
  rw [hs]
  split
  next h =>
    have he := (div_le_iff₀ (hb t)).mp h
    exact mul_le_mul_of_nonpos_right (sub_le_sub_left (hle t) x)
      (sub_nonpos.mpr (by rw [mul_comm]; exact he))
  next h =>
    have he := (le_div_iff₀ (hb t)).mp (le_of_not_ge h)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hz t) x)
      (sub_nonneg.mpr (by rw [mul_comm]; exact he))

end AggregateRegret

/-- Exact guarantee for every hidden allocation. It suffices to test a zero
record and one market-share cutoff per date. Each test is attainable by one
firm, with a second firm absorbing the remaining output. -/
theorem forall_allocation_regret_le_iff [Nonempty T] (n : ℕ) (hn : 2 ≤ n)
    (a b k Q : T → ℝ) (hb : ∀ t, 0 < b t) (hQ : ∀ t, 0 ≤ Q t) (ε : ℝ) :
    (∀ q : T → Fin n → ℝ, Allocates Q q → ExternalRegretLE a b k q ε) ↔
      let p := fun t => a t - b t * Q t - k t
      ∀ s : Option T, fixedGain p b (cutoffOutput p b Q s) ≤ ε := by
  let p := fun t => a t - b t * Q t - k t
  have hsum : 0 < ∑ t, b t := sum_pos (fun t _ => hb t) univ_nonempty
  change _ ↔ ∀ s : Option T, fixedGain p b (cutoffOutput p b Q s) ≤ ε
  constructor
  · intro H s
    obtain ⟨q, i, hq, hi⟩ := realize_cutoff hn p b Q hQ s
    apply (gain_le_iff p b _ ε hsum).mp
    rw [← hi]
    exact (reduce_regret hq).mp (H q hq) i
  · intro H q hq
    apply (reduce_regret hq).mpr
    intro i x hx
    obtain ⟨s, hs⟩ := cutoff p b Q hb x
    have upper (t : T) : q t i ≤ Q t := by
      rw [← hq.2 t]
      exact single_le_sum (fun j _ => hq.1 t j) (mem_univ i)
    exact (hs (fun t => q t i) (fun t => hq.1 t i) upper).trans
      ((gain_le_iff p b _ ε hsum).mpr (H s) x hx)

/-- The entire interval between the best and worst compatible regret levels is
attained. The inner equivalence says that `r` is the exact least bound on all
fixed deviations in the constructed allocation. -/
theorem attainable_regret_iff [Nonempty T] (n : ℕ) (hn : 2 ≤ n)
    (a b k Q : T → ℝ) (hb : ∀ t, 0 < b t) (hQ : ∀ t, 0 ≤ Q t) (r : ℝ) :
    (∃ q : T → Fin n → ℝ, Allocates Q q ∧ ∀ ε : ℝ, ExternalRegretLE a b k q ε ↔ r ≤ ε) ↔
      let p := fun t => a t - b t * Q t - k t
      fixedGain p b (fun t => Q t / n) ≤ r ∧
        ∃ s : Option T, r ≤ fixedGain p b (cutoffOutput p b Q s) := by
  let p := fun t => a t - b t * Q t - k t
  have hn' : 0 < n := by omega
  have hs : 0 < ∑ t, b t := sum_pos (fun t _ => hb t) univ_nonempty
  change _ ↔ fixedGain p b (fun t => Q t / n) ≤ r ∧
    ∃ s : Option T, r ≤ fixedGain p b (cutoffOutput p b Q s)
  constructor
  · rintro ⟨q, hq, H⟩
    refine ⟨(exists_allocation_regret_le_iff n hn' a b k Q hs hQ r).mp
      ⟨q, hq, (H r).mpr le_rfl⟩, ?_⟩
    obtain ⟨s, _, hmax⟩ := exists_max_image univ
      (fun s => fixedGain p b (cutoffOutput p b Q s)) univ_nonempty
    exact ⟨s, (H _).mp ((forall_allocation_regret_le_iff n hn a b k Q hb hQ _).mpr
      (fun j => hmax j (mem_univ j)) q hq)⟩
  rintro ⟨hl, s, hr⟩
  obtain ⟨q, i, hq, hi⟩ := realize_cutoff hn p b Q hQ s
  let path (u : ℝ) (t : T) (j : Fin n) := (1 - u) * (Q t / n) + u * q t j
  have feasible (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : Allocates Q (path u) := by
    constructor
    · intro t j
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (div_nonneg (hQ t) (by positivity)))
        (mul_nonneg hu.1 (hq.1 t j))
    · intro t
      simp only [path, sum_add_distrib, ← mul_sum, hq.2 t, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
      ring
  let f (j : Fin n) (u : ℝ) := fixedGain p b (fun t => path u t j)
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ _⟩
  let F (u : ℝ) := univ.sup' hne (fun j => f j u)
  have hc : Continuous F := by
    apply Continuous.finset_sup'_apply (f := f) hne
    intro j _
    unfold f fixedGain path
    fun_prop
  have h0 : F 0 ≤ r := by
    apply sup'_le _ _
    intro j _
    simpa [f, path] using hl
  have h1 : r ≤ F 1 := by
    apply hr.trans
    rw [← hi]
    simpa only [F, f, path, sub_self, zero_mul, zero_add, one_mul] using
      (le_sup' (fun j => f j 1) (mem_univ i))
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show r ∈ Set.Icc (F 0) (F 1) from ⟨h0, h1⟩)
  refine ⟨path u, feasible u hu, fun ε => ?_⟩
  rw [reduce_regret (feasible u hu), ← he]
  simp only [F, sup'_le_iff, mem_univ, forall_const, gain_le_iff _ _ _ _ hs]
  rfl

end MathEconLib.Competition.Cournot
