/-
Copyright (c) 2026 Yuanhongde Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhongde Wang
-/
module

public import MathEconLib.GameTheory.Strategic.BestResponse
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When is a two-sender signaling profile Nash?

Two senders commit simultaneously to state-dependent lotteries over a common alphabet.
Signals are independent conditional on the state. The receiver observes the policies and
both signals and chooses a pure optimal action, with arbitrary tie selection. The second
sender's labels test the probabilities used by the first. At the proposed profile the
second sender already earns the entire nonreference mass. The first can gain exactly one
reference cell if and only if the indexed triples have an exact-one assignment.

The reusable step `mem_bestResponses_iff_reference_scores` characterizes best responses
by the scores of messages used at the reference state. The example proves its payoff,
upper-bound and attainment hypotheses, rather than assuming an optimal policy exists.
For n variables and m triples, the candidate earns (n + m) / D, where D is the sum of
the test table. In `assignment_gain` a satisfying assignment earns one more point before
normalization. As in the source Lean proof, it reuses the candidate's active label rather
than the fresh label used in the paper; only the loads matter at these strict optima.

The strategic actions are whole policies, not realized messages. The proof of
`isNash_iff_no_assignment` covers arbitrary real stochastic deviations, even ones splitting
the reference state over many messages. It does not establish a computational complexity
bound, mixed receiver tie rules, local deviations or the opposing-sender construction.

## References

* Yuanhongde Wang (2026), *Verifying Nash equilibrium in multi-sender persuasion*,
  [preprint](https://doi.org/10.5281/zenodo.25226399), §§2–3, Lemmas 2–3 and the
  equilibrium equivalence in the proof of Theorem 1. Adapted from the author's
  [Lean development](https://github.com/zianyan233/multi-sender-persuasion-conp-hardness/blob/5f49a2bb676937fd74b3bc76fb7e19a7891c1b66/lean/Persuasion.lean).
* Safwan Hossain, Tonghan Wang, Tao Lin, Yiling Chen, David C. Parkes and Haifeng Xu
  (2024), [*Multi-Sender Persuasion: A Computational Perspective*](https://proceedings.mlr.press/v235/hossain24c.html),
  ICML, PMLR 235, 18944–18971, Definitions 1–2 and the unnumbered equilibrium
  verification conjecture at the end of §3.1 (PDF p. 5).
-/

noncomputable section

open Finset MathEconLib.Probability MathEconLib.GameTheory MathEconLib.Choice

namespace MathEconLib.Examples.GameTheory.TwoSenderPersuasion

variable {V C : Type}

/-- A clause names three positions; the same variable may occur more than once. -/
abbrev Triples (V C : Type) := C → V × V × V

def satisfies (F : Triples V C) (b : V → Bool) : Prop :=
  ∀ c, (b (F c).1).toNat + (b (F c).2.1).toNat + (b (F c).2.2).toNat = 1

inductive Action where
  | low | middle | high
  deriving DecidableEq

open Action

/-- Receiver utilities weighted by reference and remaining mass. No division at null cells. -/
def score (r x : ℝ) : Action → ℝ
  | low => 19 * r - 20 * x
  | middle => 0
  | high => 20 * x - 21 * r

def point (a : Action) : ℕ := if a = middle then 1 else 0

def band (r x : ℝ) : Prop := 19 * r ≤ 20 * x ∧ 20 * x ≤ 21 * r

theorem band_of_point {r x : ℝ} {a : Action} (h : ∀ d, score r x d ≤ score r x a)
    (ha : point a = 1) : band r x := by
  have he : a = middle := by simpa [point] using ha
  subst a
  have hl := h low
  have hh := h high
  simp only [score] at hl hh
  constructor <;> linarith

theorem point_at_center {a : Action} (h : ∀ d, score 1 1 d ≤ score 1 1 a) :
    point a = 1 := by
  have hm := h middle
  cases a <;> norm_num [point, score] at *

theorem point_off_center {x : ℝ} {a : Action} (h : ∀ d, score 1 x d ≤ score 1 x a)
    (hx : x ≤ 1 / 2 ∨ x = 2) : point a = 0 := by
  by_contra hn
  have hb := band_of_point h (by unfold point at *; split <;> simp_all)
  unfold band at hb
  rcases hx with hx | hx <;> linarith

/-- Closed bounds include both possible ties with the middle action. -/
theorem decode {r s x y z : ℝ} (hr : 0 < r) (hs : band r (2 * s))
    (hc : band r ((x + y + z + s) / 3)) (a b d : Bool)
    (hx : if a then band r (2 * x) else band r x)
    (hy : if b then band r (2 * y) else band r y)
    (hz : if d then band r (2 * z) else band r z) :
    a.toNat + b.toNat + d.toNat = 1 := by
  cases a <;> cases b <;> cases d <;> norm_num [band] at * <;> linarith

/-- The bonus, one label per clause and two tests per variable. -/
abbrev Signal (V C : Type) := Option (C ⊕ (V ⊕ V))
abbrev clause (c : C) : Signal V C := some (.inl c)
abbrev twice (v : V) : Signal V C := some (.inr (.inl v))
abbrev once (v : V) : Signal V C := some (.inr (.inr v))

def load (F : Triples V C) (s : ℝ) (x : V → ℝ) : Signal V C → ℝ
  | none => 2 * s
  | some (.inl c) => (x (F c).1 + x (F c).2.1 + x (F c).2.2 + s) / 3
  | some (.inr (.inl v)) => 2 * x v
  | some (.inr (.inr v)) => x v

variable [Fintype V] [Fintype C]

def count (a : Signal V C → Action) : ℕ := ∑ t, point (a t)

theorem split_count (a : Signal V C → Action) :
    count a = point (a none) + ((∑ c, point (a (clause c))) +
      ∑ v, (point (a (twice v)) + point (a (once v)))) := by
  simp only [count, Fintype.sum_option, Fintype.sum_sum_type, sum_add_distrib,
    clause, twice, once]

theorem saturation {I : Type} [Fintype I] (f : I → ℕ) (hf : ∀ i, f i ≤ 1) :
    (∑ i, f i) ≤ Fintype.card I ∧ ((∑ i, f i) = Fintype.card I → ∀ i, f i = 1) := by
  have h : ∀ i ∈ (univ : Finset I), f i ≤ 1 := fun i _ ↦ hf i
  simpa using And.intro (sum_le_sum h) (sum_eq_sum_iff_of_le h).mp

/-- At positive reference mass the two tests for a variable cannot both pay.
Beating n + m therefore requires the bonus, every clause and one test per variable. -/
theorem count_bound {F : Triples V C} {s r : ℝ} {x : V → ℝ}
    {a : Signal V C → Action} (hr : 0 < r)
    (h : ∀ t d, score r (load F s x t) d ≤ score r (load F s x t) (a t)) :
    count a ≤ Fintype.card V + Fintype.card C + 1 ∧
      (Fintype.card V + Fintype.card C < count a → ∃ b, satisfies F b) := by
  have hp := saturation (fun v ↦ point (a (twice v)) + point (a (once v))) (by
    intro v
    by_contra! hn
    have he : point (a (twice v)) = 1 ∧ point (a (once v)) = 1 := by
      unfold point at *
      split_ifs at * <;> omega
    have hl : band r (2 * x v) := band_of_point (h (twice v)) he.1
    have hu : band r (x v) := band_of_point (h (once v)) he.2
    unfold band at hl hu
    linarith)
  have hc := saturation (fun c ↦ point (a (clause c))) (by
    intro c; unfold point; split <;> omega)
  have hw : point (a none) ≤ 1 := by unfold point; split <;> omega
  rw [split_count]
  refine ⟨by omega, fun hfull ↦ ?_⟩
  have hv := hp.2 (by omega)
  have ht := hc.2 (by omega)
  have hs : band r (2 * s) := band_of_point (h none) (by omega)
  let b := fun v ↦ decide (a (twice v) = middle)
  have hb (v : V) : if b v then band r (2 * x v) else band r (x v) := by
    split
    next he => exact band_of_point (h (twice v)) (by simpa [b, point] using he)
    next he =>
      have hz : point (a (twice v)) = 0 := by simpa [point, b] using he
      exact band_of_point (h (once v)) (by have := hv v; omega)
  exact ⟨b, fun c ↦ decode hr hs (band_of_point (h (clause c)) (ht c))
    _ _ _ (hb (F c).1) (hb (F c).2.1) (hb (F c).2.2)⟩

/-! ### From the test table to a strategic game -/

/-- Reference, switch, then variable states. -/
abbrev State (V : Type) := Option (Option V)
abbrev Policy (V C : Type) [Fintype V] [Fintype C] := State V → FinDist (Signal V C)

variable [DecidableEq V]

def atom (w v : V) : ℝ := if v = w then 1 else 0

/-- Joint weights for the state and the second sender's proposed message.
The row sums give the prior up to a common normalizer. -/
def table (F : Triples V C) : State V → Signal V C → ℝ
  | none, _ => 1
  | some none, t => load F 1 (fun _ ↦ 0) t
  | some (some v), t => load F 0 (atom v) t

omit [Fintype V] [Fintype C] in
theorem table_nonneg (F : Triples V C) (w : State V) (t : Signal V C) : 0 ≤ table F w t := by
  have ha (u v : V) : 0 ≤ atom u v := by unfold atom; split <;> norm_num
  rcases w with _ | (_ | v)
  · simp [table]
  · rcases t with _ | (c | (i | i)) <;> norm_num [table, load]
  rcases t with _ | (c | (i | i)) <;> simp only [table, load]
  · norm_num
  · linarith [ha v (F c).1, ha v (F c).2.1, ha v (F c).2.2]
  · linarith [ha v i]
  exact ha v i

def weight (F : Triples V C) (w : State V) := ∑ t, table F w t

theorem weight_pos (F : Triples V C) (w : State V) : 0 < weight F w := by
  apply sum_pos' fun t _ ↦ table_nonneg F w t
  rcases w with _ | (_ | v)
  · exact ⟨none, mem_univ _, by simp [table]⟩
  · exact ⟨none, mem_univ _, by norm_num [table, load]⟩
  · exact ⟨once v, mem_univ _, by norm_num [once, table, load, atom]⟩

def total (F : Triples V C) := ∑ w, weight F w

theorem total_pos (F : Triples V C) : 0 < total F :=
  sum_pos (fun w _ ↦ weight_pos F w) univ_nonempty

def tester (F : Triples V C) : Policy V C := fun w ↦
  ⟨fun t ↦ table F w t / weight F w,
    fun t ↦ div_nonneg (table_nonneg F w t) (weight_pos F w).le, by
      rw [← sum_div]
      exact div_self (weight_pos F w).ne'⟩

/-- Unnormalized mass under *any* pair of policies, including deviations by the tester. -/
def mass (F : Triples V C) (p q : Policy V C) (z t : Signal V C) (w : State V) :=
  weight F w * (p w).pmf z * (q w).pmf t

def rest (F : Triples V C) (p q : Policy V C) (z t : Signal V C) :=
  ∑ w : Option V, mass F p q z t (some w)

theorem rest_nonneg (F : Triples V C) (p q : Policy V C) (z t : Signal V C) :
    0 ≤ rest F p q z t :=
  sum_nonneg fun w _ ↦ mul_nonneg
    (mul_nonneg (weight_pos F _).le ((p (some w)).nonneg z)) ((q (some w)).nonneg t)

theorem tester_mass (F : Triples V C) (p : Policy V C) (z t : Signal V C) (w : State V) :
    mass F p (tester F) z t w = (p w).pmf z * table F w t := by
  have hw := (weight_pos F w).ne'
  change weight F w * (p w).pmf z * (table F w t / weight F w) = _
  field_simp

theorem tester_rest (F : Triples V C) (p : Policy V C) (z t : Signal V C) :
    rest F p (tester F) z t =
      load F ((p (some none)).pmf z) (fun v ↦ (p (some (some v))).pmf z) t := by
  unfold rest
  rw [Fintype.sum_option]
  rcases t with _ | (c | (i | i)) <;>
    simp [tester_mass, table, load, atom, mul_add, mul_div_assoc', mul_ite, sum_add_distrib,
      ← sum_div] <;> ring

/-- Each history selects from the full set of receiver maximizers, even at ties. -/
structure Receiver (F : Triples V C) where
  act : Policy V C → Policy V C → Signal V C → Signal V C → Action
  optimal : ∀ p q z t, act p q z t ∈
    ChoiceFunction.ofValue (score (mass F p q z t none) (rest F p q z t)) Set.univ

theorem receiver_exists (F : Triples V C) : Nonempty (Receiver F) := by
  have best (u : Action → ℝ) : ∃ a, a ∈ ChoiceFunction.ofValue u Set.univ := by
    obtain ⟨a, _, ha⟩ := exists_max_image {low, middle, high} u (by simp)
    refine ⟨a, (ChoiceFunction.mem_ofValue _).2 ⟨Set.mem_univ _, ?_⟩⟩
    exact isMaxOn_univ_iff.mpr fun d ↦ ha d (by cases d <;> simp)
  let h := fun p q z t ↦ best (score (mass F p q z t none) (rest F p q z t))
  exact ⟨⟨fun p q z t ↦ (h p q z t).choose, fun p q z t ↦ (h p q z t).choose_spec⟩⟩

variable {F : Triples V C} (A : Receiver F)

theorem tester_optimal (p : Policy V C) (z t : Signal V C) :
    ∀ d, score ((p none).pmf z)
        (load F ((p (some none)).pmf z) (fun v ↦ (p (some (some v))).pmf z) t) d ≤
      score ((p none).pmf z)
        (load F ((p (some none)).pmf z) (fun v ↦ (p (some (some v))).pmf z) t)
        (A.act p (tester F) z t) := by
  have h := (ChoiceFunction.mem_ofValue _).mp (A.optimal p (tester F) z t)
  simpa only [tester_mass, table, mul_one, tester_rest] using isMaxOn_univ_iff.mp h.2

/-- Sender one earns one only at the reference state and middle action. -/
def first (p q : Policy V C) : ℝ :=
  ∑ z, ∑ t, mass F p q z t none * point (A.act p q z t)

/-- Sender two earns one at nonreference states unless the action is low. -/
def second (p q : Policy V C) : ℝ :=
  ∑ z, ∑ t, if A.act p q z t = low then 0 else rest F p q z t

/-- Normalize both expected payoffs by the total weight. Player false is sender one. -/
def game : StrategicGame Bool (fun _ ↦ Policy V C) ℝ where
  payoff i σ := (if i then second A (σ false) (σ true) else first A (σ false) (σ true)) /
    total F

theorem first_expect (p : Policy V C) :
    first A p (tester F) =
      (p none).expect (fun z ↦ (count (A.act p (tester F) z) : ℝ)) := by
  simp only [first, tester_mass, table, mul_one, count, FinDist.expect_eq_sum,
    smul_eq_mul, Nat.cast_sum, mul_sum]

/-- A best-response test for the first sender when only a reference state pays.
The message scores can depend on the whole policy. If their common upper bound on
the reference support is attainable in expectation, every message in that support
must attain it at a best response, and conversely. -/
public theorem mem_bestResponses_iff_reference_scores
    {W S : Type} [Fintype S] (G : StrategicGame Bool (fun _ ↦ W → FinDist S) ℝ)
    (σ : Bool → W → FinDist S) (o : W) (N : (W → FinDist S) → S → ℝ)
    {D K : ℝ} (hD : 0 < D)
    (hpay : ∀ p, G.payoff false (Function.update σ false p) = (p o).expect (N p) / D)
    (hcap : ∀ (p : W → FinDist S) z, 0 < (p o).pmf z → N p z ≤ K)
    (hattain : ∃ p : W → FinDist S, (p o).expect (N p) = K) (p : W → FinDist S) :
    p ∈ G.bestResponses false σ ↔ ∀ z, 0 < (p o).pmf z → N p z = K := by
  have cap (q : W → FinDist S) : (q o).expect (N q) ≤ K :=
    ((q o).expect_mono_of_support _ (fun _ ↦ K)
      (fun z hz ↦ hcap q z (mem_filter.mp hz).2)).trans_eq ((q o).expect_const _)
  simp only [StrategicGame.mem_bestResponses, hpay, div_le_div_iff_of_pos_right hD]
  constructor
  · rintro h z hz
    obtain ⟨q, hq⟩ := hattain
    have he := (cap p).antisymm (hq ▸ h q : K ≤ (p o).expect (N p))
    have hs : ∀ i ∈ (p o).support, (p o).pmf i * N p i ≤ (p o).pmf i * K :=
      fun i hi ↦ mul_le_mul_of_nonneg_left (hcap p i (mem_filter.mp hi).2) ((p o).nonneg i)
    have heq : (p o).expect (N p) = (p o).expect (fun _ ↦ K) :=
      he.trans ((p o).expect_const K).symm
    simp only [FinDist.expect_eq_sum_support, smul_eq_mul] at heq
    exact mul_left_cancel₀ hz.ne' ((sum_eq_sum_iff_of_le hs).mp heq z
      (mem_filter.mpr ⟨mem_univ _, hz⟩))
  · intro h q
    refine (cap q).trans ?_
    exact ((p o).expect_const K).symm.le.trans
      ((p o).expect_mono_of_support _ _ fun z hz ↦ (h z (mem_filter.mp hz).2).ge)

/-! ### Candidate and assignment policies -/

variable [DecidableEq C]

/-- Put the active probability on the bonus label and the balance on a distinct label. -/
def splitPolicy (v₀ : V) (y : State V → unitInterval) : Policy V C :=
  fun w ↦ FinDist.mixture (y w) (FinDist.pure none) (FinDist.pure (once v₀))

theorem active (v₀ : V) (y : State V → unitInterval) (w : State V) :
    ((splitPolicy (C := C) v₀ y w).pmf none) = y w := by
  rw [splitPolicy, FinDist.mixture_pmf, FinDist.pure_pmf_self,
    FinDist.pure_pmf_of_ne (by simp [once])]
  ring

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Both policies pool the reference state. Only the assignment policy splits the switch. -/
def activeProb (b : Option (V → Bool)) : State V → unitInterval
  | none => 1
  | some none => if b.isSome then half else 0
  | some (some v) => if b.any (fun f ↦ f v) then half else 1

def candidate (v₀ : V) : Policy V C := splitPolicy v₀ (activeProb none)

theorem candidate_reference (v₀ : V) :
    (candidate v₀ none : FinDist (Signal V C)).pmf none = 1 :=
  (active v₀ (activeProb none) none).trans rfl

def profile (F : Triples V C) (v₀ : V) (i : Bool) : Policy V C :=
  if i then tester F else candidate v₀

theorem candidate_count (v₀ : V) :
    count (A.act (candidate v₀) (tester F) none) = Fintype.card V + Fintype.card C := by
  let a := A.act (candidate v₀) (tester F) none
  have h (t : Signal V C) : ∀ d, score 1 (load F 0 (fun _ ↦ 1) t) d ≤
      score 1 (load F 0 (fun _ ↦ 1) t) (a t) := by
    simpa [a, candidate, active, activeProb, -FinDist.pmf_eq_coe] using
      tester_optimal A (candidate v₀) none t
  have hb : point (a none) = 0 := point_off_center (h none) (by norm_num [load])
  have hp (v : V) : point (a (twice v)) = 0 :=
    point_off_center (h (twice v)) (by norm_num [twice, load])
  have hq (v : V) : point (a (once v)) = 1 := point_at_center (h (once v))
  have hc (c : C) : point (a (clause c)) = 1 := by
    apply point_at_center
    have he : load F 0 (fun _ ↦ 1) (clause c) = 1 := by norm_num [clause, load]
    simpa only [he] using h (clause c)
  change count a = _
  rw [split_count]
  simp [hb, hp, hq, hc, add_comm]

def prob (b : Bool) : ℝ := if b then 1 / 2 else 1

theorem clause_load (a b d : Bool) (h : a.toNat + b.toNat + d.toNat = 1) :
    (prob a + prob b + prob d + 1 / 2) / 3 = 1 := by
  cases a <;> cases b <;> cases d <;> norm_num [prob] at *

theorem assignment_count (v₀ : V) {b : V → Bool} (hb : satisfies F b) :
    count (A.act (splitPolicy v₀ (activeProb (some b))) (tester F) none) =
      Fintype.card V + Fintype.card C + 1 := by
  let p : Policy V C := splitPolicy v₀ (activeProb (some b))
  let a := A.act p (tester F) none
  have h (t : Signal V C) : ∀ d, score 1 (load F (1 / 2) (prob ∘ b) t) d ≤
      score 1 (load F (1 / 2) (prob ∘ b) t) (a t) := by
    have he (v : V) : (activeProb (some b) (some (some v)) : ℝ) = prob (b v) := by
      cases hv : b v <;> simp [activeProb, half, prob, hv]
    simpa only [p, active, he, show (activeProb (some b) none : ℝ) = 1 from rfl,
      show (activeProb (some b) (some none) : ℝ) = 1 / 2 from rfl, Function.comp_def, a]
      using tester_optimal A p none t
  have hw : point (a none) = 1 := by
    apply point_at_center
    have he : load F (1 / 2) (prob ∘ b) none = 1 := by norm_num [load]
    simpa only [he] using h none
  have hc (c : C) : point (a (clause c)) = 1 := by
    apply point_at_center
    simpa only [clause, load, Function.comp_apply, clause_load _ _ _ (hb c)] using h (clause c)
  have hv (v : V) : point (a (twice v)) + point (a (once v)) = 1 := by
    have hp := h (twice v)
    have hq := h (once v)
    cases he : b v <;> norm_num [twice, once, load, prob, he] at hp hq
    · rw [point_off_center hp (Or.inr rfl), point_at_center hq, zero_add]
    · rw [point_at_center hp, point_off_center hq (Or.inl le_rfl), add_zero]
  change count a = _
  rw [split_count, hw]
  simp_rw [hc, hv]
  simp [add_comm, add_assoc]

/-! ### The tester already earns its upper bound -/

omit [DecidableEq C] in
theorem sum_rest (F : Triples V C) (p q : Policy V C) :
    (∑ z, ∑ t, rest F p q z t) = ∑ w : Option V, weight F (some w) := by
  unfold rest
  simp_rw [show ∀ z, (∑ t, ∑ w : Option V, mass F p q z t (some w)) =
      ∑ w : Option V, ∑ t, mass F p q z t (some w) from fun z ↦ sum_comm]
  rw [sum_comm]
  simp only [mass, ← mul_sum, FinDist.sum_one, mul_one]

theorem candidate_second (v₀ : V) :
    second A (candidate v₀) (tester F) = ∑ w : Option V, weight F (some w) := by
  rw [← sum_rest F (candidate v₀) (tester F)]
  unfold second
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun t _ ↦ ?_
  split
  next he =>
    have h := isMaxOn_univ_iff.mp
      ((ChoiceFunction.mem_ofValue _).mp (A.optimal (candidate v₀) (tester F) z t)).2 middle
    rw [he, score, score, tester_mass, table, mul_one] at h
    by_cases hz : z = none
    · subst z
      rw [tester_rest, candidate] at h ⊢
      simp only [active] at h ⊢
      change 0 ≤ 19 * 1 - 20 * load F 0 (fun _ ↦ 1) t at h
      change 0 = load F 0 (fun _ ↦ 1) t
      rcases t with _ | (c | (v | v)) <;> simp only [load] at h ⊢ <;> linarith
    · have hz' : (candidate v₀ none : FinDist (Signal V C)).pmf z = 0 := by
        rw [FinDist.eq_pure_of_pmf_eq_one (candidate_reference v₀),
          FinDist.pure_pmf_of_ne (Ne.symm hz)]
      rw [hz'] at h
      linarith [rest_nonneg F (candidate v₀) (tester F) z t]
  rfl

theorem tester_bestResponse (v₀ : V) :
    tester F ∈ (game A).bestResponses true (profile F v₀) := by
  rw [StrategicGame.mem_bestResponses]
  intro q
  simp only [game, Function.update_self, Function.update_of_ne (by decide : false ≠ true),
    profile, Bool.false_eq_true, ↓reduceIte, div_le_div_iff_of_pos_right (total_pos F),
    candidate_second]
  rw [← sum_rest F (candidate v₀) q]
  unfold second
  refine sum_le_sum fun z _ ↦ sum_le_sum fun t _ ↦ ?_
  split
  · exact rest_nonneg _ _ _ _ _
  exact le_rfl

/-! ### Best responses and equilibrium -/

theorem split_payoff (v₀ : V) (y : State V → unitInterval) (hy : (y none : ℝ) = 1) :
    (game A).payoff false (Function.update (profile F v₀) false (splitPolicy v₀ y)) =
      (count (A.act (splitPolicy v₀ y) (tester F) none) : ℝ) / total F := by
  have hr : ((splitPolicy (C := C) v₀ y) none).pmf none = 1 := (active v₀ y none).trans hy
  simp only [game, Function.update_self, Function.update_of_ne (by decide : true ≠ false),
    profile, Bool.false_eq_true, ↓reduceIte, first_expect, FinDist.expect_of_pmf_eq_one hr]

theorem split_bestResponse (v₀ : V) (k : ℕ)
    (hcap : ∀ p : Policy V C, ∀ z, 0 < (p none).pmf z → count (A.act p (tester F) z) ≤ k)
    (y : State V → unitInterval) (hy : (y none : ℝ) = 1)
    (he : count (A.act (splitPolicy v₀ y) (tester F) none) = k) :
    splitPolicy v₀ y ∈ (game A).bestResponses false (profile F v₀) := by
  let N (q : Policy V C) (z : Signal V C) : ℝ := count (A.act q (tester F) z)
  have hpay (q : Policy V C) :
      (game A).payoff false (Function.update (profile F v₀) false q) =
        (q none).expect (N q) / total F := by
    simp [game, profile, first_expect, N]
  have heq : ((splitPolicy (C := C) v₀ y) none).pmf none = 1 :=
    (active v₀ y none).trans hy
  have hattain : ∃ q : Policy V C, (q none).expect (N q) = k :=
    ⟨splitPolicy v₀ y, (FinDist.expect_of_pmf_eq_one heq _).trans (congrArg Nat.cast he)⟩
  apply (mem_bestResponses_iff_reference_scores
    (game A) (profile F v₀) none N (total_pos F) hpay
    (fun q z hz ↦ Nat.cast_le.mpr (hcap q z hz)) hattain _).mpr
  intro z hz
  rw [FinDist.eq_pure_of_pmf_eq_one heq, FinDist.pure_pmf] at hz
  split at hz
  next hz' => subst z; exact congrArg Nat.cast he
  exact False.elim (lt_irrefl _ hz)

/-- The assignment split is a best response and gains exactly one normalized cell. -/
theorem assignment_gain (v₀ : V) {b : V → Bool} (hb : satisfies F b) :
    splitPolicy v₀ (activeProb (some b)) ∈ (game A).bestResponses false (profile F v₀) ∧
      (game A).payoff false
          (Function.update (profile F v₀) false (splitPolicy v₀ (activeProb (some b)))) =
        (game A).payoff false (profile F v₀) + 1 / total F := by
  constructor
  · exact split_bestResponse A v₀ _ (fun p z hz ↦
      (count_bound hz (tester_optimal A p z)).1) (activeProb (some b)) rfl
      (assignment_count A v₀ hb)
  · have hbase := split_payoff A v₀ (activeProb none) rfl
    change (game A).payoff false (Function.update (profile F v₀) false (profile F v₀ false)) =
      (count (A.act (candidate v₀) (tester F) none) : ℝ) / total F at hbase
    rw [Function.update_eq_self, candidate_count] at hbase
    rw [split_payoff A v₀ _ rfl, assignment_count A v₀ hb, hbase, Nat.cast_add, Nat.cast_one,
      add_div]

/-- For every pure optimal selector the proposed policy profile is Nash exactly when
there is no assignment with one true position per triple. -/
theorem isNash_iff_no_assignment (v₀ : V) :
    (game A).IsNash (profile F v₀) ↔ ¬ ∃ b, satisfies F b := by
  constructor
  · rintro h ⟨b, hb⟩
    apply h.not_lt false (splitPolicy v₀ (activeProb (some b)))
    rw [(assignment_gain A v₀ hb).2]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (total_pos F))
  · rw [StrategicGame.isNash_iff_mem_bestResponses]
    intro hn i
    cases i
    · exact split_bestResponse A v₀ _ (fun p z hz ↦
        le_of_not_gt fun h ↦ hn ((count_bound hz (tester_optimal A p z)).2 h))
        (activeProb none) rfl (candidate_count A v₀)
    · exact tester_bestResponse A v₀

/-- With one triple (x, x, y), replacing the last position by x makes the proposed
profile Nash. With distinct variables, selecting just y gives a profitable deviation. -/
example (j : Bool) (R : Receiver (fun _ : Unit ↦ (false, false, j))) :
    (game R).IsNash (profile (fun _ : Unit ↦ (false, false, j)) false) ↔ j = false := by
  rw [isNash_iff_no_assignment]
  cases j
  · refine iff_of_true ?_ rfl
    rintro ⟨b, hb⟩
    have h := hb ()
    cases hx : b false <;> simp [hx] at h
  · exact iff_of_false (fun hn ↦ hn ⟨id, fun _ ↦ rfl⟩) (by decide)

end MathEconLib.Examples.GameTheory.TwoSenderPersuasion
