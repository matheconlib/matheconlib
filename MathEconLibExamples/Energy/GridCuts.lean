/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.AidEntry
public import MathEconLib.Optimization.FiniteLP
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Minimum investment for regional grid resilience

Each joint failure state describes one emergency hour. A common portfolio of
divisible projects must serve every state. Directed lossless flows can be rerouted
after observing failures. Surplus may be curtailed. A storage coefficient measures
deliverable MW for the hour, accounting for available power and stored energy.
The transport model omits phase angles and sequential recharging.

AidEntry turns routing into inequalities for all regional cuts. FiniteLP produces
an attaining portfolio and matching cut prices that certify the minimum cost.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.GridCuts

open MathEconLib.Examples.AidEntry
open MathEconLib.Optimization

/-- Net demand after surviving generation, existing capacity and project yields
by joint failure state W, region I and project J. -/
structure Grid (W I J : Type*) where
  need : W → I → ℝ
  line : W → I → I → ℝ
  store : W → I → J → ℝ
  upgrade : W → I → I → J → ℝ
  line_nonneg : ∀ w i j, 0 ≤ line w i j
  store_nonneg : ∀ w i a, 0 ≤ store w i a
  upgrade_nonneg : ∀ w i j a, 0 ≤ upgrade w i j a

namespace Grid

variable {W I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (G : Grid W I J)

/-- Available directed capacity after investment. -/
def capacity (x : J → ℝ) (w : W) (i j : I) : ℝ :=
  G.line w i j + ∑ a, G.upgrade w i j a * x a

/-- Signed regional load after allowing for installed storage. -/
def load (x : J → ℝ) (w : W) (i : I) : ℝ :=
  G.need w i - ∑ a, G.store w i a * x a

/-- One portfolio with feasible routing in every state. -/
def Secure (x : J → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧ ∀ w, ∃ f ∈ Set.Icc 0 (G.capacity x w),
    ∀ i, residual (G.load x w) f i ≤ 0

/-- Pre-investment cut deficit. -/
def deficit (r : W × Finset I) : ℝ :=
  (∑ i ∈ r.2, G.need r.1 i) - incoming (G.line r.1) r.2

/-- Each project supplies local storage plus upgrades entering the region set.
Lines internal to the set earn no credit on this row. -/
def relief : Matrix (W × Finset I) J ℝ := Matrix.of fun r a ↦
  (∑ i ∈ r.2, G.store r.1 i a) + incoming (fun j i ↦ G.upgrade r.1 j i a) r.2

private theorem cut_accounting (x : J → ℝ) (w : W) (S : Finset I) :
    (∑ i ∈ S, G.load x w i) ≤ incoming (G.capacity x w) S ↔
      G.deficit (w, S) ≤ G.relief.mulVec x (w, S) := by
  simp only [deficit, relief, Matrix.mulVec, dotProduct, Matrix.of_apply, load, capacity,
    incoming, Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  have hs : (∑ i ∈ S, ∑ a, G.store w i a * x a) =
      ∑ a, ∑ i ∈ S, G.store w i a * x a := Finset.sum_comm
  have hl : (∑ i ∈ S, ∑ j ∈ Sᶜ, ∑ a, G.upgrade w j i a * x a) =
      ∑ a, ∑ i ∈ S, ∑ j ∈ Sᶜ, G.upgrade w j i a * x a := by
    rw [Finset.sum_comm (s := Finset.univ) (t := S)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hs, hl]
  constructor <;> intro h <;> linarith

/-- Max-flow/min-cut with recourse. Every state and cut must clear. -/
theorem secure_iff (x : J → ℝ) :
    G.Secure x ↔ (∀ a, 0 ≤ x a) ∧ ∀ r, G.deficit r ≤ G.relief.mulVec x r := by
  unfold Secure
  apply and_congr_right
  intro hx
  have hn (w : W) (i j : I) : 0 ≤ G.capacity x w i j :=
    add_nonneg (G.line_nonneg w i j) (Finset.sum_nonneg fun a _ ↦
      mul_nonneg (G.upgrade_nonneg w i j a) (hx a))
  simp only [route_iff _ _ (hn _), cut_accounting, Prod.forall]

variable [Fintype W]

/-- Nonnegative cut prices cannot pay any project more than its unit cost. -/
def Prices (c : J → ℝ) (p : W × Finset I → ℝ) : Prop :=
  (∀ r, 0 ≤ p r) ∧ ∀ a, G.relief.transpose.mulVec p a ≤ c a

omit [Fintype W] in
private theorem primal (x : J → ℝ) :
    G.Secure x ↔ FiniteLP.Feasible (-G.relief) (-G.deficit) x := by
  simp [secure_iff, FiniteLP.Feasible, Matrix.neg_mulVec]

omit [Fintype J] in
private theorem dual (c : J → ℝ) (p : W × Finset I → ℝ) :
    G.Prices c p ↔ FiniteLP.Covers (-G.relief) (-c) p := by
  simp [Prices, FiniteLP.Covers, Matrix.neg_mulVec]

variable {G} {x : J → ℝ} {c : J → ℝ} {p : W × Finset I → ℝ}

/-- The priced deficits certify a lower bound on any feasible capital bill. -/
theorem lower_bound (hx : G.Secure x) (hp : G.Prices c p) :
    dotProduct G.deficit p ≤ dotProduct c x := by
  simpa using FiniteLP.weak ((G.primal x).mp hx) ((G.dual c p).mp hp)

/-- A feasible system with nonnegative costs has a least-cost portfolio and
matching prices. No boundedness assumption on investment quantities is needed. -/
theorem minimum (hx : G.Secure x) (hc : ∀ a, 0 ≤ c a) :
    ∃ y p, G.Secure y ∧ G.Prices c p ∧ dotProduct c y = dotProduct G.deficit p ∧
      ∀ z, G.Secure z → dotProduct c y ≤ dotProduct c z := by
  have hb : ∃ M, ∀ y, FiniteLP.Feasible (-G.relief) (-G.deficit) y →
      dotProduct (-c) y ≤ M := by
    refine ⟨0, fun y hy ↦ ?_⟩
    exact Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hc a))
      (hy.1 a)
  obtain ⟨y, q, hy, hq, he⟩ := FiniteLP.strong ((G.primal x).mp hx) hb
  have hp := (G.dual c q).mpr hq
  have h : dotProduct c y = dotProduct G.deficit q := by simpa using he
  exact ⟨y, q, (G.primal y).mpr hy, hp, h, fun z hz ↦ h.trans_le (lower_bound hz hp)⟩

/-- A positively priced cut binds in any plan whose bill matches the certificate. -/
theorem tight_cut (hx : G.Secure x) (hp : G.Prices c p)
    (he : dotProduct c x = dotProduct G.deficit p) (r : W × Finset I) (hr : 0 < p r) :
    G.deficit r = G.relief.mulVec x r := by
  have h (t : W × Finset I) : G.deficit t * p t ≤ G.relief.mulVec x t * p t :=
    mul_le_mul_of_nonneg_right (((G.secure_iff x).mp hx).2 t) (hp.1 t)
  have hh : dotProduct G.deficit p = dotProduct (G.relief.mulVec x) p := by
    refine le_antisymm (Finset.sum_le_sum fun t _ ↦ h t) ?_
    rw [← FiniteLP.accounting, ← he]
    exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hp.2 a) (hx.1 a)
  exact mul_right_cancel₀ hr.ne'
    ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun t _ ↦ h t)).mp hh r
      (Finset.mem_univ _))

omit [Fintype W] in
/-- With unbounded divisible project quantities, infeasibility has a single
witness: a positive deficit for which every project provides zero relief. -/
theorem feasible_iff [Finite W] :
    (∃ x, G.Secure x) ↔ ∀ r, 0 < G.deficit r → ∃ a, 0 < G.relief r a := by
  have hn (r : W × Finset I) (a : J) : 0 ≤ G.relief r a := by
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ G.store_nonneg r.1 i a)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ G.upgrade_nonneg r.1 j i a)
  constructor
  · rintro ⟨y, hy⟩ r hr
    by_contra! h
    have hz : G.relief.mulVec y r ≤ 0 :=
      Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonpos_of_nonneg (h a) (hy.1 a)
    exact hr.not_ge ((((G.secure_iff y).mp hy).2 r).trans hz)
  · intro h
    let := Fintype.ofFinite W
    let t (r : W × Finset I) := ∑ a, G.relief r a
    let q (r : W × Finset I) := max 0 (G.deficit r / t r)
    let m := ∑ r, q r
    have hq (r) : 0 ≤ q r := le_max_left _ _
    have hm : 0 ≤ m := Finset.sum_nonneg fun r _ ↦ hq r
    refine ⟨fun _ ↦ m, (G.secure_iff _).mpr ⟨fun _ ↦ hm, fun r ↦ ?_⟩⟩
    change G.deficit r ≤ ∑ a, G.relief r a * m
    rw [← Finset.sum_mul]
    rcases le_or_gt (G.deficit r) 0 with hr | hr
    · exact hr.trans (mul_nonneg (Finset.sum_nonneg fun a _ ↦ hn r a) hm)
    obtain ⟨a, ha⟩ := h r hr
    have ht : 0 < t r := Finset.sum_pos' (fun j _ ↦ hn r j) ⟨a, Finset.mem_univ _, ha⟩
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp ((le_max_right _ _).trans
      (Finset.single_le_sum (f := q) (fun i _ ↦ hq i) (Finset.mem_univ r)))

/-- A budget fails precisely through an unreachable deficient cut or a cut
price system that certifies strictly greater expenditure. -/
theorem budget_iff (hc : ∀ a, 0 ≤ c a) (budget : ℝ) :
    (∃ x, G.Secure x ∧ dotProduct c x ≤ budget) ↔
      (∀ r, 0 < G.deficit r → ∃ a, 0 < G.relief r a) ∧
      ∀ p, G.Prices c p → dotProduct G.deficit p ≤ budget := by
  constructor
  · rintro ⟨y, hy, hb⟩
    exact ⟨feasible_iff.mp ⟨y, hy⟩, fun _ hp ↦ (lower_bound hy hp).trans hb⟩
  · rintro ⟨hf, hb⟩
    obtain ⟨y, hy⟩ := (feasible_iff (G := G)).mpr hf
    obtain ⟨z, q, hz, hq, he, _⟩ := minimum hy hc
    exact ⟨z, hz, he.trans_le (hb q hq)⟩

end Grid

/-- The exporter has five spare MW. In the islanded state the receiving region
needs two MW and the line is down. In the peak state it needs five MW.
Project true buys local storage at three per MW, false buys line rating at one. -/
private def pair : Grid Bool Bool Bool where
  need w i := if i then (if w then 5 else 2) else -5
  line _ _ _ := 0
  store _ i a := if i && a then 1 else 0
  upgrade w i j a := if w && !i && j && !a then 1 else 0
  line_nonneg := fun _ _ _ ↦ le_rfl
  store_nonneg := by intros; split <;> simp
  upgrade_nonneg := by intros; split <;> simp

/-- Two storage MW and three line MW cost nine. No cheaper plan works. -/
example : pair.Secure (fun a ↦ if a then 2 else 3) ∧
    ∀ x, pair.Secure x → 9 ≤ 3 * x true + x false := by
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  constructor
  · refine ⟨fun a ↦ by cases a <;> norm_num, fun w ↦ ?_⟩
    let f : Bool → Bool → ℝ := fun i j ↦ if w && !i && j then 3 else 0
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      change 0 ≤ f i j
      unfold f
      split <;> norm_num
    · intro i j
      cases w <;> cases i <;> cases j <;> norm_num [Grid.capacity, pair, f, hu]
    · intro i
      cases w <;> cases i <;> norm_num [MathEconLib.Examples.AidEntry.residual,
        Grid.load, pair, f, hu]
  · intro x hx
    have h := ((pair.secure_iff x).mp hx).2
    have h₁ := h (false, {true})
    have h₂ := h (true, {true})
    have hc : ({true} : Finset Bool)ᶜ = {false} := by decide
    norm_num [Grid.deficit, Grid.relief, Matrix.mulVec, dotProduct, pair, incoming,
      hc, hu] at h₁ h₂
    have hcard (b : Bool) : (({b} : Finset Bool).filter (fun i ↦ i = b)).card = 1 := by
      cases b <;> decide
    norm_num [hcard] at h₁ h₂
    linarith

end MathEconLibExamples.GridCuts
