/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.TailELCC
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Emergency storage behind a transmission constraint

A charged store has E deliverable MWh for a sequence of one-hour intervals.
There is no recharge during the event. The local power rating is p. A remote
site also needs residual transfer capacity t after other flows. Both net demand
and transfer capacity can depend on the same weather and outage path.

Dispatch observes current deliverable demand before acting. Each MWh served has
equal value. The corridor is lossless with exogenous headroom, with no rerouting.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FirmCapacity.NetworkStorage

open MathEconLib.Probability

variable {n : ℕ} {E K : ℝ}

/-- Local and remote delivery limits. A closed corridor has zero headroom. -/
def remote (p t : ℝ) : ℝ := min p (max t 0)

/-- Maximum useful injection given the current deficit and delivery limit. -/
def offer (d h : Fin n → ℝ) (k : ℝ) (i : Fin n) : ℝ :=
  min (max (d i - k) 0) (max (h i) 0)

/-- Energy that could be served without the stock constraint. -/
def potential (d h : Fin n → ℝ) (k : ℝ) : ℝ := ∑ i, offer d h k i

/-- Feasible deliveries for an observed sequence of useful injection limits. -/
def Feasible (E : ℝ) (a g : Fin n → ℝ) : Prop :=
  (∀ i, g i ∈ Set.Icc 0 (a i)) ∧ ∑ i, g i ≤ E

/-- Serve as much as possible now, carrying the remainder forward. -/
def serve : {n : ℕ} → ℝ → (Fin n → ℝ) → Fin n → ℝ
  | 0, _, _ => Fin.elim0
  | _ + 1, e, a => Fin.cons (min e (a 0)) (serve (e - min e (a 0)) (fun i ↦ a i.succ))

theorem serve_spec (he : 0 ≤ E) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Feasible E a (serve E a) ∧ ∑ i, serve E a i = min E (∑ i, a i) := by
  induction n generalizing E with
  | zero => simp [Feasible, he]
  | succ n ih =>
    have ht (i : Fin n) := ha i.succ
    obtain ⟨hf, hs⟩ := ih (sub_nonneg.mpr (min_le_left E (a 0))) ht
    have hsum : ∑ i, serve E a i = min E (∑ i, a i) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ a]
      simp only [serve, Fin.cons_zero, Fin.cons_succ, hs]
      have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ ht i)
      rcases le_total E (a 0) with h | h
      · rw [min_eq_left h, sub_self, min_eq_left hn, add_zero, min_eq_left (by linarith)]
      · rw [min_eq_right h, ← min_add_add_left, add_sub_cancel]
    refine ⟨⟨?_, hsum.trans_le (min_le_left _ _)⟩, hsum⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa only [serve, Fin.cons_zero] using
        (show min E (a 0) ∈ Set.Icc 0 (a 0) from ⟨le_min he (ha 0), min_le_right _ _⟩)
    | succ i => simpa only [serve, Fin.cons_succ] using hf.1 i

private theorem same_delivery (E : ℝ) (a b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≤ i → a j = b j) : serve E a i = serve E b i := by
  induction n generalizing E with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have h0 := h 0 (Fin.zero_le _)
    cases i using Fin.cases with
    | zero => simp only [serve, Fin.cons_zero, h0]
    | succ i =>
      simp only [serve, Fin.cons_succ, h0]
      exact ih _ _ _ _ fun j hj ↦ h j.succ (Nat.succ_le_succ hj)

/-- Minimum unmet MWh. The second term is the shortfall behind the delivery limit. -/
def unmet (E : ℝ) (d h : Fin n → ℝ) (k : ℝ) : ℝ :=
  max (unserved (fun _ ↦ 1) d k - E)
    (∑ i, max (d i - k - max (h i) 0) 0)

theorem unmet_eq (E : ℝ) (d h : Fin n → ℝ) (k : ℝ) :
    unmet E d h k = unserved (fun _ ↦ 1) d k - min E (potential d h k) := by
  have hgap : ∑ i, max (d i - k - max (h i) 0) 0 =
      unserved (fun _ ↦ 1) d k - potential d h k := by
    unfold unserved potential
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold offer
    rw [one_mul]
    have hn := le_max_right (h i) 0
    rcases le_total (d i - k) 0 with hz | hz
    · rw [max_eq_right hz, min_eq_left hn, sub_self, max_eq_right (sub_nonpos.mpr (hz.trans hn))]
    rw [max_eq_left hz]
    rcases le_total (d i - k) (max (h i) 0) with ht | ht
    · rw [min_eq_left ht, sub_self, max_eq_right (sub_nonpos.mpr ht)]
    rw [min_eq_right ht, max_eq_left (sub_nonneg.mpr ht)]
  rw [unmet, hgap]
  rcases le_total E (potential d h k) with hl | hl
  · rw [min_eq_left hl, max_eq_left (by linarith)]
  rw [min_eq_right hl, max_eq_right (by linarith)]

private theorem nonneg_offer (d h : Fin n → ℝ) (k : ℝ) (i : Fin n) : 0 ≤ offer d h k i :=
  le_min (le_max_right _ _) (le_max_right _ _)

variable {Ω : Type*} [Fintype Ω] (d h : Ω → Fin n → ℝ)
    (U : Set (FinDist Ω)) (τ : Set.Ioc (0 : ℝ) 1)

/-- All admissible path laws must pass their own no-storage baseline test. -/
def Pass (E K x : ℝ) : Prop :=
  ∀ P ∈ U, ∀ Q ∈ tailLaws P τ,
    Q.expect (fun w ↦ unmet E (d w) (h w) (K - x)) ≤ Battery.tailBaseline P τ d K

/-- A policy observes only the history of useful delivery opportunities. Even
with perfect foresight, no policy can relax the scalar tests in Pass. -/
theorem pass_iff (he : 0 ≤ E) (K x : ℝ) :
    Pass d h U τ E K x ↔
      ∃ g : Ω → Fin n → ℝ,
        Battery.Causal (fun w ↦ offer (d w) (h w) (K - x)) g ∧
        (∀ w, Feasible E (offer (d w) (h w) (K - x)) (g w)) ∧
        ∀ P ∈ U, cvar P τ (fun w ↦ unserved (fun _ ↦ 1) (d w) (K - x) - ∑ i, g w i) ≤
          Battery.tailBaseline P τ d K := by
  constructor
  · intro ht
    refine ⟨fun w ↦ serve E (offer (d w) (h w) (K - x)),
      fun _ _ i hi ↦ same_delivery E _ _ i hi,
      fun w ↦ (serve_spec he (nonneg_offer _ _ _)).1, ?_⟩
    intro P hp
    rw [cvar_le_iff]
    intro Q hq
    refine le_trans (Q.expect_mono _ _ ?_) (ht P hp Q hq)
    intro w
    rw [unmet_eq, (serve_spec he (nonneg_offer (d w) (h w) (K - x))).2]
    exact le_rfl
  · rintro ⟨g, _, hg, ht⟩ P hp Q hq
    refine le_trans (Q.expect_mono _ _ ?_) ((cvar_le_iff P τ _ _).mp (ht P hp) Q hq)
    intro w
    rw [unmet_eq]
    exact sub_le_sub_left (le_min (hg w).2
      (Finset.sum_le_sum fun i _ ↦ ((hg w).1 i).2)) _

private theorem unmet_anti (E : ℝ) (v a : Fin n → ℝ) : Antitone (unmet E v a) := by
  intro k l hkl
  unfold unmet unserved
  apply max_le_max
  · exact sub_le_sub (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max (sub_le_sub_left hkl _) le_rfl) zero_le_one) le_rfl
  exact Finset.sum_le_sum fun i _ ↦ max_le_max
    (sub_le_sub (sub_le_sub_left hkl _) le_rfl) le_rfl

/-- A largest feasible retirement exists, including for arbitrary dependence
between corridor failures and demand. Moving the store to the load side removes
the corridor restriction by setting h to the local power rating. -/
theorem exists_limit (he : 0 ≤ E) (hK : 0 ≤ K) :
    ∃ r ∈ Set.Icc 0 K, ∀ x : ℝ,
      (x ∈ Set.Icc 0 K ∧ Pass d h U τ E K x) ↔ x ∈ Set.Icc 0 r := by
  have hc : IsClosed {x | Pass d h U τ E K x} := by
    unfold Pass
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun P ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun Q ↦ isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
    simp only [FinDist.expect, smul_eq_mul, unmet, unserved]
    fun_prop
  have hz : Pass d h U τ E K 0 := by
    intro P hp Q hq
    rw [sub_zero]
    have hb : Battery.baseline Q d K ≤ Battery.tailBaseline P τ d K :=
      (cvar_le_iff P τ (fun w ↦ unserved (fun _ ↦ 1) (d w) K) _).mp le_rfl Q hq
    refine le_trans (Q.expect_mono _ _ ?_) hb
    intro w
    rw [unmet_eq]
    exact sub_le_self _ (le_min he (Finset.sum_nonneg fun i _ ↦ nonneg_offer _ _ _ i))
  obtain ⟨r, ⟨hr, hrp⟩, hm⟩ := (isCompact_Icc.inter_right hc).exists_isMaxOn
    (s := Set.Icc 0 K ∩ {x | Pass d h U τ E K x}) ⟨0, ⟨le_rfl, hK⟩, hz⟩ continuous_id.continuousOn
  refine ⟨r, hr, fun x ↦ ⟨fun hx ↦ ⟨hx.1.1, hm hx⟩, ?_⟩⟩
  rintro ⟨hx, hxr⟩
  exact ⟨⟨hx, hxr.trans hr.2⟩, fun P hp Q hq ↦ (Q.expect_mono _ _ fun w ↦
    unmet_anti E (d w) (h w) (sub_le_sub_left hxr K)).trans (hrp P hp Q hq)⟩

/-- Extra served MWh from improving delivery limits from a to b on one path.
New delivery opportunities are capped by energy unused under the old limits. -/
def gain (E k : ℝ) (v a b : Fin n → ℝ) : ℝ :=
  min (potential v b k - potential v a k) (max (E - potential v a k) 0)

theorem gain_eq (E k : ℝ) (v a b : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) :
    unmet E v a k - unmet E v b k = gain E k v a b := by
  have hp : potential v a k ≤ potential v b k :=
    Finset.sum_le_sum fun i _ ↦ min_le_min le_rfl (max_le_max (hab i) le_rfl)
  rw [unmet_eq, unmet_eq, gain]
  rcases le_total E (potential v a k) with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hp), max_eq_right (sub_nonpos.mpr h),
      min_eq_right (sub_nonneg.mpr hp), sub_self]
  rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rcases le_total E (potential v b k) with ht | ht
  · rw [min_eq_left ht, min_eq_right (sub_le_sub ht le_rfl)]
    linarith
  rw [min_eq_right ht, min_eq_left (sub_le_sub ht le_rfl)]
  linarith

/-- An upgrade helps exactly when it opens more useful delivery opportunities
and the old corridor would have left some stored energy unused. -/
theorem gain_pos_iff (E k : ℝ) (v a b : Fin n → ℝ) :
    0 < gain E k v a b ↔ potential v a k < potential v b k ∧ potential v a k < E := by
  simp [gain, lt_min_iff, lt_max_iff]

/-- Exact break-even cost in money for any delivery improvement at fixed fleet k.
Use remote p t and remote p (t + Δ) for an upgrade, or remote p t and p
for relocation. Price is the common value of one avoided MWh of shortfall. -/
theorem investment_iff (P : FinDist Ω) (E k price cost : ℝ) (b : Ω → Fin n → ℝ)
    (hb : ∀ w i, h w i ≤ b w i) :
    cost + price * P.expect (fun w ↦ unmet E (d w) (b w) k) ≤
      price * P.expect (fun w ↦ unmet E (d w) (h w) k) ↔
    cost ≤ price * P.expect (fun w ↦ gain E k (d w) (h w) (b w)) := by
  have he : (fun w ↦ gain E k (d w) (h w) (b w)) =
      fun w ↦ unmet E (d w) (h w) k - unmet E (d w) (b w) k :=
    funext fun w ↦ (gain_eq E k _ _ _ (hb w)).symm
  rw [he, FinDist.expect_sub, mul_sub, le_sub_iff_add_le]

/-- Increasing delivery capacity preserves all feasible retirements, including
when the extra headroom is state dependent. -/
theorem pass_mono {b : Ω → Fin n → ℝ} (hb : ∀ w i, h w i ≤ b w i)
    {x : ℝ} (hr : Pass d h U τ E K x) : Pass d b U τ E K x := by
  intro P hp Q hq
  refine le_trans (Q.expect_mono _ _ ?_) (hr P hp Q hq)
  intro w
  rw [unmet_eq, unmet_eq]
  exact sub_le_sub_left (min_le_min le_rfl (Finset.sum_le_sum fun i _ ↦
    min_le_min le_rfl (max_le_max (hb w i) le_rfl))) _

/-- With identical stocks and ratings, moving to the load side preserves every
feasible retirement under any ambiguity set and tail mass. -/
theorem local_of_remote (p : ℝ) (x : ℝ)
    (hr : Pass d (fun w i ↦ remote p (h w i)) U τ E K x) :
    Pass d (fun _ _ ↦ p) U τ E K x := by
  exact pass_mono d _ U τ (fun _ _ ↦ min_le_left _ _) hr

/-- A nonnegative addition to residual line capacity preserves adequacy. -/
theorem upgrade (p : ℝ) (Δ : Ω → Fin n → ℝ) (hΔ : ∀ w i, 0 ≤ Δ w i) {x : ℝ}
    (hr : Pass d (fun w i ↦ remote p (h w i)) U τ E K x) :
    Pass d (fun w i ↦ remote p (h w i + Δ w i)) U τ E K x := by
  exact pass_mono d _ U τ (fun w i ↦ min_le_min le_rfl
    (max_le_max (le_add_of_nonneg_right (hΔ w i)) le_rfl)) hr

/-- Equal chances of 5 and 1 MW demand, 3 firm MW, 1 MWh stored, rating 1 MW.
The exact mean credit equals transfer capacity t in the stressed state regardless
of capacity u in the mild state. Swapping (t,u) = (1,0) to (0,1) preserves
the marginal outage frequency but destroys all remote credit. Local credit is 1. -/
theorem stress_credit (t u : unitInterval) (x : ℝ) :
    let P := FinDist.mixture ⟨1/2, by norm_num [Set.mem_Icc]⟩
      (FinDist.pure true) (FinDist.pure false)
    let v := fun w : Bool ↦ fun _ : Fin 1 ↦ if w then (5 : ℝ) else 1
    let a := fun w : Bool ↦ fun _ : Fin 1 ↦ remote 1 (if w then t.val else u.val)
    (x ∈ Set.Icc 0 3 ∧ Pass v a {P} ⟨1, zero_lt_one, le_rfl⟩ 1 3 x) ↔
      x ∈ Set.Icc 0 t.val := by
  intro P v a
  have ht := t.property
  have hu := u.property
  have test : Pass v a {P} ⟨1, zero_lt_one, le_rfl⟩ 1 3 x ↔
      P.expect (fun w ↦ unmet 1 (v w) (a w) (3 - x)) ≤ Battery.baseline P v 3 := by
    unfold Pass
    rw [Set.forall_mem_singleton, ← cvar_le_iff, cvar_full, Battery.tailBaseline, cvar_full]
    rfl
  rw [test]
  norm_num [P, FinDist.expect_mixture, FinDist.expect_pure, Battery.baseline, smul_eq_mul,
    unmet, unserved, a, v, remote, max_eq_left ht.1, max_eq_left hu.1, min_eq_right ht.2,
    min_eq_right hu.2]
  have lower (y z : ℝ) : y ≤ max z (max y 0) :=
    (le_max_left _ _).trans (le_max_right _ _)
  constructor
  · rintro ⟨⟨hx, _⟩, h⟩
    refine ⟨hx, ?_⟩
    have hl := lower (5 - (3 - x) - t.val) (max (5 - (3 - x)) 0 - 1)
    have hn : 0 ≤ max (max (1 - (3 - x)) 0 - 1) (max (1 - (3 - x) - u.val) 0) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith only [h, hl, hn]
  · rintro ⟨hx, hxt⟩
    have h1 := hxt.trans ht.2
    refine ⟨⟨hx, by linarith⟩, ?_⟩
    rw [max_eq_left (show 0 ≤ 5 - (3 - x) by linarith),
      max_eq_right (show 1 - (3 - x) ≤ 0 by linarith),
      max_eq_right (show 1 - (3 - x) - u.val ≤ 0 by linarith [hu.1])]
    have hb : max (5 - (3 - x) - 1) (max (5 - (3 - x) - t.val) 0) ≤ 2 :=
      max_le (by linarith) (max_le (by linarith) (by norm_num))
    norm_num
    linarith

end MathEconLibExamples.FirmCapacity.NetworkStorage
