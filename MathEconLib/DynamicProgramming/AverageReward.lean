/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Average-reward Bellman equations on finite state spaces

Uniform overlap of feasible transition rows contracts the span of differences.
Subtracting the value at a reference state gives an operator whose sufficiently
high iterate contracts in the ordinary sup norm. The reference state fixes the
additive ambiguity of the bias. The gain is independent of this choice.

* `existsUnique_normalized` gives a unique anchored bias and gain.
* `solution_iff_shift` describes every solution, including the converse under translation.
* `exists_and_certify` combines existence with an action test for an approximate table.

The action test concerns maximizers of the Bellman equation. It uses the distance
between the two competing rows for the local comparison.
-/

@[expose] public section

namespace MathEconLib.DynamicProgramming.AverageReward

open MathEconLib.Probability Function NNReal

variable {S A : Type*} [Fintype S]

/-- Half the L1 distance of two finite transition rows. -/
noncomputable def rowTV (p q : FinDist S) : ℝ :=
  (∑ x, |p.pmf x - q.pmf x|) / 2

/-- Each state's bias plus gain is the maximum reward plus expected next bias. -/
def IsSolution (F : S → Finset A) (P : S → A → FinDist S) (r : S → A → ℝ)
    (w : S → ℝ) (g : ℝ) : Prop :=
  ∀ i, (∃ a ∈ F i, w i + g = r i a + (P i a).expect w) ∧
    ∀ a ∈ F i, r i a + (P i a).expect w ≤ w i + g

private theorem tv_nonneg (p q : FinDist S) : 0 ≤ rowTV p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)

private theorem range_bound (p q : FinDist S) (v : S → ℝ) {l u : ℝ}
    (hv : ∀ x, l ≤ v x ∧ v x ≤ u) :
    p.expect v - q.expect v ≤ rowTV p q * (u - l) := by
  let c := (u + l) / 2
  let f := fun x ↦ v x - c
  have shift (D : FinDist S) : D.expect f = D.expect v - c := by
    change D.expect (fun x ↦ v x - (fun _ : S ↦ c) x) = _
    rw [D.expect_sub, D.expect_const]
  have hc : p.expect v - q.expect v = p.expect f - q.expect f := by
    rw [shift, shift]
    ring
  rw [hc]
  unfold rowTV
  rw [show (∑ x, |p.pmf x - q.pmf x|) / 2 * (u - l) =
      (∑ x, |p.pmf x - q.pmf x|) * ((u - l) / 2) by ring]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hf : |f x| ≤ (u - l) / 2 := by
    dsimp only [f, c]
    exact abs_le.mpr ⟨by linarith [(hv x).1], by linarith [(hv x).2]⟩
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf (abs_nonneg _))

private theorem row_bound (o : S) (p q : FinDist S) (v w : S → ℝ) {d : ℝ}
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) :
    (p.expect v - p.expect w) - (q.expect v - q.expect w) ≤ rowTV p q * d := by
  let e := fun x ↦ v x - w x
  have hn : (Finset.univ : Finset S).Nonempty := ⟨o, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ e hn
  have hb : ∀ x, e j ≤ e x ∧ e x ≤ d + e j :=
    fun x ↦ ⟨hj x (Finset.mem_univ _), sub_le_iff_le_add.mp (h x j)⟩
  have hh := range_bound p q e hb
  rw [add_sub_cancel_right] at hh
  rw [← p.expect_sub, ← q.expect_sub]
  exact hh

/-- After n steps the sup norm factor is at most twice κ^n. Choose n large
enough that this is below one, then use the fixed point of the iterate. -/
private theorem fixed_of_span {X : Type*} [Finite X] (o : X) (B : (X → ℝ) → X → ℝ) {κ : ℝ}
    (hk : 0 ≤ κ) (hk' : κ < 1) (ho : ∀ v, B v o = 0)
    (hc : ∀ v w : X → ℝ, ∀ d : ℝ, (∀ i j, (v i - w i) - (v j - w j) ≤ d) →
      ∀ i j, (B v i - B w i) - (B v j - B w j) ≤ κ * d) :
    ∃ w, B w = w := by
  let := Fintype.ofFinite X
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hk'
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at hn
    norm_num at hn
  let K : ℝ≥0 := ⟨κ ^ n * 2, mul_nonneg (pow_nonneg hk _) (by norm_num)⟩
  have hcon : ContractingWith K (B^[n]) := by
    refine ⟨show κ ^ n * 2 < (1 : ℝ) by linarith, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have hi (m : ℕ) (i j : X) :
        (B^[m] v i - B^[m] w i) - (B^[m] v j - B^[m] w j) ≤ κ ^ m * (2 * ‖v - w‖) := by
      induction m generalizing i j with
      | zero =>
        have h (x : X) : |v x - w x| ≤ ‖v - w‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (v - w) x
        simp only [iterate_zero_apply, pow_zero, one_mul]
        linarith [(abs_le.mp (h i)).2, (abs_le.mp (h j)).1]
      | succ m ih =>
        rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
        exact hc _ _ _ ih i j
    have hz (x : X → ℝ) : B^[n] x o = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [hm, iterate_succ_apply', ho]
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))]
    intro i
    change ‖B^[n] v i - B^[n] w i‖ ≤ κ ^ n * 2 * ‖v - w‖
    have h₁ := hi n i o
    have h₂ := hi n o i
    rw [hz, hz] at h₁ h₂
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  exact ⟨_, hcon.isFixedPt_fixedPoint_iterate⟩

variable (F : S → Finset A) (P : S → A → FinDist S) (r : S → A → ℝ)

/-- A gain and a bias exist if all feasible rows have pairwise total variation
bounded strictly below one. Normalize the bias at any reference state. -/
theorem exists_normalized (o : S) (hF : ∀ i, (F i).Nonempty) {κ : ℝ} (hk : κ < 1)
    (hmix : ∀ i j a b, a ∈ F i → b ∈ F j → rowTV (P i a) (P j b) ≤ κ) :
    ∃ w g, w o = 0 ∧ IsSolution F P r w g := by
  have hmax (v : S → ℝ) (i : S) : ∃ y : ℝ,
      (∃ a ∈ F i, y = r i a + (P i a).expect v) ∧
      ∀ a ∈ F i, r i a + (P i a).expect v ≤ y := by
    obtain ⟨a, ha, h⟩ := Finset.exists_max_image (F i)
      (fun b ↦ r i b + (P i b).expect v) (hF i)
    exact ⟨_, ⟨a, ha, rfl⟩, h⟩
  choose T ht using hmax
  let B := fun v i ↦ T v i - T v o
  obtain ⟨a, ha⟩ := hF o
  have hn := (tv_nonneg _ _).trans (hmix o o a a ha ha)
  have hc (v w : S → ℝ) (d : ℝ) (hd : ∀ i j, (v i - w i) - (v j - w j) ≤ d)
      (i j : S) : (B v i - B w i) - (B v j - B w j) ≤ κ * d := by
    obtain ⟨b, hb, hi⟩ := (ht v i).1
    obtain ⟨c, hc, hj⟩ := (ht w j).1
    have h := (row_bound o (P i b) (P j c) v w hd).trans
      (mul_le_mul_of_nonneg_right (hmix i j b c hb hc) (by linarith only [hd o o]))
    dsimp only [B]
    linarith only [hi, hj, (ht w i).2 b hb, (ht v j).2 c hc, h]
  obtain ⟨w, hw⟩ := fixed_of_span o B hn hk (fun v ↦ sub_self _) hc
  refine ⟨w, T w o, ?_, ?_⟩
  · exact (congrFun hw o).symm.trans (sub_self _)
  · intro i
    have hi : w i + T w o = T w i := by
      have h : T w i - T w o = w i := congrFun hw i
      exact (eq_sub_iff_add_eq.mp h.symm)
    rw [hi]
    exact ht w i

/-- Residual span and the spread of one-step model errors jointly control the
span of the difference from any bias. The estimate is invariant to gain shifts. -/
theorem bias_span_le (w : S → ℝ) (g : ℝ) (hw : IsSolution F P r w g)
    {κ : ℝ} (hk : κ < 1)
    (hmix : ∀ i j a b, a ∈ F i → b ∈ F j → rowTV (P i a) (P j b) ≤ κ)
    (v m : S → ℝ) (q : S → A → ℝ) {δ ε : ℝ}
    (hm : ∀ i, (∃ a ∈ F i, m i = q i a) ∧ ∀ a ∈ F i, q i a ≤ m i)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (he : ∀ i j a b, a ∈ F i → b ∈ F j →
      (r j b + (P j b).expect v - q j b) - (r i a + (P i a).expect v - q i a) ≤ ε)
    (x y : S) : (v x - w x) - (v y - w y) ≤ (δ + ε) / (1 - κ) := by
  let e := fun p : S × S ↦ (v p.1 - w p.1) - (v p.2 - w p.2)
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ e
    ⟨(x, y), Finset.mem_univ _⟩
  refine (hmax (x, y) (Finset.mem_univ _)).trans ?_
  obtain ⟨a, ha, hi⟩ := (hm i).1
  obtain ⟨b, hb, hj⟩ := (hw j).1
  have hn : 0 ≤ e (i, j) := (sub_self (v x - w x)).ge.trans (hmax (x, x) (Finset.mem_univ _))
  have h := (row_bound x (P i a) (P j b) v w (d := e (i, j))
    (fun k l ↦ hmax (k, l) (Finset.mem_univ _))).trans
      (mul_le_mul_of_nonneg_right (hmix i j a b ha hb) hn)
  apply (le_div_iff₀ (sub_pos.mpr hk)).2
  dsimp only [e] at h ⊢
  linarith only [hr i j, he i j a b ha hb, hi, hj, (hw i).2 a ha, (hm j).2 b hb, h]

/-- The entire solution set consists of one gain and all constant translates
of any one bias. The reference state witnesses nonemptiness. -/
theorem solution_iff_shift (o : S) {κ : ℝ} (hk : κ < 1)
    (hmix : ∀ i j a b, a ∈ F i → b ∈ F j → rowTV (P i a) (P j b) ≤ κ)
    {w : S → ℝ} {g : ℝ} (hw : IsSolution F P r w g) (v : S → ℝ) (t : ℝ) :
    IsSolution F P r v t ↔ t = g ∧ ∃ c : ℝ, ∀ i, v i = c + w i := by
  constructor
  · intro hv
    have h (i j : S) : (v i - w i) - (v j - w j) ≤ 0 := by
      have hh := bias_span_le F P r w g hw hk hmix v (fun x ↦ v x + t)
        (fun x a ↦ r x a + (P x a).expect v) (δ := 0) (ε := 0) hv
        (fun _ _ ↦ by linarith) (fun _ _ _ _ _ _ ↦ by simp) i j
      simpa only [add_zero, zero_div] using hh
    let c := v o - w o
    have he (i : S) : v i = c + w i := by
      dsimp only [c]
      linarith only [h i o, h o i]
    refine ⟨?_, c, he⟩
    have he' (p : FinDist S) : p.expect v = c + p.expect w := by
      rw [show v = fun i ↦ c + w i from funext he, p.expect_const_add]
    obtain ⟨a, ha, h₁⟩ := (hv o).1
    obtain ⟨b, hb, h₂⟩ := (hw o).1
    linarith only [h₁, h₂, (hw o).2 a ha, (hv o).2 b hb, he o, he' (P o a), he' (P o b)]
  · rintro ⟨rfl, c, hc⟩
    rw [show v = fun i ↦ c + w i from funext hc]
    intro i
    obtain ⟨a, ha, hi⟩ := (hw i).1
    constructor
    · refine ⟨a, ha, ?_⟩
      rw [FinDist.expect_const_add]
      linarith only [hi]
    · intro b hb
      rw [FinDist.expect_const_add]
      linarith only [(hw i).2 b hb]

/-- Fixing the bias at one state selects a unique gain and bias pair. -/
theorem existsUnique_normalized (o : S) (hF : ∀ i, (F i).Nonempty) {κ : ℝ} (hk : κ < 1)
    (hmix : ∀ i j a b, a ∈ F i → b ∈ F j → rowTV (P i a) (P j b) ≤ κ) :
    ∃! z : (S → ℝ) × ℝ, z.1 o = 0 ∧ IsSolution F P r z.1 z.2 := by
  obtain ⟨w, g, ho, hw⟩ := exists_normalized F P r o hF hk hmix
  refine ⟨(w, g), ⟨ho, hw⟩, ?_⟩
  rintro ⟨v, t⟩ ⟨hv, ht⟩
  obtain ⟨he, c, hc⟩ := (solution_iff_shift F P r o hk hmix hw v t).mp ht
  have hv' : v o = 0 := hv
  have hz : c = 0 := by linarith only [hc o, ho, hv']
  exact Prod.ext (funext fun i ↦ (hc i).trans (by rw [hz, zero_add])) he

/-- From finite nonempty menus and mixing alone, construct a normalized solution
and certify the selected action at every solution. The table q can be approximate.
Its row maxima m and residual span δ are observable. The budget ε bounds the spread
of one-step errors, allowing an arbitrary common offset. Equality permits a tie. -/
theorem exists_and_certify (hF : ∀ i, (F i).Nonempty) {κ : ℝ} (hk : κ < 1)
    (hmix : ∀ i j a b, a ∈ F i → b ∈ F j → rowTV (P i a) (P j b) ≤ κ)
    (v m : S → ℝ) (q : S → A → ℝ) {δ ε : ℝ}
    (hm : ∀ i, (∃ a ∈ F i, m i = q i a) ∧ ∀ a ∈ F i, q i a ≤ m i)
    (hr : ∀ i j, (v i - m i) - (v j - m j) ≤ δ)
    (he : ∀ i j a b, a ∈ F i → b ∈ F j →
      (r j b + (P j b).expect v - q j b) - (r i a + (P i a).expect v - q i a) ≤ ε)
    (s : S) {a : A} (ha : a ∈ F s)
    (hg : ∀ b ∈ F s, b ≠ a →
      ε + rowTV (P s a) (P s b) * ((δ + ε) / (1 - κ)) ≤ q s a - q s b) :
    (∃ w g, w s = 0 ∧ IsSolution F P r w g) ∧
      ∀ w g, IsSolution F P r w g → w s + g = r s a + (P s a).expect w := by
  refine ⟨exists_normalized F P r s hF hk hmix, ?_⟩
  intro w g hw
  have h := bias_span_le F P r w g hw hk hmix v m q hm hr he
  refine le_antisymm ?_ ((hw s).2 a ha)
  obtain ⟨b, hb, hsb⟩ := (hw s).1
  by_cases hba : b = a
  · exact le_of_eq (hba ▸ hsb)
  have hrow := row_bound s (P s a) (P s b) v w h
  linarith only [hrow, hg b hb hba, he s s a b ha hb, hsb]

end MathEconLib.DynamicProgramming.AverageReward
