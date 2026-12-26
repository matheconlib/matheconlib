/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.DynamicProgramming.Bellman
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Certifying a stationary policy across discount factors

Both endpoint tests use the same trial table v for the discounted continuation.
Write T₁ for the undiscounted Bellman operator.
For each ordered action comparison, the test uses the advantage at v and
the span of v − t T₁v. Under a cross-state row distance bound k < 1,
the test reduces to affine inequalities in t over ordered state pairs.
Checking them at both ends suffices. Comparing optimal actions only at
the endpoints would not justify the interpolation.

* `interval_certificate` transfers a margin to every discounted fixed point
  in the interval and to an additive solution at one.
* `uniform_policy` bounds loss against the optimal finite-horizon recursion
  with zero terminal payoff. It does not assert finite-horizon optimality.

Point masses recover the deterministic operator and discounted value in #463.
The interval results still require the cross-state row bound. Distinct point
masses have distance one, so this hypothesis can fail for deterministic models.
The stochastic contraction proof follows the same sup-norm argument.

## References

* Martin L. Puterman (1994), *Markov Decision Processes: Discrete Stochastic
  Dynamic Programming*, §§6.6–6.7 and Chapter 8. Span bounds and average reward.
  <https://doi.org/10.1002/9780470316887>.
* Eugene A. Feinberg and Gaojin He (2026), *Optimality Extension for Discounted
  Finite Markov Decision Processes*, §3. <https://doi.org/10.1145/3848038.3848048>.
  Their algorithms extend known optimal sets. Here the input is an arbitrary
  table and the test is sufficient only. We do not locate all policy switches.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability NNReal

namespace MathEconLib.DynamicProgramming.StochasticBellman

variable {S A : Type*} [Fintype S]

/-- Half the L1 distance between two finite transition laws. -/
def tv (p q : FinDist S) : ℝ := (∑ x, |p.pmf x - q.pmf x|) / 2

private theorem tv_span (p q : FinDist S) (f : S → ℝ) {d : ℝ}
    (h : ∀ x y, f x - f y ≤ d) : p.expect f - q.expect f ≤ tv p q * d := by
  obtain ⟨z, _⟩ := p.exists_pmf_pos
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨z, Finset.mem_univ _⟩
  let c := f i + d / 2
  let g := fun x => f x - c
  have shift (D : FinDist S) : D.expect g = D.expect f - c := by
    change D.expect (fun x => f x - (fun _ : S => c) x) = _
    rw [D.expect_sub, D.expect_const]
  rw [show p.expect f - q.expect f = p.expect g - q.expect g by
    rw [shift, shift]; ring]
  unfold tv
  rw [show (∑ x, |p.pmf x - q.pmf x|) / 2 * d =
      (∑ x, |p.pmf x - q.pmf x|) * (d / 2) by ring]
  simp only [FinDist.expect_eq_sum, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hx : |g x| ≤ d / 2 := by
    dsimp only [g, c]
    exact abs_le.mpr ⟨by linarith [hi x (Finset.mem_univ _)], by linarith [h x i]⟩
  rw [← sub_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))

/-- A finite stochastic decision problem. Discount and mixing assumptions enter later. -/
structure Model (S A : Type*) [Fintype S] where
  /-- Feasible actions at each state. -/
  menu : S → Finset A
  /-- Each state admits a decision. -/
  available : ∀ s, (menu s).Nonempty
  /-- One-period return. -/
  reward : S → A → ℝ
  /-- Conditional law of the next state. -/
  row : S → A → FinDist S

variable (M : Model S A) (β : ℝ≥0)

/-- Reward plus discounted expected continuation. -/
def score (v : S → ℝ) (s : S) (a : A) : ℝ :=
  M.reward s a + (β : ℝ) * (M.row s a).expect v

/-- Optimal one-step update over the feasible menu. -/
def bellman (v : S → ℝ) (s : S) : ℝ :=
  (M.menu s).sup' (M.available s) (score M β v s)

theorem score_le_bellman (v : S → ℝ) (s : S) {a : A} (ha : a ∈ M.menu s) :
    score M β v s a ≤ bellman M β v s :=
  Finset.le_sup' (score M β v s) ha

theorem attained (v : S → ℝ) (s : S) :
    ∃ a ∈ M.menu s, bellman M β v s = score M β v s a := by
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image _ (score M β v s) (M.available s)
  exact ⟨a, ha, le_antisymm (Finset.sup'_le _ _ hm) (score_le_bellman M β v s ha)⟩

private theorem bellman_sub_le (v w : S → ℝ) (s : S) :
    bellman M β v s - bellman M β w s ≤ (β : ℝ) * ‖v - w‖ := by
  obtain ⟨a, ha, he⟩ := attained M β v s
  have hh := (M.row s a).abs_expect_sub_le_of_forall v w (C := ‖v - w‖)
    (fun i => by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) i)
  have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) β.coe_nonneg
  have hl := score_le_bellman M β w s ha
  unfold score at he hl
  linarith only [h, he, hl]

theorem contracts (hβ : β < 1) : ContractingWith β (bellman M β) := by
  refine ⟨hβ, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have h := bellman_sub_le M β w v s
  rw [norm_sub_rev w v] at h
  exact ⟨by linarith, bellman_sub_le M β v w s⟩

/-- The discounted fixed point for a discount strictly below one. -/
def valueFunction (hβ : β < 1) : S → ℝ :=
  ContractingWith.fixedPoint (bellman M β) (contracts M β hβ)

theorem fixed (hβ : β < 1) : bellman M β (valueFunction M β hβ) = valueFunction M β hβ :=
  (contracts M β hβ).fixedPoint_isFixedPt

/-- Embed deterministic transitions as point masses. -/
def ofDeterministic [DecidableEq S] (D : FiniteDecisionProblem S A) : Model S A where
  menu := D.feasible
  available := D.feasible_nonempty
  reward := D.reward
  row := fun s a => FinDist.pure (D.transition s a)

/-- Dirac rows give exactly the deterministic Bellman operator, including ties. -/
theorem bellman_ofDeterministic [DecidableEq S] (D : FiniteDecisionProblem S A) (v : S → ℝ) :
    bellman (ofDeterministic D) β v = D.bellman β v := by
  funext s
  obtain ⟨a, ha, he⟩ := attained (ofDeterministic D) β v s
  obtain ⟨b, hb, hf⟩ := D.exists_bellman_eq β v s
  have h₁ := D.objective_le_bellman β v s (a := a) ha
  have h₂ := score_le_bellman (ofDeterministic D) β v s (a := b) hb
  have eq (c : A) : score (ofDeterministic D) β v s c = D.objective β v s c := by
    simp only [score, ofDeterministic, FinDist.expect_pure, FiniteDecisionProblem.objective]
  rw [eq] at he h₂
  exact le_antisymm (he.le.trans h₁) (hf.le.trans h₂)

/-- The deterministic discounted value is recovered without any mixing assumption. -/
theorem valueFunction_ofDeterministic [DecidableEq S] (D : FiniteDecisionProblem S A)
    (hβ : β < 1) :
    valueFunction (ofDeterministic D) β hβ = D.valueFunction β hβ := by
  apply D.eq_valueFunction β hβ
  rw [← bellman_ofDeterministic β D, fixed]

/-- Advantage of the first action over the second at a given continuation. -/
def gap (v : S → ℝ) (s : S) (a b : A) := score M β v s a - score M β v s b

theorem gap_loss (v w : S → ℝ) {d : ℝ}
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) (s : S) (a b : A) :
    gap M β v s a b - gap M β w s a b ≤ (β : ℝ) * tv (M.row s a) (M.row s b) * d := by
  have ht := tv_span (M.row s a) (M.row s b) (fun i => v i - w i) h
  rw [FinDist.expect_sub, FinDist.expect_sub] at ht
  unfold gap score
  linarith only [mul_le_mul_of_nonneg_left ht β.coe_nonneg]

/- Passing to discount one by iterating the anchored Bellman operator. -/
/-- Uniform TV bound across feasible rows at distinct states. -/
def RowBound (k : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ M.menu i, ∀ b ∈ M.menu j,
    tv (M.row i a) (M.row j b) ≤ k

/-- Subtract the value at the reference state after one undiscounted update. -/
private def anchor (o : S) (v : S → ℝ) (i : S) := bellman M 1 v i - bellman M 1 v o

theorem span_step {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (v w : S → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i j, (v i - w i) - (v j - w j) ≤ d) (i j : S) :
    (bellman M 1 v i - bellman M 1 w i) - (bellman M 1 v j - bellman M 1 w j) ≤ k * d := by
  by_cases hij : i = j
  · rw [hij, sub_self]
    exact mul_nonneg hk hd
  obtain ⟨a, ha, hi⟩ := attained M 1 v i
  obtain ⟨b, hb, hj⟩ := attained M 1 w j
  have ha' := score_le_bellman M 1 w i ha
  have hb' := score_le_bellman M 1 v j hb
  have ht := (tv_span (M.row i a) (M.row j b) (fun t => v t - w t) h).trans
    (mul_le_mul_of_nonneg_right (mix i j hij a ha b hb) hd)
  rw [FinDist.expect_sub, FinDist.expect_sub] at ht
  simp only [score, NNReal.coe_one, one_mul] at hi hj ha' hb'
  linarith only [ht, hi, hj, ha', hb']

private theorem anchor_power (o : S) {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (v w : S → ℝ) (n : ℕ) (i j : S) :
    ((anchor M o)^[n] v i - (anchor M o)^[n] w i) -
    ((anchor M o)^[n] v j - (anchor M o)^[n] w j) ≤ k ^ n * (2 * ‖v - w‖) := by
  induction n generalizing i j with
  | zero =>
    have h (s : S) := norm_le_pi_norm (v - w) s
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    linarith only [(h i).2, (h j).1]
  | succ n ih =>
    have hh := span_step M hk mix _ _ (mul_nonneg (pow_nonneg hk n)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (v - w)))) ih i j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
    unfold anchor at hh ⊢
    linarith only [hh]

/-- Existence of the average-reward optimality equation, even when distinct
rows overlap pairwise but have no global minorizing distribution. -/
theorem bias_exists (o : S) {k : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) (mix : RowBound M k) :
    ∃ w : S → ℝ, ∃ g : ℝ, ∀ i, bellman M 1 w i = w i + g := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hk1
  let K : ℝ≥0 := ⟨k ^ (n + 1) * 2, mul_nonneg (pow_nonneg hk _) (by norm_num)⟩
  have hK : K < 1 := by
    change k ^ (n + 1) * 2 < (1 : ℝ)
    rw [pow_succ]
    linarith only [hn, mul_le_of_le_one_right (pow_nonneg hk n) hk1.le]
  have hc : ContractingWith K ((anchor M o)^[n + 1]) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
      (mul_nonneg K.coe_nonneg (norm_nonneg _))]
    intro s
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hz (u : S → ℝ) : (anchor M o)^[n + 1] u o = 0 := by
      rw [Function.iterate_succ_apply']
      exact sub_self _
    have h := anchor_power M o hk mix v w (n + 1) s o
    have h' := anchor_power M o hk mix v w (n + 1) o s
    rw [hz, hz] at h h'
    rw [show (K : ℝ) = k ^ (n + 1) * 2 from rfl]
    constructor <;> linarith only [h, h']
  let w := ContractingWith.fixedPoint _ hc
  have hw : anchor M o w = w := hc.isFixedPt_fixedPoint_iterate
  refine ⟨w, bellman M 1 w o, fun i => ?_⟩
  exact sub_eq_iff_eq_add.mp (congrFun hw i)

/- One approximate continuation table, a continuum of discounts.
The endpoint tests below are affine after multiplying by 1 - βk. -/
/-- Error in the continuation equation v = t bellman₁v. -/
def defect (v : S → ℝ) (t : ℝ) (i : S) := v i - t * bellman M 1 v i

theorem bridge_span {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (v w : S → ℝ) (g : ℝ) (sol : ∀ i, bellman M β w i = w i + g)
    (hc : (β : ℝ) * k < 1) {d : ℝ}
    (test : ∀ i j, defect M v β i - defect M v β j ≤ d)
    (x y : S) :
    (v x - (β : ℝ) * w x) - (v y - (β : ℝ) * w y) ≤ d / (1 - (β : ℝ) * k) := by
  let z := fun i => (β : ℝ) * w i
  have hT (i : S) : bellman M 1 z i = w i + g := by
    rw [← sol]
    have h : score M 1 z i = score M β w i := by
      funext a
      have hh : (M.row i a).expect z = (β : ℝ) * (M.row i a).expect w :=
        (M.row i a).expect_smul (β : ℝ) w
      simp only [score, NNReal.coe_one, one_mul, hh]
    unfold bellman
    rw [h]
  let f := fun p : S × S => (v p.1 - z p.1) - (v p.2 - z p.2)
  obtain ⟨⟨i, j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(x, y), Finset.mem_univ _⟩
  refine (hm (x, y) (Finset.mem_univ _)).trans ?_
  have hpos : 0 ≤ f (i, j) := by
    simpa only [f, sub_self] using hm (i, i) (Finset.mem_univ _)
  have ht := span_step M hk mix v z hpos (fun r s => hm (r, s) (Finset.mem_univ _)) i j
  rw [hT, hT] at ht
  apply (le_div_iff₀ (sub_pos.mpr hc)).2
  have hh := mul_le_mul_of_nonneg_left ht β.coe_nonneg
  have he := test i j
  unfold defect at he
  dsimp only [f, z] at hh ⊢
  linarith only [he, hh]

theorem bridge_gap {k : ℝ} (hk : 0 ≤ k) (mix : RowBound M k)
    (v w : S → ℝ) (g : ℝ) (sol : ∀ i, bellman M β w i = w i + g)
    (hc : (β : ℝ) * k < 1) (s : S) (a b : A) (m : ℝ)
    (test : ∀ i j, tv (M.row s a) (M.row s b) *
      (defect M v β i - defect M v β j) ≤
      (1 - (β : ℝ) * k) * (gap M 1 v s a b - m)) :
    m ≤ gap M β w s a b := by
  let f := fun p : S × S => defect M v β p.1 - defect M v β p.2
  obtain ⟨⟨i, j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(s, s), Finset.mem_univ _⟩
  have hb := bridge_span M β hk mix v w g sol hc (d := f (i, j))
    (fun r t => hm (r, t) (Finset.mem_univ _))
  let z := fun i => (β : ℝ) * w i
  have hscore (c : A) : score M 1 z s c = score M β w s c := by
    have hh : (M.row s c).expect z = (β : ℝ) * (M.row s c).expect w :=
      (M.row s c).expect_smul (β : ℝ) w
    simp only [score, NNReal.coe_one, one_mul, hh]
  have hg := gap_loss M 1 v z hb s a b
  have he : gap M 1 z s a b = gap M β w s a b := by rw [gap, hscore, hscore, gap]
  rw [he, NNReal.coe_one, one_mul, ← mul_div_assoc] at hg
  have h := (le_div_iff₀ (sub_pos.mpr hc)).mp hg
  dsimp only [f] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hc)
  linarith only [h, test i j]

/-- At one discount, the signed residual span controls the error in an action
gap. A common transition row or a zero discount removes the correction. -/
theorem discounted_gap_lower_bound (hβ : β < 1) {k δ : ℝ} (hk : 0 ≤ k)
    (mix : RowBound M k) (hc : (β : ℝ) * k < 1) (v : S → ℝ)
    (hr : ∀ i j, (v i - bellman M β v i) - (v j - bellman M β v j) ≤ δ)
    (s : S) (a b : A) :
    gap M β v s a b - (β : ℝ) * tv (M.row s a) (M.row s b) * δ / (1 - (β : ℝ) * k) ≤
      gap M β (valueFunction M β hβ) s a b := by
  let z := fun i => (β : ℝ) * v i
  have hs (i : S) : score M 1 z i = score M β v i := by
    funext c
    have he : (M.row i c).expect z = (β : ℝ) * (M.row i c).expect v :=
      (M.row i c).expect_smul (β : ℝ) v
    simp only [score, NNReal.coe_one, one_mul, he]
  have hd (i : S) : defect M z β i = (β : ℝ) * (v i - bellman M β v i) := by
    unfold defect bellman
    rw [hs]
    exact (mul_sub _ _ _).symm
  apply bridge_gap M β hk mix z (valueFunction M β hβ) 0
    (by intro i; rw [fixed, add_zero]) hc
  intro i j
  rw [hd, hd, ← mul_sub, show gap M 1 z s a b = gap M β v s a b by
    rw [gap, hs, gap], sub_sub_cancel, mul_div_cancel₀ _ (sub_pos.mpr hc).ne']
  have ht : 0 ≤ tv (M.row s a) (M.row s b) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [← mul_assoc, mul_comm (tv _ _)]
  exact mul_le_mul_of_nonneg_left (hr i j) (mul_nonneg β.coe_nonneg ht)

/-- A feasible action attaining nonnegative certified gaps against its menu
attains the optimal update. Equality permits ties. -/
theorem score_eq_valueFunction_of_residual (hβ : β < 1) {k δ : ℝ} (hk : 0 ≤ k)
    (mix : RowBound M k) (hc : (β : ℝ) * k < 1) (v : S → ℝ)
    (hr : ∀ i j, (v i - bellman M β v i) - (v j - bellman M β v j) ≤ δ)
    (s : S) {a : A} (ha : a ∈ M.menu s)
    (test : ∀ b ∈ M.menu s,
      (β : ℝ) * tv (M.row s a) (M.row s b) * δ / (1 - (β : ℝ) * k) ≤ gap M β v s a b) :
    score M β (valueFunction M β hβ) s a = valueFunction M β hβ s := by
  have he := congrFun (fixed M β hβ) s
  refine (le_antisymm (score_le_bellman M β (valueFunction M β hβ) s ha) ?_).trans he
  apply Finset.sup'_le
  intro b hb
  exact sub_nonneg.mp ((sub_nonneg.mpr (test b hb)).trans
    (discounted_gap_lower_bound M β hβ hk mix hc v hr s a b))

/-- Pairwise affine test at one endpoint for the requested margin. -/
def MarginTest (v : S → ℝ) (k t : ℝ) (s : S) (a b : A) (m : ℝ) : Prop :=
  ∀ i j, tv (M.row s a) (M.row s b) * (defect M v t i - defect M v t j) ≤
    (1 - t * k) * (gap M 1 v s a b - m)

private theorem interpolate (v : S → ℝ) {k l t : ℝ} (hl : l < 1) (hlt : l ≤ t) (ht : t ≤ 1)
    (s : S) (a b : A) (m : ℝ) (lo : MarginTest M v k l s a b m) (hi : MarginTest M v k 1 s a b m) :
    MarginTest M v k t s a b m := by
  intro i j
  have h := mul_le_mul_of_nonneg_left (lo i j) (sub_nonneg.mpr ht)
  have h' := mul_le_mul_of_nonneg_left (hi i j) (sub_nonneg.mpr hlt)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  unfold defect at h h' ⊢
  linarith only [h, h']

/-- Use the same trial table for discounted continuation at both endpoints.
Below one the margin holds at the discounted fixed point. At one it holds
at an additive Bellman solution. -/
theorem interval_certificate (o : S) {k l : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (mix : RowBound M k) (hl : l < 1)
    (v : S → ℝ) (s : S) (a b : A) (m : ℝ)
    (lo : MarginTest M v k l s a b m) (hi : MarginTest M v k 1 s a b m) :
    (∀ t : ℝ≥0, l ≤ (t : ℝ) → ∀ ht : t < 1, m ≤ gap M t (valueFunction M t ht) s a b) ∧
    (∃ w : S → ℝ, ∃ g : ℝ, (∀ i, bellman M 1 w i = w i + g) ∧ m ≤ gap M 1 w s a b) := by
  constructor
  · intro t hlt ht
    have ht' : (t : ℝ) < 1 := ht
    exact bridge_gap M t hk mix v (valueFunction M t ht) 0
      (by intro i; rw [fixed, add_zero])
      (lt_of_le_of_lt (mul_le_of_le_one_left hk ht'.le) hk1) s a b m
      (interpolate M v hl hlt ht'.le s a b m lo hi)
  · obtain ⟨w, g, hw⟩ := bias_exists M o hk hk1 mix
    exact ⟨w, g, hw,bridge_gap M 1 hk mix v w g hw
      (by rw [NNReal.coe_one, one_mul]; exact hk1) s a b m hi⟩

/- Finite-horizon consequences. The benchmark reoptimizes at every horizon.
The competitor π uses one stationary action forever. -/
/-- One-step evaluation of a fixed stationary rule. -/
def policyStep (π : S → A) (v : S → ℝ) (s : S) := score M β v s (π s)

theorem cross_expect (p q : FinDist S) (f g : S → ℝ) {D : ℝ}
    (h : ∀ i j, f i - g j ≤ D) : p.expect f - q.expect g ≤ D := by
  apply sub_le_iff_le_add.mpr
  rw [← p.expect_const (D + q.expect g)]
  apply FinDist.expect_mono
  intro i
  have hh := q.expect_mono (fun _ => f i) (fun j => D + g j)
    (fun j => sub_le_iff_le_add.mp (h i j))
  rwa [q.expect_const, q.expect_const_add] at hh

theorem horizon_regret (π : S → A) (w : S → ℝ) (g D : ℝ)
    (sol : ∀ i, bellman M β w i = w i + g)
    (opt : ∀ i, policyStep M β π w i = w i + g)
    (span : ∀ i j, w i - w j ≤ D) (n : ℕ) (s : S) :
    (bellman M β)^[n] 0 s - (policyStep M β π)^[n] 0 s ≤ (β : ℝ) ^ n * D := by
  have bound (m : ℕ) (i j : S) :
      ((bellman M β)^[m] 0 i - w i) - ((policyStep M β π)^[m] 0 j - w j) ≤ (β : ℝ) ^ m * D := by
    induction m generalizing i j with
    | zero =>
      simp only [Function.iterate_zero_apply, Pi.zero_apply, pow_zero, one_mul]
      linarith only [span j i]
    | succ m ih =>
      let u := (bellman M β)^[m] 0
      let z := (policyStep M β π)^[m] 0
      obtain ⟨a,ha,he⟩ := attained M β u i
      have hi := score_le_bellman M β w i ha
      rw [sol] at hi
      have hj := opt j
      have ht := cross_expect (M.row i a) (M.row j (π j))
        (fun x => u x - w x) (fun y => z y - w y) ih
      rw [FinDist.expect_sub, FinDist.expect_sub] at ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
      change (bellman M β u i - w i) - (policyStep M β π z j - w j) ≤ _
      rw [he]
      dsimp only [policyStep, score] at hi hj ⊢
      linarith only [hi, hj, mul_le_mul_of_nonneg_left ht β.coe_nonneg]
  linarith only [bound n s s]

theorem bias_span {k R : ℝ} (mix : RowBound M k) (hc : (β : ℝ) * k < 1)
    (hr : ∀ i j, bellman M 0 0 i - bellman M 0 0 j ≤ R)
    (w : S → ℝ) (g : ℝ) (sol : ∀ i, bellman M β w i = w i + g) (x y : S) :
    w x - w y ≤ R / (1 - (β : ℝ) * k) := by
  let f := fun p : S × S => w p.1 - w p.2
  obtain ⟨⟨i, j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ f
    ⟨(x, y), Finset.mem_univ _⟩
  refine (hm (x, y) (Finset.mem_univ _)).trans ?_
  change w i - w j ≤ _
  by_cases hij : i = j
  · rw [hij, sub_self]
    exact div_nonneg (by simpa using hr i i) (sub_pos.mpr hc).le
  obtain ⟨a, ha, hi⟩ := attained M β w i
  obtain ⟨b, hb, hj⟩ := attained M 0 0 j
  have hia := score_le_bellman M 0 0 i ha
  have hjb := score_le_bellman M β w j hb
  rw [sol] at hi hjb
  have hp : 0 ≤ w i - w j := by simpa only [f, sub_self] using hm (i, i) (Finset.mem_univ _)
  have ht := (tv_span (M.row i a) (M.row j b) w (d := w i - w j)
    (fun r t => hm (r, t) (Finset.mem_univ _))).trans
    (mul_le_mul_of_nonneg_right (mix i j hij a ha b hb) hp)
  apply (le_div_iff₀ (sub_pos.mpr hc)).2
  simp only [score, NNReal.coe_zero, zero_mul, add_zero] at hi hj hia hjb
  linarith only [hr i j, hi, hj, hia, hjb, mul_le_mul_of_nonneg_left ht β.coe_nonneg]

/-- One trial table v and one feasible stationary policy across all discounts.
Both n-step recursions start with zero terminal payoff. The optimal recursion
exceeds policy evaluation by at most βⁿ R / (1 − βk). The additive gain is
zero below one and can be nonzero at one. -/
theorem uniform_policy (o : S) {k l R : ℝ}
    (hk : 0 ≤ k) (hk1 : k < 1) (mix : RowBound M k) (hl : l < 1)
    (hr : ∀ i j, bellman M 0 0 i - bellman M 0 0 j ≤ R)
    (v : S → ℝ) (π : S → A) (ha : ∀ s, π s ∈ M.menu s)
    (lo : ∀ s b, b ∈ M.menu s → MarginTest M v k l s (π s) b 0)
    (hi : ∀ s b, b ∈ M.menu s → MarginTest M v k 1 s (π s) b 0)
    (hlβ : l ≤ (β : ℝ)) (hb : β ≤ 1) :
    ∃ w : S → ℝ, ∃ g : ℝ, (β < 1 → g = 0) ∧ (∀ s, bellman M β w s = w s + g) ∧
      (∀ s, policyStep M β π w s = w s + g) ∧
      ∀ n : ℕ, ∀ s, (bellman M β)^[n] 0 s - (policyStep M β π)^[n] 0 s ≤
        (β : ℝ) ^ n * (R / (1 - (β : ℝ) * k)) := by
  have hc : (β : ℝ) * k < 1 := lt_of_le_of_lt
    (mul_le_of_le_one_left hk (show (β : ℝ) ≤ 1 from hb)) hk1
  have ex : ∃ w : S → ℝ, ∃ g : ℝ, (β < 1 → g = 0) ∧ ∀ s, bellman M β w s = w s + g := by
    rcases hb.eq_or_lt with h | h
    · rw [h]
      obtain ⟨w, g, hw⟩ := bias_exists M o hk hk1 mix
      exact ⟨w, g, fun hlt => (lt_irrefl _ hlt).elim, hw⟩
    · exact ⟨valueFunction M β h, 0, fun _ => rfl, by intro s; rw [fixed, add_zero]⟩
  obtain ⟨w, g, hg, sol⟩ := ex
  have opt (s : S) : policyStep M β π w s = w s + g := by
    rw [← sol]
    refine le_antisymm (score_le_bellman M β w s (ha s)) ?_
    obtain ⟨b, hb', he⟩ := attained M β w s
    rw [he]
    exact sub_nonneg.mp (bridge_gap M β hk mix v w g sol hc s (π s) b 0
      (interpolate M v hl hlβ (show (β : ℝ) ≤ 1 from hb) s (π s) b 0
        (lo s b hb') (hi s b hb')))
  exact ⟨w, g, hg, sol, opt, horizon_regret M β π w g _ sol opt (bias_span M β mix hc hr w g sol)⟩

end MathEconLib.DynamicProgramming.StochasticBellman
