/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp two-moment bounds on a European call payoff

Classical semiparametric bounds of Andrew W. Lo (1987), Journal of Financial Economics 19(2),
373–387; https://web.mit.edu/alo/OldFiles/www/Papers/lo-87.html.
Here the expected payoff is evaluated under a supplied finite law. No pricing measure,
discount factor, diffusion, or market calibration is asserted. The second moment is raw,
not centered. The two branches arise from the nonnegative support restriction.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.CallMomentBound

variable {Ω : Type*} [Fintype Ω]

/-- Undiscounted European call payoff. -/
def payoff (K x : ℝ) : ℝ := max (x - K) 0

private theorem expect_scale (μ : FinDist Ω) (X : Ω → ℝ) (a : ℝ) :
    μ.expect (fun ω ↦ a * X ω) = a * μ.expect X :=
  μ.expect_smul a X

private theorem expect_quad (μ : FinDist Ω) (X : Ω → ℝ) (a b c d : ℝ) :
    μ.expect (fun ω ↦ (a * X ω ^ 2 + b * X ω + c) / d) =
      (a * μ.expect (fun ω ↦ X ω ^ 2) + b * μ.expect X + c) / d := by
  have he : (fun ω ↦ (a * X ω ^ 2 + b * X ω + c) / d) =
      fun ω ↦ d⁻¹ * (a * X ω ^ 2 + b * X ω + c) := by
    funext ω
    rw [div_eq_inv_mul]
  rw [he, expect_scale]
  have h := μ.expect_add ((fun ω ↦ a * X ω ^ 2) + fun ω ↦ b * X ω) (fun _ ↦ c)
  change μ.expect (fun ω ↦ a * X ω ^ 2 + b * X ω + c) = _ at h
  rw [h, μ.expect_add, expect_scale, expect_scale, μ.expect_const, div_eq_inv_mul]

/-- The symmetric quadratic majorant is sound on the entire real line. -/
theorem symmetric_majorant (K x r : ℝ) (hr : 0 < r) :
    payoff K x ≤ (x ^ 2 + 2 * (r - K) * x + (r - K) ^ 2) / (4 * r) := by
  have hd : 0 < 4 * r := by positivity
  unfold payoff
  apply (le_div_iff₀ hd).2
  rcases le_total (x - K) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    nlinarith only [sq_nonneg (x - K + r)]
  · rw [max_eq_left h]
    nlinarith only [sq_nonneg (x - K - r)]

/-- On a nonnegative support a quadratic touching zero and b improves the bound for b ≥ 2K. -/
theorem support_majorant (K x b : ℝ) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hb : 0 < b) (h2 : 2 * K ≤ b) :
    payoff K x ≤ (K * x ^ 2 + (b ^ 2 - 2 * K * b) * x) / b ^ 2 := by
  unfold payoff
  apply (le_div_iff₀ (sq_pos_of_pos hb)).2
  rcases le_total (x - K) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    have hc : 0 ≤ b ^ 2 - 2 * K * b := by
      nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr h2)]
    exact add_nonneg (mul_nonneg hK (sq_nonneg _)) (mul_nonneg hc hx)
  · rw [max_eq_left h]
    nlinarith only [mul_nonneg hK (sq_nonneg (x - b))]

/-- First moment and raw second moment suffice for the symmetric upper certificate. -/
theorem symmetric_upper (μ : FinDist Ω) (X : Ω → ℝ) (m q K r : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hr : 0 < r) (hr2 : r ^ 2 = q - 2 * K * m + K ^ 2) :
    μ.expect (fun ω ↦ payoff K (X ω)) ≤ (m - K + r) / 2 := by
  have h := μ.expect_mono _ _ (fun ω ↦ symmetric_majorant K (X ω) r hr)
  have he : μ.expect (fun ω ↦
      (X ω ^ 2 + 2 * (r - K) * X ω + (r - K) ^ 2) / (4 * r)) =
      (q + 2 * (r - K) * m + (r - K) ^ 2) / (4 * r) := by
    simpa only [hm, hq, one_mul] using expect_quad μ X 1 (2 * (r - K)) ((r - K)^2) (4*r)
  rw [he] at h
  refine h.trans_eq ?_
  apply (div_eq_iff (by positivity : 4 * r ≠ 0)).2
  nlinarith only [hr2]

/-- Second branch, with b=q/m. No positivity of individual state probabilities is needed. -/
theorem support_upper (μ : FinDist Ω) (X : Ω → ℝ) (m q K : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hm0 : 0 < m) (hq0 : 0 < q) (hK : 0 ≤ K) (h2 : 2 * K * m ≤ q)
    (hX : ∀ ω, 0 ≤ X ω) :
    μ.expect (fun ω ↦ payoff K (X ω)) ≤ m - K * m ^ 2 / q := by
  let b := q / m
  have hb : 0 < b := div_pos hq0 hm0
  have hb2 : 2 * K ≤ b := (le_div_iff₀ hm0).2 h2
  have h := μ.expect_mono _ _ (fun ω ↦ support_majorant K (X ω) b hK (hX ω) hb hb2)
  have he : μ.expect (fun ω ↦
      (K * X ω ^ 2 + (b ^ 2 - 2 * K * b) * X ω) / b ^ 2) =
      (K * q + (b ^ 2 - 2 * K * b) * m) / b ^ 2 := by
    simpa only [hm, hq, add_zero] using expect_quad μ X K (b^2 - 2*K*b) 0 (b^2)
  rw [he] at h
  refine h.trans_eq ?_
  dsimp [b]
  field_simp [hm0.ne', hq0.ne']
  ring

/-- Zero variance around the strike forces equality to the strike on positive mass states. -/
theorem zero_radius (μ : FinDist Ω) (X : Ω → ℝ) (m q K : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hr : q - 2 * K * m + K ^ 2 = 0) :
    μ.expect (fun ω ↦ payoff K (X ω)) = 0 := by
  have he : μ.expect (fun ω ↦ (X ω - K)^2) = 0 := by
    have heq : (fun ω ↦ (X ω - K)^2) =
        fun ω ↦ (1 * X ω ^ 2 + (-2*K) * X ω + K^2) / 1 := by
      funext ω
      ring
    rw [heq, expect_quad, hm, hq]
    nlinarith only [hr]
  simp only [FinDist.expect_eq_sum, smul_eq_mul] at he
  have hz : ∀ ω, 0 < μ.pmf ω → X ω = K := by
    intro ω hω
    classical
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v (_ : v ∈ Finset.univ) ↦ mul_nonneg (μ.nonneg v) (sq_nonneg (X v - K)))).mp
        he ω (Finset.mem_univ ω)
    have hsq := (mul_eq_zero.mp hh).resolve_left hω.ne'
    rw [pow_two] at hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
  rw [FinDist.expect_eq_sum]
  apply Finset.sum_eq_zero
  intro ω _
  rcases (μ.nonneg ω).eq_or_lt with h | h
  · change μ.pmf ω * payoff K (X ω) = 0
    rw [← h, zero_mul]
  · simp [payoff, hz ω h]

/-- A native two-outcome law. The probability is that of the upper atom. -/
def twoAtom (p : unitInterval) : FinDist Bool :=
  FinDist.mixture p (FinDist.pure true) (FinDist.pure false)

/-- Exact evaluation under the two-outcome law. -/
theorem expect_twoAtom (p : unitInterval) (f : Bool → ℝ) :
    (twoAtom p).expect f = (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  simp only [twoAtom, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]

/-- Attaining nonnegative law in the symmetric branch: support K ± r. -/
theorem symmetric_attains (m q K r : ℝ) (hm : m ^ 2 ≤ q)
    (hr : 0 < r) (hK : r ≤ K) (hr2 : r ^ 2 = q - 2 * K * m + K ^ 2) :
    ∃ μ : FinDist Bool, ∃ X : Bool → ℝ, (∀ ω, 0 ≤ X ω) ∧
      μ.expect X = m ∧ μ.expect (fun ω ↦ X ω ^ 2) = q ∧
      μ.expect (fun ω ↦ payoff K (X ω)) = (m - K + r) / 2 := by
  have habs := abs_le_of_sq_le_sq' (show (m - K)^2 ≤ r^2 by nlinarith only [hm, hr2]) hr.le
  have hlow : -1 ≤ (m-K)/r := by
    apply (le_div_iff₀ hr).2
    linarith only [habs.1]
  have hhigh : (m-K)/r ≤ 1 := by
    apply (div_le_iff₀ hr).2
    linarith only [habs.2]
  let p : unitInterval := ⟨(1+(m-K)/r)/2, by constructor <;> linarith⟩
  let X : Bool → ℝ := fun z ↦ if z then K+r else K-r
  refine ⟨twoAtom p, X, ?_, ?_, ?_, ?_⟩
  · intro z
    cases z
    · change 0 ≤ K-r
      linarith only [hK]
    · change 0 ≤ K+r
      linarith only [hK, hr]
  · rw [expect_twoAtom]
    dsimp [X, p]
    field_simp [hr.ne']
    ring
  · rw [expect_twoAtom]
    have hq' : q = r^2 + 2*K*m - K^2 := by linarith only [hr2]
    rw [hq']
    dsimp [X, p]
    field_simp [hr.ne']
    ring
  · rw [expect_twoAtom]
    have ht : payoff K (X true) = r := by
      change max (K+r-K) 0 = r
      rw [show K+r-K = r by ring, max_eq_left hr.le]
    have hf : payoff K (X false) = 0 := by
      change max (K-r-K) 0 = 0
      exact max_eq_right (by linarith only [hr])
    rw [ht, hf, mul_zero, add_zero]
    dsimp [p]
    field_simp [hr.ne']
    ring

/-- Attaining nonnegative law in the support branch: support zero and q/m. -/
theorem support_attains (m q K : ℝ) (hm : 0 < m) (hq : m ^ 2 ≤ q)
    (hK : 0 ≤ K) (h2 : 2 * K * m ≤ q) :
    ∃ μ : FinDist Bool, ∃ X : Bool → ℝ, (∀ ω, 0 ≤ X ω) ∧
      μ.expect X = m ∧ μ.expect (fun ω ↦ X ω ^ 2) = q ∧
      μ.expect (fun ω ↦ payoff K (X ω)) = m - K * m ^ 2 / q := by
  have hq0 : 0 < q := lt_of_lt_of_le (sq_pos_of_pos hm) hq
  let p : unitInterval := ⟨m^2/q, div_nonneg (sq_nonneg _) hq0.le, (div_le_one hq0).2 hq⟩
  let b := q/m
  have hb : 0 < b := div_pos hq0 hm
  have hb2 : 2*K ≤ b := (le_div_iff₀ hm).2 h2
  let X : Bool → ℝ := fun z ↦ if z then b else 0
  refine ⟨twoAtom p, X, ?_, ?_, ?_, ?_⟩
  · intro z
    cases z
    · exact le_rfl
    · exact hb.le
  · rw [expect_twoAtom]
    dsimp [X, p, b]
    field_simp [hm.ne', hq0.ne']
    ring
  · rw [expect_twoAtom]
    dsimp [X, p, b]
    field_simp [hm.ne', hq0.ne']
    ring
  · rw [expect_twoAtom]
    have ht : payoff K (X true) = b - K := by
      change max (b-K) 0 = b-K
      exact max_eq_left (by linarith only [hb2, hK])
    have hf : payoff K (X false) = 0 := by
      change max (0-K) 0 = 0
      exact max_eq_right (by linarith only [hK])
    rw [ht, hf, mul_zero, add_zero]
    dsimp [p, b]
    field_simp [hm.ne', hq0.ne']

/-- At zero radius the deterministic law gives the exact payoff, including q=m². -/
theorem zero_radius_attains (m q K : ℝ) (hm : 0 ≤ m) (hq : m ^ 2 ≤ q)
    (hr : q - 2 * K * m + K ^ 2 = 0) :
    ∃ μ : FinDist Bool, ∃ X : Bool → ℝ, (∀ ω, 0 ≤ X ω) ∧
      μ.expect X = m ∧ μ.expect (fun ω ↦ X ω ^ 2) = q ∧
      μ.expect (fun ω ↦ payoff K (X ω)) = 0 := by
  have hs : (m-K)^2 ≤ 0 := by nlinarith only [hq, hr]
  have h := abs_le_of_sq_le_sq' (show (m-K)^2 ≤ (0:ℝ)^2 by simpa using hs) le_rfl
  have hmk : m=K := by linarith only [h.1,h.2]
  have hq' : m^2=q := by rw [← hmk] at hr; nlinarith only [hr]
  exact ⟨FinDist.pure true, fun _ ↦ m, fun _ ↦ hm,
    by rw [FinDist.expect_pure], by rw [FinDist.expect_pure]; exact hq',
    by rw [FinDist.expect_pure]; simp [payoff, hmk]⟩

/-- Formula agreement at the moment-branch boundary. -/
theorem boundary_agreement (m q K : ℝ) (_hm : 0 < m) (hK : 0 < K)
    (h : q = 2 * K * m) :
    (m-K+K)/2 = m-K*m^2/q := by
  rw [h]
  field_simp [_hm.ne', hK.ne']
  ring

/-- The sharp bound when the symmetric two-atom support fits in the nonnegative axis. -/
theorem low_branch (μ : FinDist Ω) (X : Ω → ℝ) (m q K : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hm0 : 0 < m) (hq0 : m ^ 2 ≤ q) (hK : 0 ≤ K) (hc : q ≤ 2 * K * m) :
    let r := Real.sqrt (q-2*K*m+K^2)
    μ.expect (fun ω ↦ payoff K (X ω)) ≤ (m-K+r)/2 ∧
    ∃ ν : FinDist Bool, ∃ Y : Bool → ℝ, (∀ ω, 0 ≤ Y ω) ∧
      ν.expect Y = m ∧ ν.expect (fun ω ↦ Y ω ^ 2) = q ∧
      ν.expect (fun ω ↦ payoff K (Y ω)) = (m-K+r)/2 := by
  intro r
  have hn : 0 ≤ q-2*K*m+K^2 := by nlinarith only [hq0, sq_nonneg (m-K)]
  have hr2 : r^2 = q-2*K*m+K^2 := Real.sq_sqrt hn
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hRK : r ≤ K := le_of_sq_le_sq (by linarith only [hr2,hc]) hK
  rcases hr.eq_or_lt with hz | hp
  · have hzero : q-2*K*m+K^2 = 0 := by rw [← hr2, ← hz]; ring
    have hs : (m-K)^2 ≤ 0 := by nlinarith only [hq0, hzero]
    have habs := abs_le_of_sq_le_sq' (show (m-K)^2 ≤ (0:ℝ)^2 by simpa using hs) le_rfl
    have hmk : m=K := by linarith only [habs.1,habs.2]
    have hval : (m-K+r)/2 = 0 := by rw [hmk, ← hz]; ring
    rw [hval]
    exact ⟨(zero_radius μ X m q K hm hq hzero).le,
      zero_radius_attains m q K hm0.le hq0 hzero⟩
  · exact ⟨symmetric_upper μ X m q K r hm hq hp hr2,
      symmetric_attains m q K r hq0 hp hRK hr2⟩

/-- The sharp support-constrained branch, including strike zero. -/
theorem high_branch (μ : FinDist Ω) (X : Ω → ℝ) (m q K : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hm0 : 0 < m) (hq0 : m ^ 2 ≤ q) (hK : 0 ≤ K) (hc : 2 * K * m ≤ q)
    (hX : ∀ ω, 0 ≤ X ω) :
    μ.expect (fun ω ↦ payoff K (X ω)) ≤ m-K*m^2/q ∧
    ∃ ν : FinDist Bool, ∃ Y : Bool → ℝ, (∀ ω, 0 ≤ Y ω) ∧
      ν.expect Y = m ∧ ν.expect (fun ω ↦ Y ω ^ 2) = q ∧
      ν.expect (fun ω ↦ payoff K (Y ω)) = m-K*m^2/q :=
  ⟨support_upper μ X m q K hm hq hm0 (lt_of_lt_of_le (sq_pos_of_pos hm0) hq0) hK hc hX,
    support_attains m q K hm0 hq0 hK hc⟩

end MathEconLibExamples.CallMomentBound
