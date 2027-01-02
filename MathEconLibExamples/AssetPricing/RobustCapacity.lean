/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.CallMomentBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Robust capacity for a mean and raw second moment

Invert Lo's sharp stop-loss envelope from CallMomentBound. Capacity and demand are
nonnegative quantities in the same units, while the tolerance is mean unmet quantity.
Only two moments of a finite law are known. This is neither a shortage-probability
guarantee nor a dynamic network, storage, tariff, or physical engineering model.
The native finite law and the forward two-atom attainment are reused without change.
-/

@[expose] public section

noncomputable section

open MathEconLib.Probability

namespace MathEconLibExamples.CallMomentBound

variable {Ω : Type*} [Fintype Ω]

/-- Minimal nonnegative capacity for a strictly positive tolerance below the mean.
The formula is used only with the hypotheses of the sharp capacity theorem. -/
def capacity (m q ε : ℝ) : ℝ :=
  if m / 2 ≤ ε then q * (m - ε) / m ^ 2
  else m - ε + (q - m ^ 2) / (4 * ε)

/-- More available capacity never increases unmet demand. -/
theorem payoff_antitone (x : ℝ) {a b : ℝ} (h : a ≤ b) :
    payoff b x ≤ payoff a x := by
  unfold payoff
  exact max_le_max (sub_le_sub_left h x) le_rfl

/-- Lowering capacity strictly increases expected shortfall when the larger capacity
already has positive expected shortfall, with no full-support requirement. -/
theorem expect_strict_of_positive (μ : FinDist Ω) (X : Ω → ℝ) {a b : ℝ}
    (h : a < b) (hp : 0 < μ.expect (fun ω ↦ payoff b (X ω))) :
    μ.expect (fun ω ↦ payoff b (X ω)) < μ.expect (fun ω ↦ payoff a (X ω)) := by
  classical
  simp only [FinDist.expect_eq_sum, smul_eq_mul] at hp ⊢
  obtain ⟨ω, _, hω⟩ : ∃ ω ∈ Finset.univ, 0 < μ.pmf ω * payoff b (X ω) := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos hn)) hp
  have hμ : 0 < μ.pmf ω := by
    rcases (μ.nonneg ω).eq_or_lt with hz | hh
    · rw [← hz, zero_mul] at hω
      exact (lt_irrefl 0 hω).elim
    · exact hh
  have hv : 0 < payoff b (X ω) := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hμ.le hn)) hω
  have hx : b < X ω := by
    unfold payoff at hv
    have hh := lt_max_iff.mp hv
    rcases hh with hh | hh
    · linarith only [hh]
    · exact (lt_irrefl 0 hh).elim
  refine Finset.sum_lt_sum (fun v _ ↦ mul_le_mul_of_nonneg_left
    (payoff_antitone (X v) h.le) (μ.nonneg v)) ⟨ω, Finset.mem_univ ω, ?_⟩
  apply mul_lt_mul_of_pos_left _ hμ
  unfold payoff
  rw [max_eq_left (sub_nonneg.mpr hx.le),
    max_eq_left (sub_nonneg.mpr (h.trans hx).le)]
  linarith only [h]

/-- A capacity equal to the mean tolerates zero shortfall for deterministic demand;
the statement holds on the support of every law with the same degenerate moments. -/
theorem deterministic_safe (μ : FinDist Ω) (X : Ω → ℝ) (m K : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = m ^ 2)
    (hK : m ≤ K) : μ.expect (fun ω ↦ payoff K (X ω)) ≤ 0 := by
  have hzero := zero_radius μ X m (m ^ 2) m hm hq (by ring)
  exact (μ.expect_mono _ _ (fun ω ↦ payoff_antitone (X ω) hK)).trans hzero.le

/-- The high-tolerance capacity has an exact attaining law and an upper bound for every
law with the supplied moments. -/
theorem high_capacity_exact (μ : FinDist Ω) (X : Ω → ℝ) (m q ε : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hm0 : 0 < m) (hq0 : m ^ 2 ≤ q) (hl : m / 2 ≤ ε) (hu : ε < m)
    (hX : ∀ ω, 0 ≤ X ω) :
    let K := q * (m - ε) / m ^ 2
    0 ≤ K ∧ μ.expect (fun ω ↦ payoff K (X ω)) ≤ ε ∧
      ∃ ν : FinDist Bool, ∃ Y : Bool → ℝ, (∀ ω, 0 ≤ Y ω) ∧
        ν.expect Y = m ∧ ν.expect (fun ω ↦ Y ω ^ 2) = q ∧
        ν.expect (fun ω ↦ payoff K (Y ω)) = ε := by
  intro K
  have hqpos : 0 < q := lt_of_lt_of_le (sq_pos_of_pos hm0) hq0
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hqpos.le (sub_pos.mpr hu).le) (sq_nonneg _)
  have hKm : K * m ^ 2 = q * (m - ε) :=
    (div_mul_cancel₀ _ (pow_ne_zero _ hm0.ne'))
  have hbranch : 2 * K * m ≤ q := by
    apply le_of_mul_le_mul_right _ hm0
    nlinarith only [hKm, mul_nonneg hqpos.le (show 0 ≤ 2 * ε - m by linarith)]
  have hval : m - K * m ^ 2 / q = ε := by
    rw [hKm, mul_div_cancel_left₀ _ hqpos.ne']
    ring
  have h := high_branch μ X m q K hm hq hm0 hq0 hK hbranch hX
  rw [hval] at h
  exact ⟨hK, h⟩

/-- The low-tolerance capacity uses an explicit positive radius rather than division
by a potentially zero square root. -/
theorem low_capacity_exact (μ : FinDist Ω) (X : Ω → ℝ) (m q ε : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hm0 : 0 < m) (hq0 : m ^ 2 ≤ q) (hε : 0 < ε) (hl : ε < m / 2) :
    let K := m - ε + (q - m ^ 2) / (4 * ε)
    0 ≤ K ∧ μ.expect (fun ω ↦ payoff K (X ω)) ≤ ε ∧
      ∃ ν : FinDist Bool, ∃ Y : Bool → ℝ, (∀ ω, 0 ≤ Y ω) ∧
        ν.expect Y = m ∧ ν.expect (fun ω ↦ Y ω ^ 2) = q ∧
        ν.expect (fun ω ↦ payoff K (Y ω)) = ε := by
  intro K
  let v := (q - m ^ 2) / (4 * ε)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hq0) (by positivity)
  have hKv : K = m - ε + v := rfl
  have hK : 0 ≤ K := by linarith only [hKv, hv, hm0, hl]
  let r := ε + v
  have hr : 0 < r := add_pos_of_pos_of_nonneg hε hv
  have hrK : r ≤ K := by dsimp [r]; linarith only [hKv, hl]
  have hvm : v * (4 * ε) = q - m ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hr2 : r ^ 2 = q - 2 * K * m + K ^ 2 := by
    dsimp [r]
    rw [hKv]
    nlinarith only [hvm]
  have hval : (m - K + r) / 2 = ε := by
    dsimp [r]
    rw [hKv]
    ring
  have h := symmetric_upper μ X m q K r hm hq hr hr2
  have ha := symmetric_attains m q K r hq0 hr hrK hr2
  rw [hval] at h ha
  exact ⟨hK, h, ha⟩

/-- Sufficient capacity for every finite law, plus the sharp nonnegative attaining law. -/
theorem capacity_exact (μ : FinDist Ω) (X : Ω → ℝ) (m q ε : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hm0 : 0 < m) (hq0 : m ^ 2 ≤ q) (he : 0 < ε) (hu : ε < m)
    (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ capacity m q ε ∧ μ.expect (fun ω ↦ payoff (capacity m q ε) (X ω)) ≤ ε ∧
      ∃ ν : FinDist Bool, ∃ Y : Bool → ℝ, (∀ ω, 0 ≤ Y ω) ∧
        ν.expect Y = m ∧ ν.expect (fun ω ↦ Y ω ^ 2) = q ∧
        ν.expect (fun ω ↦ payoff (capacity m q ε) (Y ω)) = ε := by
  by_cases hl : m / 2 ≤ ε
  · simpa only [capacity, hl, ite_true] using
      high_capacity_exact μ X m q ε hm hq hm0 hq0 hl hu hX
  · simpa only [capacity, hl, ite_false] using
      low_capacity_exact μ X m q ε hm hq hm0 hq0 he (lt_of_not_ge hl)

/-- Any capacity at or above the sharp threshold is sufficient on arbitrary finite types. -/
theorem capacity_sufficient (μ : FinDist Ω) (X : Ω → ℝ) (m q ε K : ℝ)
    (hm : μ.expect X = m) (hq : μ.expect (fun ω ↦ X ω ^ 2) = q)
    (hm0 : 0 < m) (hq0 : m ^ 2 ≤ q) (he : 0 < ε) (hu : ε < m)
    (hX : ∀ ω, 0 ≤ X ω) (hK : capacity m q ε ≤ K) :
    μ.expect (fun ω ↦ payoff K (X ω)) ≤ ε :=
  (μ.expect_mono _ _ (fun ω ↦ payoff_antitone (X ω) hK)).trans
    (capacity_exact μ X m q ε hm hq hm0 hq0 he hu hX).2.1

/-- It suffices to test all two-state laws: the attaining law at the threshold strictly
violates every lower capacity. -/
theorem capacity_iff_two_state (m q ε K : ℝ)
    (hm : 0 < m) (hq : m ^ 2 ≤ q) (he : 0 < ε) (hu : ε < m) :
    (∀ (μ : FinDist Bool) (X : Bool → ℝ), (∀ ω, 0 ≤ X ω) →
      μ.expect X = m → μ.expect (fun ω ↦ X ω ^ 2) = q →
      μ.expect (fun ω ↦ payoff K (X ω)) ≤ ε) ↔ capacity m q ε ≤ K := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨μ, X, hX, hM, hQ, _⟩ :=
      support_attains m q 0 hm hq le_rfl (by nlinarith only [hq, sq_nonneg m])
    obtain ⟨ν, Y, hY, hN, hR, hE⟩ :=
      (capacity_exact μ X m q ε hM hQ hm hq he hu hX).2.2
    have hp : 0 < ν.expect (fun ω ↦ payoff (capacity m q ε) (Y ω)) := by
      rw [hE]
      exact he
    have hstrict := expect_strict_of_positive ν Y hlt hp
    rw [hE] at hstrict
    exact (not_lt_of_ge (h ν Y hY hN hR)) hstrict
  · intro h μ X hX hM hQ
    exact capacity_sufficient μ X m q ε K hM hQ hm hq he hu hX h

/-- The threshold is equivalent to robustness over every finite law (at universe zero);
the preceding sufficiency theorem also works on arbitrary finite type universes. -/
theorem capacity_iff_all_finite (m q ε K : ℝ)
    (hm : 0 < m) (hq : m ^ 2 ≤ q) (he : 0 < ε) (hu : ε < m) :
    (∀ (T : Type) [Fintype T], ∀ (μ : FinDist T) (X : T → ℝ), (∀ ω, 0 ≤ X ω) →
      μ.expect X = m → μ.expect (fun ω ↦ X ω ^ 2) = q →
      μ.expect (fun ω ↦ payoff K (X ω)) ≤ ε) ↔ capacity m q ε ≤ K := by
  constructor
  · intro h
    exact (capacity_iff_two_state m q ε K hm hq he hu).1
      (fun μ X hX hM hQ ↦ h Bool μ X hX hM hQ)
  · intro h T _ μ X hX hM hQ
    exact capacity_sufficient μ X m q ε K hM hQ hm hq he hu hX h

/-- Any nonnegative capacity meets a tolerance at least as large as the mean. -/
theorem full_tolerance (μ : FinDist Ω) (X : Ω → ℝ) (m ε K : ℝ)
    (hm : μ.expect X = m) (hX : ∀ ω, 0 ≤ X ω) (he : m ≤ ε) (hK : 0 ≤ K) :
    μ.expect (fun ω ↦ payoff K (X ω)) ≤ ε := by
  have h := μ.expect_mono (fun ω ↦ payoff K (X ω)) X fun ω ↦ by
    unfold payoff
    exact max_le (sub_le_self _ hK) (hX ω)
  rw [hm] at h
  exact h.trans he

/-- At zero tolerance the deterministic case has the exact threshold m. -/
theorem deterministic_iff_two_state (m K : ℝ) (hm : 0 ≤ m) :
    (∀ (μ : FinDist Bool) (X : Bool → ℝ), (∀ ω, 0 ≤ X ω) →
      μ.expect X = m → μ.expect (fun ω ↦ X ω ^ 2) = m ^ 2 →
      μ.expect (fun ω ↦ payoff K (X ω)) ≤ 0) ↔ m ≤ K := by
  constructor
  · intro h
    have hh := h (FinDist.pure true) (fun _ ↦ m) (fun _ ↦ hm)
      (FinDist.expect_pure _ _) (FinDist.expect_pure _ _)
    rw [FinDist.expect_pure, payoff] at hh
    linarith only [(le_max_left (m - K) 0).trans hh]
  · intro h μ X _ hM hQ
    exact deterministic_safe μ X m K hM hQ h

/-- Positive variance excludes every finite nonnegative capacity at zero tolerance. -/
theorem positive_variance_no_zero_tolerance (m q K : ℝ)
    (hm : 0 < m) (hv : m ^ 2 < q) (hK : 0 ≤ K) :
    ∃ μ : FinDist Bool, ∃ X : Bool → ℝ, (∀ ω, 0 ≤ X ω) ∧
      μ.expect X = m ∧ μ.expect (fun ω ↦ X ω ^ 2) = q ∧
      0 < μ.expect (fun ω ↦ payoff K (X ω)) := by
  by_cases hc : 2 * K * m ≤ q
  · obtain ⟨μ, X, hX, hM, hQ, hE⟩ := support_attains m q K hm hv.le hK hc
    refine ⟨μ, X, hX, hM, hQ, ?_⟩
    rw [hE]
    have hq : 0 < q := lt_of_lt_of_le (sq_pos_of_pos hm) hv.le
    have hprod : K * m ^ 2 < m * q := by
      nlinarith only [mul_le_mul_of_nonneg_right hc hm.le, mul_pos hm hq]
    exact sub_pos.mpr ((div_lt_iff₀ hq).2 hprod)
  · let r := Real.sqrt (q - 2 * K * m + K ^ 2)
    have hh : 0 < q - 2 * K * m + K ^ 2 := by nlinarith only [hv, sq_nonneg (m - K)]
    have hr : 0 < r := Real.sqrt_pos.mpr hh
    have hr2 : r ^ 2 = q - 2 * K * m + K ^ 2 := Real.sq_sqrt hh.le
    have hrK : r ≤ K := le_of_sq_le_sq (by linarith only [hr2, lt_of_not_ge hc]) hK
    obtain ⟨μ, X, hX, hM, hQ, hE⟩ := symmetric_attains m q K r hv.le hr hrK hr2
    refine ⟨μ, X, hX, hM, hQ, ?_⟩
    rw [hE]
    have hs : (K - m) ^ 2 < r ^ 2 := by nlinarith only [hv, hr2]
    have ha := (sq_lt_sq).1 hs
    rw [abs_of_pos hr] at ha
    linarith only [lt_of_le_of_lt (le_abs_self (K - m)) ha]

/-- The formulas meet exactly at half the mean. -/
theorem capacity_boundary (m q : ℝ) (hm : 0 < m) :
    q * (m - m / 2) / m ^ 2 = m - m / 2 + (q - m ^ 2) / (4 * (m / 2)) := by
  field_simp [hm.ne']
  ring

/-- Exact capacity in two tolerance regimes and the boundary, with mean two and q five. -/
theorem capacity_controls :
    capacity 2 5 (1 / 2) = 2 ∧ capacity 2 5 (3 / 2) = 5 / 8 ∧
      capacity 2 5 1 = 5 / 4 := by
  norm_num [capacity]

end MathEconLibExamples.CallMomentBound
