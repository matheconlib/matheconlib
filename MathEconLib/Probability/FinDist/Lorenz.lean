/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Lorenz curves of finite distributions

Let `d : FinDist α` and `f : α → ℝ`. A *partial weight* of total mass `p` is a vector `w` with
`0 ≤ w ≤ d.pmf` and `∑ a, w a = p`: it keeps a fraction `w a / d a` of each outcome, so it can
split an atom at a cutoff and share the mass among tied outcomes. The *bottom mass*
`d.bottomMass f p` is the least `∑ a, w a * f a` over partial weights of mass `p`: the part of the
total of `f` carried by the lowest `p` of the probability mass. The *Lorenz curve* divides it by
the mean, `d.lorenz f p = d.bottomMass f p / d.expect f`, and `1 - d.lorenz f p` is the share of
the total held by the top `1 - p` of the mass.

The infimum is attained, since the partial weights form a compact set. The bottom mass vanishes at
`0`, equals the mean at `1`, lies below `p` times the mean, and is convex in `p`; for `f ≥ 0` it is
also monotone. The quantile bounds turn a few reported quantiles into upper bounds on the bottom
mass, and so into lower bounds on top shares: if at least `p` of the mass has `f ≤ q`, the bottom
`p` carries at most `p * q`, and the bound stacks over increasing levels. The stacked bound is
attained when the outcomes below each cutoff carry exactly the reported mass
(`bottomMass_probEvent_eq`).

## Main definitions

* `FinDist.partialWeights`: Vectors `0 ≤ w ≤ d.pmf` of total mass `p`.
* `FinDist.bottomMass`: Least `f`-mass carried by a partial weight of total mass `p`.
* `FinDist.lorenz`: The Lorenz curve, `d.bottomMass f p / d.expect f`.

## Main statements

* `FinDist.exists_mem_partialWeights_bottomMass_eq`: The bottom mass is attained.
* `FinDist.bottomMass_zero`, `FinDist.bottomMass_one`: The endpoint values `0` and the mean.
* `FinDist.convexOn_bottomMass`, `FinDist.convexOn_lorenz`: Convexity on `[0, 1]`.
* `FinDist.monotoneOn_bottomMass`, `FinDist.monotoneOn_lorenz`: Monotonicity for `f ≥ 0`.
* `FinDist.lorenz_le_self`: The Lorenz curve lies below the diagonal.
* `FinDist.bottomMass_le_of_quantile`: A quantile bounds the bottom mass, `B(p) ≤ p * q`.
* `FinDist.bottomMass_le_add`: The stacked bound `B(p₂) ≤ B(p₁) + (p₂ - p₁) * q₂`.
* `FinDist.bottomMass_le_sum_of_quantiles`: The stacked bound over `n` levels.
* `FinDist.one_sub_sum_div_le_one_sub_lorenz`: The resulting lower bound on a top share.
* `FinDist.bottomMass_probEvent_eq`: The bottom mass of a lower set of outcomes, which makes the
  stacked bound sharp.

## Implementation notes

The definition uses fractional weights inside `FinDist`, rather than the quantile function and
`∫₀ᵖ F⁻¹`; the two agree on finite distributions, and the first needs no measure theory. The
bottom mass is a real infimum `⨅`, and the lemmas show that it is attained for `p ∈ [0, 1]`, where
partial weights exist. Outside `[0, 1]` the index type is empty and the value is junk (`0`).

## Tags

Lorenz curve, inequality, concentration, top share, quantile, finite distribution
-/

@[expose] public section

open BigOperators

namespace MathEconLib.Probability.FinDist

variable {α : Type*} [Fintype α] (d : FinDist α) (f : α → ℝ)

/-- Partial weights of `d` with total mass `p`: vectors `w` with `0 ≤ w a ≤ d a` for every
outcome and `∑ a, w a = p`. -/
def partialWeights (p : ℝ) : Set (α → ℝ) :=
  {w | (∀ a, 0 ≤ w a) ∧ (∀ a, w a ≤ d.pmf a) ∧ ∑ a, w a = p}

/-- The bottom mass: the least `f`-mass `∑ a, w a * f a` carried by a partial weight of `d` with
total mass `p`. Fractional weights split atoms and ties at the cutoff. -/
noncomputable def bottomMass (p : ℝ) : ℝ :=
  ⨅ w : d.partialWeights p, ∑ a, (w : α → ℝ) a * f a

/-- The Lorenz curve: the bottom mass at level `p` divided by the mean of `f`. -/
noncomputable def lorenz (p : ℝ) : ℝ :=
  d.bottomMass f p / d.expect f

variable {d f}

/-- Membership in `partialWeights` unfolds to its three conditions. -/
theorem mem_partialWeights {p : ℝ} {w : α → ℝ} :
    w ∈ d.partialWeights p ↔ (∀ a, 0 ≤ w a) ∧ (∀ a, w a ≤ d.pmf a) ∧ ∑ a, w a = p :=
  Iff.rfl

variable (d f)

/-- The weighted sum `w ↦ ∑ a, w a * f a` is continuous. -/
private theorem continuous_sum_mul : Continuous fun w : α → ℝ ↦ ∑ a, w a * f a :=
  continuous_finsetSum _ fun a _ ↦ (continuous_apply a).mul continuous_const

/-- The partial weights of a given mass form a compact set. -/
theorem isCompact_partialWeights (p : ℝ) : IsCompact (d.partialWeights p) := by
  have h : d.partialWeights p = Set.Icc 0 d.pmf ∩ {w | ∑ a, w a = p} := by
    ext w
    simp [partialWeights, Pi.le_def, and_assoc]
  rw [h]
  exact isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun a _ ↦ continuous_apply a) continuous_const)

/-- Scaling `d` by `p ∈ [0, 1]` gives a partial weight of mass `p`. -/
theorem mul_pmf_mem_partialWeights {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (fun a ↦ p * d.pmf a) ∈ d.partialWeights p := by
  refine ⟨fun a ↦ mul_nonneg hp.1 (d.nonneg a), fun a ↦ mul_le_of_le_one_left (d.nonneg a) hp.2,
    ?_⟩
  change ∑ a, p * d.pmf a = p
  rw [← Finset.mul_sum, d.sum_one, mul_one]

/-- Partial weights of every mass `p ∈ [0, 1]` exist. -/
theorem partialWeights_nonempty {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (d.partialWeights p).Nonempty :=
  ⟨_, d.mul_pmf_mem_partialWeights hp⟩

/-- The `f`-masses of the partial weights of a given mass are bounded below. -/
theorem bddBelow_range_sum_mul (p : ℝ) :
    BddBelow (Set.range fun w : d.partialWeights p ↦ ∑ a, (w : α → ℝ) a * f a) := by
  refine ((d.isCompact_partialWeights p).image (continuous_sum_mul f)).bddBelow.mono ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨w, w.2, rfl⟩

/-- The bottom mass is at most the `f`-mass of any partial weight of the same mass. -/
theorem bottomMass_le {p : ℝ} {w : α → ℝ} (hw : w ∈ d.partialWeights p) :
    d.bottomMass f p ≤ ∑ a, w a * f a := by
  unfold bottomMass
  exact ciInf_le (d.bddBelow_range_sum_mul f p) ⟨w, hw⟩

/-- **Attainment.** For `p ∈ [0, 1]` some partial weight of mass `p` carries exactly the bottom
mass. -/
theorem exists_mem_partialWeights_bottomMass_eq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w ∈ d.partialWeights p, d.bottomMass f p = ∑ a, w a * f a := by
  obtain ⟨w, hw, hmin⟩ := (d.isCompact_partialWeights p).exists_isMinOn
    (d.partialWeights_nonempty hp) (continuous_sum_mul f).continuousOn
  refine ⟨w, hw, le_antisymm (d.bottomMass_le f hw) ?_⟩
  have : Nonempty (d.partialWeights p) := ⟨⟨w, hw⟩⟩
  unfold bottomMass
  exact le_ciInf fun v ↦ isMinOn_iff.1 hmin v v.2

/-- For a nonnegative function the bottom mass is nonnegative. -/
theorem bottomMass_nonneg (hf : ∀ a, 0 ≤ f a) (p : ℝ) : 0 ≤ d.bottomMass f p := by
  unfold bottomMass
  exact Real.iInf_nonneg fun w ↦
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ((mem_partialWeights.1 w.2).1 a) (hf a)

/-- The bottom `0` of the mass carries nothing. -/
@[simp] theorem bottomMass_zero : d.bottomMass f 0 = 0 := by
  obtain ⟨w, ⟨hw0, -, hws⟩, hB⟩ :=
    d.exists_mem_partialWeights_bottomMass_eq f ⟨le_rfl, zero_le_one⟩
  have hw : ∀ a, w a = 0 := fun a ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hw0 b).1 hws a (Finset.mem_univ a)
  simp [hB, hw]

/-- The whole mass carries the mean. -/
theorem bottomMass_one : d.bottomMass f 1 = d.expect f := by
  obtain ⟨w, ⟨-, hwd, hws⟩, hB⟩ :=
    d.exists_mem_partialWeights_bottomMass_eq f ⟨zero_le_one, le_rfl⟩
  have hsub : ∑ a, (d.pmf a - w a) = 0 := by
    rw [Finset.sum_sub_distrib, d.sum_one, hws, sub_self]
  have hw : ∀ a, w a = d.pmf a := fun a ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sub_nonneg.2 (hwd b)).1 hsub a
      (Finset.mem_univ a)
    linarith
  rw [hB, expect_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hw a, smul_eq_mul]

/-- The bottom `p` of the mass carries at most `p` times the mean. -/
theorem bottomMass_le_mul_expect {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    d.bottomMass f p ≤ p * d.expect f := by
  calc d.bottomMass f p ≤ ∑ a, p * d.pmf a * f a :=
        d.bottomMass_le f (d.mul_pmf_mem_partialWeights hp)
    _ = p * d.expect f := by
        rw [expect_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, mul_assoc]

/-- **Convexity.** The bottom mass is convex on `[0, 1]`: mixing optimal partial weights at two
levels gives a partial weight at the mixed level. -/
theorem convexOn_bottomMass : ConvexOn ℝ (Set.Icc 0 1) (d.bottomMass f) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst ↦ ?_⟩
  obtain ⟨u, ⟨hu0, hud, hus⟩, hBu⟩ := d.exists_mem_partialWeights_bottomMass_eq f hx
  obtain ⟨v, ⟨hv0, hvd, hvs⟩, hBv⟩ := d.exists_mem_partialWeights_bottomMass_eq f hy
  have hmem : (fun a ↦ s * u a + t * v a) ∈ d.partialWeights (s • x + t • y) := by
    refine ⟨fun a ↦ add_nonneg (mul_nonneg hs (hu0 a)) (mul_nonneg ht (hv0 a)), fun a ↦ ?_, ?_⟩
    · change s * u a + t * v a ≤ d.pmf a
      calc s * u a + t * v a ≤ s * d.pmf a + t * d.pmf a :=
            add_le_add (mul_le_mul_of_nonneg_left (hud a) hs)
              (mul_le_mul_of_nonneg_left (hvd a) ht)
        _ = d.pmf a := by rw [← add_mul, hst, one_mul]
    · change ∑ a, (s * u a + t * v a) = s • x + t • y
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hus, hvs, smul_eq_mul,
        smul_eq_mul]
  calc d.bottomMass f (s • x + t • y) ≤ ∑ a, (s * u a + t * v a) * f a :=
        d.bottomMass_le f hmem
    _ = s • d.bottomMass f x + t • d.bottomMass f y := by
        rw [hBu, hBv, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Monotonicity.** For a nonnegative function the bottom mass is monotone on `[0, 1]`. -/
theorem monotoneOn_bottomMass (hf : ∀ a, 0 ≤ f a) :
    MonotoneOn (d.bottomMass f) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  obtain ⟨w, ⟨hw0, hwd, hws⟩, hBw⟩ := d.exists_mem_partialWeights_bottomMass_eq f hq
  rcases hq.1.eq_or_lt with hq0 | hqpos
  · have hpq' : p = q := le_antisymm hpq (by linarith [hp.1])
    exact (congrArg (d.bottomMass f) hpq').le
  · have hr0 : 0 ≤ p / q := div_nonneg hp.1 hqpos.le
    have hr1 : p / q ≤ 1 := (div_le_one hqpos).2 hpq
    have hv : (fun a ↦ p / q * w a) ∈ d.partialWeights p := by
      refine ⟨fun a ↦ mul_nonneg hr0 (hw0 a),
        fun a ↦ (mul_le_of_le_one_left (hw0 a) hr1).trans (hwd a), ?_⟩
      change ∑ a, p / q * w a = p
      rw [← Finset.mul_sum, hws, div_mul_cancel₀ p hqpos.ne']
    have hsum : 0 ≤ ∑ a, w a * f a := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (hf a)
    calc d.bottomMass f p ≤ ∑ a, p / q * w a * f a := d.bottomMass_le f hv
      _ = p / q * ∑ a, w a * f a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
      _ ≤ ∑ a, w a * f a := mul_le_of_le_one_left hsum hr1
      _ = d.bottomMass f q := hBw.symm

/-- Event mass is at most one. -/
theorem probEvent_le_one (e : Set α) [DecidablePred (· ∈ e)] : d.probEvent e ≤ 1 := by
  rw [probEvent_eq_sum_ite, ← d.sum_one]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact d.nonneg a

/-- **Stacked quantile bound.** If at least `p₂` of the mass has `f ≤ q₂`, raising the level from
`p₁` to `p₂` adds at most `(p₂ - p₁) * q₂` to the bottom mass. The added mass is taken from the
outcomes with `f ≤ q₂` that the optimal partial weight at `p₁` leaves unused. -/
theorem bottomMass_le_add {p₁ p₂ q₂ : ℝ} (hp₁ : 0 ≤ p₁) (h₁₂ : p₁ ≤ p₂)
    (hq : p₂ ≤ d.probEvent {a | f a ≤ q₂}) :
    d.bottomMass f p₂ ≤ d.bottomMass f p₁ + (p₂ - p₁) * q₂ := by
  have hP1 := d.probEvent_le_one {a | f a ≤ q₂}
  obtain ⟨u, ⟨hu0, hud, hus⟩, hBu⟩ :=
    d.exists_mem_partialWeights_bottomMass_eq f ⟨hp₁, by linarith⟩
  -- The mass left unused by `u` among the outcomes with `f ≤ q₂`.
  obtain ⟨g, hg⟩ : ∃ g : α → ℝ,
      g = fun a ↦ if a ∈ ({a | f a ≤ q₂} : Set α) then d.pmf a - u a else 0 := ⟨_, rfl⟩
  have hg0 : ∀ a, 0 ≤ g a := fun a ↦ by
    simp only [hg]
    split_ifs
    · exact sub_nonneg.2 (hud a)
    · exact le_rfl
  have hgd : ∀ a, g a ≤ d.pmf a - u a := fun a ↦ by
    simp only [hg]
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.2 (hud a)
  have hgf : ∀ a, g a * f a ≤ g a * q₂ := fun a ↦ by
    simp only [hg]
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 (hud a))
    · simp
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ a, g a := ⟨_, rfl⟩
  have hRge : p₂ - p₁ ≤ R := by
    have h1 : R = d.probEvent {a | f a ≤ q₂} -
        ∑ a, (if a ∈ ({a | f a ≤ q₂} : Set α) then u a else 0) := by
      rw [hR, probEvent_eq_sum_ite, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [hg]
      split_ifs
      · rfl
      · simp
    have h2 : ∑ a, (if a ∈ ({a | f a ≤ q₂} : Set α) then u a else 0) ≤ ∑ a, u a :=
      Finset.sum_le_sum fun a _ ↦ by
        split_ifs
        · exact le_rfl
        · exact hu0 a
    linarith
  have hRnn : 0 ≤ R := by
    rw [hR]
    exact Finset.sum_nonneg fun a _ ↦ hg0 a
  rcases hRnn.eq_or_lt with hR0 | hRpos
  · have h : p₂ = p₁ := le_antisymm (by linarith) h₁₂
    rw [h]
    simp
  · obtain ⟨c, hc⟩ : ∃ c, c = (p₂ - p₁) / R := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := by
      rw [hc]
      exact div_nonneg (by linarith) hRpos.le
    have hcR : c * R = p₂ - p₁ := by rw [hc]; exact div_mul_cancel₀ _ hRpos.ne'
    have hv : (fun a ↦ u a + c * g a) ∈ d.partialWeights p₂ := by
      refine ⟨fun a ↦ add_nonneg (hu0 a) (mul_nonneg hc0 (hg0 a)), fun a ↦ ?_, ?_⟩
      · change u a + c * g a ≤ d.pmf a
        have hc1 : c ≤ 1 := by
          rw [hc]
          exact (div_le_one hRpos).2 hRge
        have := mul_le_of_le_one_left (hg0 a) hc1
        linarith [hgd a]
      · change ∑ a, (u a + c * g a) = p₂
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hR, hus, hcR]
        ring
    have hgsum : ∑ a, g a * f a ≤ R * q₂ := by
      rw [hR, Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ ↦ hgf a
    have hvsum : ∑ a, (u a + c * g a) * f a = ∑ a, u a * f a + c * ∑ a, g a * f a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have hcg := mul_le_mul_of_nonneg_left hgsum hc0
    have hcq : c * (R * q₂) = (p₂ - p₁) * q₂ := by rw [← hcR]; ring
    calc d.bottomMass f p₂ ≤ ∑ a, (u a + c * g a) * f a := d.bottomMass_le f hv
      _ ≤ d.bottomMass f p₁ + (p₂ - p₁) * q₂ := by
          rw [hvsum, hBu]
          linarith

/-- **Quantile bound.** If at least `p` of the mass has `f ≤ q`, the bottom `p` of the mass carries
at most `p * q`. -/
theorem bottomMass_le_of_quantile {p q : ℝ} (hp : 0 ≤ p)
    (hq : p ≤ d.probEvent {a | f a ≤ q}) : d.bottomMass f p ≤ p * q := by
  simpa using d.bottomMass_le_add f le_rfl hp hq

/-- **Stacked bound over `n` levels.** For levels `0 = p 0 ≤ p 1 ≤ ⋯ ≤ p n` such that at least
`p (i + 1)` of the mass has `f ≤ q i`, the bottom `p n` of the mass carries at most
`∑ i < n, (p (i + 1) - p i) * q i`. -/
theorem bottomMass_le_sum_of_quantiles {p q : ℕ → ℝ} (h0 : p 0 = 0) (n : ℕ)
    (hp : ∀ i < n, p i ≤ p (i + 1))
    (hq : ∀ i < n, p (i + 1) ≤ d.probEvent {a | f a ≤ q i}) :
    d.bottomMass f (p n) ≤ ∑ i ∈ Finset.range n, (p (i + 1) - p i) * q i := by
  have hnn : ∀ m ≤ n, 0 ≤ p m := by
    intro m hm
    induction m with
    | zero => exact h0.ge
    | succ m ihm => exact (ihm (by omega)).trans (hp m (by omega))
  have key : ∀ m ≤ n,
      d.bottomMass f (p m) ≤ ∑ i ∈ Finset.range m, (p (i + 1) - p i) * q i := by
    intro m hm
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := d.bottomMass_le_add f (hnn m (by omega)) (hp m (by omega)) (hq m (by omega))
      linarith [ih (by omega)]
  exact key n le_rfl

/-- **Sharpness.** If `f ≤ t` on an event `s` and `t ≤ f` off it, the bottom `d.probEvent s` of
the mass is exactly `s`: its bottom mass is `∑ a ∈ s, d a * f a`. In particular, when the outcomes
below each reported cutoff carry exactly the reported mass, the stacked bound is attained. -/
theorem bottomMass_probEvent_eq {s : Set α} [DecidablePred (· ∈ s)] {t : ℝ}
    (hs : ∀ a ∈ s, f a ≤ t) (hsc : ∀ a ∉ s, t ≤ f a) :
    d.bottomMass f (d.probEvent s) = ∑ a, if a ∈ s then d a * f a else 0 := by
  obtain ⟨w₀, hw₀def⟩ : ∃ w₀ : α → ℝ, w₀ = fun a ↦ if a ∈ s then d a else 0 := ⟨_, rfl⟩
  have hw₀ : w₀ ∈ d.partialWeights (d.probEvent s) := by
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, ?_⟩
    · simp only [hw₀def]
      split_ifs
      · exact d.nonneg a
      · exact le_rfl
    · simp only [hw₀def]
      split_ifs
      · exact le_rfl
      · exact d.nonneg a
    · simp only [hw₀def]
      rw [probEvent_eq_sum_ite]
  have hval : ∑ a, w₀ a * f a = ∑ a, if a ∈ s then d a * f a else 0 := by
    simp only [hw₀def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rfl
    · simp
  have : Nonempty (d.partialWeights (d.probEvent s)) := ⟨⟨w₀, hw₀⟩⟩
  refine le_antisymm ((d.bottomMass_le f hw₀).trans hval.le) (le_ciInf fun w ↦ ?_)
  obtain ⟨hw0, hwd, hws⟩ := mem_partialWeights.1 w.2
  have key : ∀ a, (if a ∈ s then d a * f a else 0) + t * (w : α → ℝ) a ≤
      (w : α → ℝ) a * f a + t * (if a ∈ s then d a else 0) := by
    intro a
    split_ifs with h
    · have hwa : (w : α → ℝ) a ≤ d a := hwd a
      have := mul_le_mul_of_nonneg_left (hs a h) (sub_nonneg.2 hwa)
      nlinarith
    · have := mul_le_mul_of_nonneg_left (hsc a h) (hw0 a)
      nlinarith
  have h1 : ∑ a, t * (w : α → ℝ) a = t * d.probEvent s := by rw [← Finset.mul_sum, hws]
  have h2 : ∑ a, t * (if a ∈ s then d a else 0) = t * d.probEvent s := by
    rw [← Finset.mul_sum, probEvent_eq_sum_ite]
  have h3 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ key a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2] at h3
  linarith

/-! ### The Lorenz curve -/

/-- The Lorenz curve starts at `0`. -/
theorem lorenz_zero : d.lorenz f 0 = 0 := by
  simp [lorenz]

/-- The Lorenz curve ends at `1` when the mean is nonzero. -/
theorem lorenz_one (hμ : d.expect f ≠ 0) : d.lorenz f 1 = 1 := by
  rw [lorenz, bottomMass_one, div_self hμ]

/-- For a positive mean, the Lorenz curve lies below the diagonal. -/
theorem lorenz_le_self (hμ : 0 < d.expect f) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    d.lorenz f p ≤ p := by
  rw [lorenz, div_le_iff₀ hμ]
  exact d.bottomMass_le_mul_expect f hp

/-- For a nonnegative function, the Lorenz curve is nonnegative. -/
theorem lorenz_nonneg (hf : ∀ a, 0 ≤ f a) (p : ℝ) : 0 ≤ d.lorenz f p :=
  div_nonneg (d.bottomMass_nonneg f hf p) (d.expect_nonneg f hf)

/-- For a nonnegative function, the Lorenz curve is monotone on `[0, 1]`. -/
theorem monotoneOn_lorenz (hf : ∀ a, 0 ≤ f a) : MonotoneOn (d.lorenz f) (Set.Icc 0 1) :=
  fun _ hp _ hq hpq ↦
    div_le_div_of_nonneg_right (d.monotoneOn_bottomMass f hf hp hq hpq) (d.expect_nonneg f hf)

/-- For a nonnegative function, the Lorenz curve is convex on `[0, 1]`. -/
theorem convexOn_lorenz (hf : ∀ a, 0 ≤ f a) : ConvexOn ℝ (Set.Icc 0 1) (d.lorenz f) := by
  refine ((d.convexOn_bottomMass f).smul (inv_nonneg.2 (d.expect_nonneg f hf))).congr
    fun p _ ↦ ?_
  simp only [lorenz, smul_eq_mul, div_eq_inv_mul]

/-- **Top-share bound.** For a positive mean, levels `0 = p 0 ≤ ⋯ ≤ p n` and quantiles `q i`
with at least `p (i + 1)` of the mass at `f ≤ q i`, the top `1 - p n` of the mass holds at least
`1 - (∑ i < n, (p (i + 1) - p i) * q i) / μ` of the total. -/
theorem one_sub_sum_div_le_one_sub_lorenz (hμ : 0 < d.expect f) {p q : ℕ → ℝ} (h0 : p 0 = 0)
    (n : ℕ) (hp : ∀ i < n, p i ≤ p (i + 1))
    (hq : ∀ i < n, p (i + 1) ≤ d.probEvent {a | f a ≤ q i}) :
    1 - (∑ i ∈ Finset.range n, (p (i + 1) - p i) * q i) / d.expect f ≤ 1 - d.lorenz f (p n) :=
  sub_le_sub_left (div_le_div_of_nonneg_right
    (d.bottomMass_le_sum_of_quantiles f h0 n hp hq) hμ.le) 1

end MathEconLib.Probability.FinDist
