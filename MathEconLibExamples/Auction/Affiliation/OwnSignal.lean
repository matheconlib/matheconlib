/-
Copyright (c) 2026 Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ruiz Chen
-/
module

public import MathEconLib.Auction.Affiliation.CondExpGeneral

/-!
# Own-signal slice averages for non-product affiliated weights

Three signals on the unit cube with weights `lowWeights`: the uniform weight on `[0,1]³`
restricted to `{z | z 2 ≤ z 0}`. The weights are affiliated and do not factor into
per-coordinate functions. The payoff `payoff z = max (z 2) 0` equals the rival coordinate
`z 2` on the cube and does not depend on the observed coordinate `0`.

Integrating out both rival coordinates against Lebesgue measure, at an observed value
`t ∈ [0, 1]` of coordinate `0`:

* the denominator is `condDenom volume lowWeights 0 t = t` (`condDenom_eq`);
* the numerator is `condNumer volume lowWeights payoff 0 t = t ^ 2 / 2` (`condNumer_eq`);
* the slice average is `t / 2` for `0 < t ≤ 1` (`sliceAverage_eq`).

The average moves with `t` although the payoff does not depend on coordinate `0`: the weights
couple the observed coordinate to the rival coordinate `2`. The set of observed values with
positive denominator is `(0, 1]` (`setOf_condDenom_pos`), and
`Affiliated.monotoneOn_condExp` gives monotonicity of the slice average there
(`monotoneOn_sliceAverage`).

All statements are pointwise for these weights and Lebesgue reference measure. The weights
have total mass `1 / 2` and are not normalized. No probability law is constructed, and the
slice average is not identified with a conditional expectation of a law.
-/

@[expose] public section

namespace MathEconLibExamples.Auction.Affiliation.OwnSignal

open MeasureTheory MathEconLib MathEconLib.Auction.Affiliation
open scoped Function

noncomputable section

/-! ## The unit-interval indicator and its cut -/

/-- `boxInd t = 1` on `[0,1]` and `0` off it. -/
def boxInd (t : ℝ) : ℝ := if 0 ≤ t ∧ t ≤ 1 then 1 else 0

/-- `0 ≤ boxInd t`. -/
theorem boxInd_nonneg (t : ℝ) : 0 ≤ boxInd t := by unfold boxInd; split <;> norm_num

/-- `t ∉ Set.Icc 0 1` implies `boxInd t = 0`. -/
theorem boxInd_eq_zero {t : ℝ} (h : t ∉ Set.Icc (0 : ℝ) 1) : boxInd t = 0 := by
  unfold boxInd; split_ifs with h'
  · exact absurd (show t ∈ Set.Icc (0 : ℝ) 1 from h') h
  · rfl

/-- `t ∈ Set.Icc 0 1` implies `boxInd t = 1`. -/
theorem boxInd_eq_one {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : boxInd t = 1 := by
  unfold boxInd; split_ifs with h'
  · rfl
  · exact absurd (show 0 ≤ t ∧ t ≤ 1 from h) h'

/-- `boxInd = (Set.Icc 0 1).indicator 1`. -/
theorem boxInd_eq_indicator : boxInd = Set.indicator (Set.Icc (0 : ℝ) 1) 1 := by
  funext t
  by_cases h : t ∈ Set.Icc (0 : ℝ) 1
  · rw [boxInd_eq_one h, Set.indicator_of_mem h]; rfl
  · rw [boxInd_eq_zero h, Set.indicator_of_notMem h]

/-- `boxInd` is Lebesgue integrable. -/
theorem boxInd_integrable : Integrable boxInd := by
  rw [boxInd_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

/-- `∫ s, boxInd s = 1`. -/
theorem boxInd_integral : ∫ s, boxInd s = 1 := by
  rw [boxInd_eq_indicator, integral_indicator measurableSet_Icc]
  simp

/-- `cap t u = boxInd u * 1[u ≤ t]`: the unit-interval indicator cut at level `t`. -/
def cap (t : ℝ) : ℝ → ℝ := fun u => boxInd u * (if u ≤ t then (1 : ℝ) else 0)

/-- `cap t = (Set.Icc 0 1 ∩ Set.Iic t).indicator 1`. -/
theorem cap_eq_indicator (t : ℝ) :
    cap t = Set.indicator (Set.Icc (0 : ℝ) 1 ∩ Set.Iic t) (fun _ => (1 : ℝ)) := by
  funext u
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Iic t
  · have hut : u ≤ t := hu.2
    simp [Set.indicator_of_mem hu, cap, boxInd_eq_one hu.1, hut]
  · rw [Set.indicator_of_notMem hu, cap]
    rcases Classical.em (u ∈ Set.Icc (0 : ℝ) 1) with h1 | h1
    · have hut : ¬ u ≤ t := fun hc => hu ⟨h1, hc⟩
      simp [hut]
    · rw [boxInd_eq_zero h1, zero_mul]

/-- `Set.Icc 0 1 ∩ Set.Iic t = Set.Icc 0 t` for `t ∈ Set.Icc 0 1`. -/
theorem Icc_inter_Iic {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 ∩ Set.Iic t = Set.Icc (0 : ℝ) t := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
  exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩

/-- `cap t` is Lebesgue integrable. -/
theorem cap_integrable (t : ℝ) : Integrable (cap t) := by
  rw [cap_eq_indicator]
  refine (integrable_indicator_iff (measurableSet_Icc.inter measurableSet_Iic)).2 ?_
  exact integrableOn_const
    (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp)))

/-- The rival mass below `t`: `∫ u, cap t u = t` for `t` in the unit interval. -/
theorem cap_integral {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∫ u, cap t u = t := by
  rw [cap_eq_indicator, Icc_inter_Iic ht, integral_indicator measurableSet_Icc,
    setIntegral_const, Real.volume_real_Icc_of_le ht.1, sub_zero, smul_eq_mul, mul_one]

/-- `max u 0 * cap t u` is `u` on `Set.Icc 0 1 ∩ Set.Iic t` and `0` off it. -/
theorem max_mul_cap_eq_indicator (t : ℝ) :
    (fun u => max u 0 * cap t u)
      = Set.indicator (Set.Icc (0 : ℝ) 1 ∩ Set.Iic t) (fun u => u) := by
  funext u
  rw [cap_eq_indicator]
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Iic t
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, mul_one, max_eq_left hu.1.1]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]

/-- `fun u => max u 0 * cap t u` is Lebesgue integrable. -/
theorem max_mul_cap_integrable (t : ℝ) : Integrable (fun u => max u 0 * cap t u) := by
  rw [max_mul_cap_eq_indicator]
  refine (integrable_indicator_iff (measurableSet_Icc.inter measurableSet_Iic)).2 ?_
  exact (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Set.inter_subset_left

/-- `∫ u, max u 0 * cap t u = t ^ 2 / 2` for `t` in the unit interval. -/
theorem max_mul_cap_integral {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, max u 0 * cap t u = t ^ 2 / 2 := by
  rw [max_mul_cap_eq_indicator, Icc_inter_Iic ht, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1, integral_id]
  ring

/-! ## The weights -/

/-- The sublattice `{z | z 2 ≤ z 0}` of `Fin 3 → ℝ`. -/
def lowSet : Set (Fin 3 → ℝ) := {z | z 2 ≤ z 0}

/-- `IsSublattice lowSet`. -/
theorem isSublattice_lowSet : IsSublattice lowSet where
  supClosed x hx y hy := by
    change x 2 ⊔ y 2 ≤ x 0 ⊔ y 0
    exact sup_le_sup hx hy
  infClosed x hx y hy := by
    change x 2 ⊓ y 2 ≤ x 0 ⊓ y 0
    exact inf_le_inf hx hy

/-- The uniform weight on the cube `[0,1]³` restricted to `lowSet`. -/
def lowWeights : (Fin 3 → ℝ) → ℝ := fun X => (∏ k, boxInd (X k)) * lowSet.indicator 1 X

/-- `0 ≤ lowWeights`. -/
theorem lowWeights_nonneg : 0 ≤ lowWeights := fun _ =>
  mul_nonneg (Finset.prod_nonneg fun _ _ => boxInd_nonneg _)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- `lowWeights z = boxInd (z 0) * boxInd (z 1) * cap (z 0) (z 2)`. -/
theorem lowWeights_apply (z : Fin 3 → ℝ) :
    lowWeights z = boxInd (z 0) * boxInd (z 1) * cap (z 0) (z 2) := by
  by_cases h : z 2 ≤ z 0
  · have hz : z ∈ lowSet := h
    simp only [lowWeights, Fin.prod_univ_three, Set.indicator_of_mem hz, cap, h, ↓reduceIte,
      Pi.one_apply]
    ring
  · have hz : z ∉ lowSet := h
    simp only [lowWeights, Set.indicator_of_notMem hz, cap, h, ↓reduceIte, mul_zero]

/-- The slice of the weights at observed value `t` of coordinate `0`. -/
theorem lowWeights_update (z : Fin 3 → ℝ) (t : ℝ) :
    lowWeights (z[0 ↦ t]) = boxInd t * boxInd (z 1) * cap t (z 2) := by
  rw [lowWeights_apply, Function.update_self, Function.update_of_ne (by decide),
    Function.update_of_ne (by decide)]

/-! ### Affiliation

The three lemmas below are local copies of general facts: a product of nonnegative affiliated
weights is affiliated, and the indicator of a sublattice is affiliated. -/

/-- `0 ≤ S.indicator 1`. -/
theorem indicator_one_nonneg (S : Set (Fin 3 → ℝ)) :
    (0 : (Fin 3 → ℝ) → ℝ) ≤ S.indicator (1 : (Fin 3 → ℝ) → ℝ) :=
  fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- `Affiliated f`, `Affiliated g`, `0 ≤ f` and `0 ≤ g` imply
`Affiliated fun x => f x * g x`. -/
theorem affiliated_mul {f g : (Fin 3 → ℝ) → ℝ} (hf : Affiliated f)
    (hg : Affiliated g) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    Affiliated fun x => f x * g x := by
  intro x y
  have key : f x * f y * (g x * g y)
      ≤ f (x ⊔ y) * f (x ⊓ y) * (g (x ⊔ y) * g (x ⊓ y)) :=
    mul_le_mul (hf x y) (hg x y) (mul_nonneg (hg0 x) (hg0 y))
      (mul_nonneg (hf0 _) (hf0 _))
  calc f x * g x * (f y * g y) = f x * f y * (g x * g y) := by ring
    _ ≤ f (x ⊔ y) * f (x ⊓ y) * (g (x ⊔ y) * g (x ⊓ y)) := key
    _ = f (x ⊔ y) * g (x ⊔ y) * (f (x ⊓ y) * g (x ⊓ y)) := by ring

/-- For `IsSublattice S`, the indicator `S.indicator 1` is affiliated. -/
theorem affiliated_indicator_of_isSublattice {S : Set (Fin 3 → ℝ)}
    (hS : IsSublattice S) : Affiliated (S.indicator (1 : (Fin 3 → ℝ) → ℝ)) := by
  intro x y
  by_cases hy : y ∈ S
  · by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hS.supClosed hx hy), Set.indicator_of_mem (hS.infClosed hx hy)]
      simp only [Pi.one_apply, mul_one, ge_iff_le, le_refl]
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact mul_nonneg (indicator_one_nonneg S _) (indicator_one_nonneg S _)
  · rw [Set.indicator_of_notMem hy, mul_zero]
    exact mul_nonneg (indicator_one_nonneg S _) (indicator_one_nonneg S _)

/-- `Affiliated lowWeights`. -/
theorem lowWeights_affiliated : Affiliated lowWeights :=
  affiliated_mul (factors_affiliated (g := fun _ => boxInd) (fun _ => rfl))
    (affiliated_indicator_of_isSublattice isSublattice_lowSet)
    (fun _ => Finset.prod_nonneg fun _ _ => boxInd_nonneg _)
    (indicator_one_nonneg _)

/-- The affiliation inequality is strict at `x = (0.6, 0.5, 0.2)`, `y = (0.2, 0.5, 0.6)`:
`lowWeights x * lowWeights y = 0 < 1 = lowWeights (x ⊔ y) * lowWeights (x ⊓ y)`. -/
theorem lowWeights_strictly_affiliated :
    lowWeights ![0.6, 0.5, 0.2] * lowWeights ![0.2, 0.5, 0.6]
      < lowWeights (![(0.6 : ℝ), 0.5, 0.2] ⊔ ![(0.2 : ℝ), 0.5, 0.6])
        * lowWeights (![(0.6 : ℝ), 0.5, 0.2] ⊓ ![(0.2 : ℝ), 0.5, 0.6]) := by
  have hb : lowWeights ![(0.2 : ℝ), 0.5, 0.6] = 0 := by
    rw [lowWeights_apply]
    norm_num [cap]
  rw [hb, mul_zero]
  have hsup : (![(0.6 : ℝ), 0.5, 0.2] ⊔ ![(0.2 : ℝ), 0.5, 0.6]) = ![(0.6 : ℝ), 0.5, 0.6] := by
    funext k; fin_cases k <;> simp [Pi.sup_apply] <;> norm_num
  have hinf : (![(0.6 : ℝ), 0.5, 0.2] ⊓ ![(0.2 : ℝ), 0.5, 0.6]) = ![(0.2 : ℝ), 0.5, 0.2] := by
    funext k; fin_cases k <;> simp [Pi.inf_apply] <;> norm_num
  rw [hsup, hinf]
  have h1 : lowWeights ![(0.6 : ℝ), 0.5, 0.6] = 1 := by
    rw [lowWeights_apply]
    norm_num [cap, boxInd]
  have h2 : lowWeights ![(0.2 : ℝ), 0.5, 0.2] = 1 := by
    rw [lowWeights_apply]
    norm_num [cap, boxInd]
  rw [h1, h2]; norm_num

/-- The weights do not factor into per-coordinate functions: factorized weights satisfy the
affiliation inequality with equality. -/
theorem lowWeights_not_factors : ¬ ∃ g, Factors lowWeights g := by
  rintro ⟨g, hg⟩
  have h := lowWeights_strictly_affiliated
  rw [factors_affiliation_eq hg] at h
  exact lt_irrefl _ h

/-! ## The payoff -/

/-- The payoff `max (z 2) 0`. On the cube it is the rival coordinate `z 2`. -/
def payoff : (Fin 3 → ℝ) → ℝ := fun z => max (z 2) 0

/-- `0 ≤ payoff`. -/
theorem payoff_nonneg : 0 ≤ payoff := fun _ => le_max_right _ _

/-- `payoff` is nondecreasing in the pointwise order. -/
theorem payoff_monotone : Monotone payoff := fun _ _ h => max_le_max (h 2) le_rfl

/-- On profiles with nonnegative coordinate `2`, in particular on the cube, the payoff is that
coordinate. -/
theorem payoff_eq {z : Fin 3 → ℝ} (hz : 0 ≤ z 2) : payoff z = z 2 := max_eq_left hz

/-- The payoff does not depend on the observed coordinate `0`. -/
theorem payoff_update (z : Fin 3 → ℝ) (t : ℝ) : payoff (z[0 ↦ t]) = max (z 2) 0 := by
  rw [payoff, Function.update_of_ne (by decide)]

/-! ## Integrating out the two rival coordinates -/

/-- `rivals (0 : Fin 3) = [1, 2]`. -/
theorem rivals_zero : rivals (0 : Fin 3) = [1, 2] := by
  have hset : (Finset.univ.erase (0 : Fin 3)) = insert 1 ({2} : Finset (Fin 3)) := by decide
  rw [rivals, hset,
    Finset.sort_insert (r := (· ≤ ·)) (s := ({2} : Finset (Fin 3))) (by decide) (by decide),
    Finset.sort_singleton]

/-- Updating coordinate `1` leaves coordinate `2` unchanged. -/
theorem update_one_apply_two (x : Fin 3 → ℝ) (s : ℝ) : x[1 ↦ s] 2 = x 2 :=
  Function.update_of_ne (by decide) _ _

/-- Coordinate `2` after updating coordinates `2` and then `1`. -/
theorem update_two_update_one_apply_two (x : Fin 3 → ℝ) (u s : ℝ) : x[2 ↦ u][1 ↦ s] 2 = u := by
  rw [Function.update_of_ne (by decide), Function.update_self]

/-- The iterated marginal over coordinates `1` and `2` of a function of the form
`a * φ (z 1) * ψ (z 2)` is `a * (∫ φ) * (∫ ψ)`. -/
theorem marginalList_mul_mul (a : ℝ) (φ ψ : ℝ → ℝ) (x : Fin 3 → ℝ) :
    marginalList volume (fun z : Fin 3 → ℝ => a * φ (z 1) * ψ (z 2)) [1, 2] x
      = a * (∫ s, φ s) * ∫ u, ψ u := by
  simp only [marginalList, marginal, Function.update_self, update_two_update_one_apply_two,
    integral_mul_const, integral_const_mul]

/-- A function of the form `a * φ (z 1) * ψ (z 2)` with integrable `φ` and `ψ` is
`FibreIntegrable` along `[1, 2]`. -/
theorem fibreIntegrable_mul_mul (a : ℝ) {φ ψ : ℝ → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) :
    FibreIntegrable volume (fun z : Fin 3 → ℝ => a * φ (z 1) * ψ (z 2)) [1, 2] := by
  refine ⟨fun x => ?_, fun x => ?_, trivial⟩
  · simp only [Function.update_self, update_one_apply_two]
    exact (hφ.const_mul a).mul_const _
  · simp only [marginal, Function.update_self, update_two_update_one_apply_two,
      integral_mul_const, integral_const_mul]
    exact hψ.const_mul _

/-- The denominator slice at observed value `t`, in product form. -/
theorem denomSlice_eq (t : ℝ) :
    (fun z : Fin 3 → ℝ => lowWeights (z[0 ↦ t]))
      = fun z => boxInd t * boxInd (z 1) * cap t (z 2) :=
  funext fun z => lowWeights_update z t

/-- The numerator slice at observed value `t`, in product form. -/
theorem numerSlice_eq (t : ℝ) :
    (fun z : Fin 3 → ℝ => payoff (z[0 ↦ t]) * lowWeights (z[0 ↦ t]))
      = fun z => boxInd t * boxInd (z 1) * (max (z 2) 0 * cap t (z 2)) := by
  funext z
  rw [payoff_update, lowWeights_update]
  ring

/-- The denominator slices are `FibreIntegrable` along the rival coordinates. -/
theorem fibreIntegrable_denom (t : ℝ) :
    FibreIntegrable volume (fun z => lowWeights (z[0 ↦ t])) (rivals 0) := by
  rw [rivals_zero, denomSlice_eq]
  exact fibreIntegrable_mul_mul _ boxInd_integrable (cap_integrable t)

/-- The numerator slices are `FibreIntegrable` along the rival coordinates. -/
theorem fibreIntegrable_numer (t : ℝ) :
    FibreIntegrable volume (fun z => payoff (z[0 ↦ t]) * lowWeights (z[0 ↦ t])) (rivals 0) := by
  rw [rivals_zero, numerSlice_eq]
  exact fibreIntegrable_mul_mul (ψ := fun u => max u 0 * cap t u) _ boxInd_integrable
    (max_mul_cap_integrable t)

/-- The denominator before evaluating the rival-mass integral. -/
theorem condDenom_eq_mul (t : ℝ) :
    condDenom volume lowWeights 0 t = boxInd t * ∫ u, cap t u := by
  rw [condDenom, rivals_zero, denomSlice_eq, marginalList_mul_mul, boxInd_integral, mul_one]

/-- The numerator before evaluating the rival integral. -/
theorem condNumer_eq_mul (t : ℝ) :
    condNumer volume lowWeights payoff 0 t = boxInd t * ∫ u, max u 0 * cap t u := by
  rw [condNumer, rivals_zero, numerSlice_eq]
  have h := marginalList_mul_mul (boxInd t) boxInd (fun u => max u 0 * cap t u) 0
  rw [boxInd_integral, mul_one] at h
  exact h

/-- **The denominator**: `D(t) = t` for `t` in the unit interval. -/
theorem condDenom_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condDenom volume lowWeights 0 t = t := by
  rw [condDenom_eq_mul, boxInd_eq_one ht, cap_integral ht, one_mul]

/-- Off the unit interval the denominator vanishes. -/
theorem condDenom_eq_zero {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    condDenom volume lowWeights 0 t = 0 := by
  rw [condDenom_eq_mul, boxInd_eq_zero ht, zero_mul]

/-- **The numerator**: `N(t) = t ^ 2 / 2` for `t` in the unit interval. -/
theorem condNumer_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condNumer volume lowWeights payoff 0 t = t ^ 2 / 2 := by
  rw [condNumer_eq_mul, boxInd_eq_one ht, max_mul_cap_integral ht, one_mul]

/-- The observed values with positive denominator are exactly `(0, 1]`. -/
theorem setOf_condDenom_pos :
    {t : ℝ | 0 < condDenom volume lowWeights 0 t} = Set.Ioc (0 : ℝ) 1 := by
  ext t
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · change 0 < condDenom volume lowWeights 0 t ↔ t ∈ Set.Ioc (0 : ℝ) 1
    rw [condDenom_eq ht]
    exact ⟨fun h => ⟨h, ht.2⟩, fun h => h.1⟩
  · change 0 < condDenom volume lowWeights 0 t ↔ t ∈ Set.Ioc (0 : ℝ) 1
    rw [condDenom_eq_zero ht]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd ⟨h.1.le, h.2⟩ ht⟩

/-- **The slice average**: `N(t) / D(t) = t / 2` for `0 < t ≤ 1`. -/
theorem sliceAverage_eq {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    condNumer volume lowWeights payoff 0 t / condDenom volume lowWeights 0 t = t / 2 := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  rw [condNumer_eq ht', condDenom_eq ht']
  have : t ≠ 0 := ht.1.ne'
  field_simp

/-- **Monotone slice averages, applied**: `Affiliated.monotoneOn_condExp` at these weights and
this payoff. The slice average is nondecreasing on the observed values with positive
denominator, which are `(0, 1]`. -/
theorem monotoneOn_sliceAverage :
    MonotoneOn
      (fun t => condNumer volume lowWeights payoff 0 t / condDenom volume lowWeights 0 t)
      (Set.Ioc (0 : ℝ) 1) := by
  have h := lowWeights_affiliated.monotoneOn_condExp lowWeights_nonneg payoff_monotone
    payoff_nonneg 0 fibreIntegrable_numer fibreIntegrable_denom
  rwa [setOf_condDenom_pos] at h

end

end MathEconLibExamples.Auction.Affiliation.OwnSignal
