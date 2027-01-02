/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.ForMathlib.BirkhoffHopf
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative Leontief price certificates

With input coefficients `A i j` (input i per unit output j), the price balance
is the row-vector equation `p = p ᵥ* A + c`. The implied primary charge of a
candidate price is `p - p ᵥ* A`. If `1 - A` is a unit, the inverse price
update is exact. If its transpose is strictly positive and has a Birkhoff
cross-ratio bound, the distance between the candidate and target price rays
is controlled by the distance between their implied primary-charge rays.

The inverse-price update is static. A separate purely intermediate-input
feedback normalizes each multiplication by the technology matrix and contracts
toward a supplied positive fixed ray. An affine map with a fixed primary charge
is not homogeneous; this iterative claim does not concern that map.
The Leontief balance is classical; the contraction uses Feng Lin's native
Birkhoff-Hopf theorem. A prospective economic consumer is the sector-charge
equation in MEL #1455, which is not imported here.
-/

@[expose] public noncomputable section

open Matrix MathEconLib.BirkhoffHopf

namespace MathEconLibExamples.Leontief.RelativePrice

variable {I : Type*}

/-- Hilbert distance of two positive price vectors in log coordinates. -/
def logPriceGap (p s : I → ℝ) : ℝ :=
  spread (fun i ↦ Real.log (p i) - Real.log (s i))

/-- Normalize prices to the price of one commodity. -/
def normalizePrice (k : I) (p : I → ℝ) : I → ℝ :=
  fun i ↦ p i / p k

section Linear

variable [Fintype I]

/-- Primary charges implied by candidate sector prices. -/
def impliedCharge (A : Matrix I I ℝ) (p : I → ℝ) : I → ℝ :=
  p - p ᵥ* A

/-- Currency rescaling commutes with computing primary charges. -/
theorem impliedCharge_smul (A : Matrix I I ℝ) (p : I → ℝ) (a : ℝ) :
    impliedCharge A (a • p) = a • impliedCharge A p := by
  simp only [impliedCharge, Matrix.smul_vecMul, smul_sub]

variable [DecidableEq I]

/-- Exact inverse update of primary charges into sector prices. -/
def priceUpdate (A : Matrix I I ℝ) (c : I → ℝ) : I → ℝ :=
  c ᵥ* (1 - A)⁻¹

/-- The inverse-price update respects currency rescaling. -/
theorem priceUpdate_smul (A : Matrix I I ℝ) (c : I → ℝ) (a : ℝ) :
    priceUpdate A (a • c) = a • priceUpdate A c := by
  exact Matrix.smul_vecMul a c (1 - A)⁻¹

/-- Price balance is exactly reversible when the net input matrix is nonsingular. -/
theorem priceUpdate_impliedCharge (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (p : I → ℝ) : priceUpdate A (impliedCharge A p) = p := by
  have he : p ᵥ* (1 - A) = impliedCharge A p := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, impliedCharge]
  rw [priceUpdate, ← he, Matrix.vecMul_vecMul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.vecMul_one]

/-- The inverse price update has exactly the prescribed primary charges. -/
theorem impliedCharge_priceUpdate (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (c : I → ℝ) : impliedCharge A (priceUpdate A c) = c := by
  have he (p : I → ℝ) : p ᵥ* (1 - A) = impliedCharge A p := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, impliedCharge]
  rw [← he, priceUpdate, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.vecMul_one]

/-- The native row-vector price balance pins a unique price update. -/
theorem priceBalance_iff (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (p c : I → ℝ) : p = p ᵥ* A + c ↔ p = priceUpdate A c := by
  constructor
  · intro h
    have hc : impliedCharge A p = c := sub_eq_iff_eq_add'.mpr h
    rw [← hc, priceUpdate_impliedCharge A hu]
  · intro h
    have hc : impliedCharge A p = c := by rw [h, impliedCharge_priceUpdate A hu]
    exact sub_eq_iff_eq_add'.mp hc

variable [Nonempty I]

/-- Positive inverse entries and primary charges yield positive prices. -/
theorem priceUpdate_pos (A : Matrix I I ℝ)
    (hL : ∀ i j, 0 < ((1 - A)⁻¹ : Matrix I I ℝ) i j)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (i : I) :
    0 < priceUpdate A c i := by
  rw [priceUpdate, Matrix.vecMul_apply_eq_sum]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hc j) (hL j i)) Finset.univ_nonempty

/-- Birkhoff contraction of the static inverse-price update, in price ratios
and without a known price eigenpair. -/
theorem logPriceGap_priceUpdate_le (A : Matrix I I ℝ)
    (hL : ∀ i j, 0 < ((1 - A)⁻¹ : Matrix I I ℝ) i j)
    {q : ℝ} (hq : 1 ≤ q) (hr : CrossRatioBound ((1 - A)⁻¹ : Matrix I I ℝ)ᵀ q)
    (c d : I → ℝ) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i) :
    logPriceGap (priceUpdate A c) (priceUpdate A d) ≤
      (q - 1) / (q + 1) * logPriceGap c d := by
  have hec : Real.exp ∘ (fun i ↦ Real.log (c i)) = c := by
    funext i
    exact Real.exp_log (hc i)
  have hed : Real.exp ∘ (fun i ↦ Real.log (d i)) = d := by
    funext i
    exact Real.exp_log (hd i)
  have hh := spread_logMulVec_sub_le_linear
    (A := ((1 - A)⁻¹ : Matrix I I ℝ)ᵀ) (fun i j ↦ hL j i) hq hr
    (fun i ↦ Real.log (c i)) (fun i ↦ Real.log (d i))
  rw [hec, hed, Matrix.mulVec_transpose, Matrix.mulVec_transpose] at hh
  exact hh

/-- A posteriori relative price error is controlled by the implied-charge
residual. Charge positivity is essential for the logarithmic certificate. -/
theorem logPriceGap_le_chargeResidual (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (hL : ∀ i j, 0 < ((1 - A)⁻¹ : Matrix I I ℝ) i j)
    {q : ℝ} (hq : 1 ≤ q) (hr : CrossRatioBound ((1 - A)⁻¹ : Matrix I I ℝ)ᵀ q)
    (p c : I → ℝ) (hp : ∀ i, 0 < impliedCharge A p i) (hc : ∀ i, 0 < c i) :
    logPriceGap p (priceUpdate A c) ≤
      (q - 1) / (q + 1) * logPriceGap (impliedCharge A p) c := by
  have h := logPriceGap_priceUpdate_le A hL hq hr (impliedCharge A p) c hp hc
  rwa [priceUpdate_impliedCharge A hu] at h

end Linear

section Ray

variable [Finite I] [Nonempty I]

private theorem spread_add_const (v : I → ℝ) (a : ℝ) :
    spread (fun i ↦ v i + a) = spread v := by
  apply le_antisymm
  · apply spread_le
    intro i j
    calc
      v i + a - (v j + a) = v i - v j := by ring
      _ ≤ spread v := (le_abs_self _).trans
        (abs_sub_le_spread (Set.finite_range v).isBounded i j)
  · apply spread_le
    intro i j
    calc
      v i - v j = v i + a - (v j + a) := by ring
      _ ≤ spread (fun i ↦ v i + a) := (le_abs_self _).trans
        (abs_sub_le_spread (Set.finite_range (fun i ↦ v i + a)).isBounded i j)

/-- Changing either positive currency scale leaves the log-ratio gap unchanged. -/
theorem logPriceGap_smul (p s : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logPriceGap (a • p) (b • s) = logPriceGap p s := by
  have he : (fun i ↦ Real.log ((a • p) i) - Real.log ((b • s) i)) =
      fun i ↦ Real.log (p i) - Real.log (s i) + (Real.log a - Real.log b) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Real.log_mul ha.ne' (hp i).ne',
      Real.log_mul hb.ne' (hs i).ne']
    ring
  unfold logPriceGap
  rw [he, spread_add_const]

/-- Zero log-ratio distance is equivalent to a common positive price scale. -/
theorem logPriceGap_eq_zero_iff (p s : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) :
    logPriceGap p s = 0 ↔ ∃ a : ℝ, 0 < a ∧ p = a • s := by
  classical
  unfold logPriceGap
  rw [spread_eq_zero_iff (Set.finite_range _).isBounded]
  constructor
  · intro h
    obtain ⟨k⟩ := ‹Nonempty I›
    refine ⟨p k / s k, div_pos (hp k) (hs k), ?_⟩
    funext i
    have he := h i k
    have hl : Real.log (p i / s i) = Real.log (p k / s k) := by
      rw [Real.log_div (hp i).ne' (hs i).ne', Real.log_div (hp k).ne' (hs k).ne']
      exact he
    have hratio := Real.log_injOn_pos
      (Set.mem_Ioi.mpr (div_pos (hp i) (hs i)))
      (Set.mem_Ioi.mpr (div_pos (hp k) (hs k))) hl
    exact (div_eq_iff (hs i).ne').mp hratio
  · rintro ⟨a, ha, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul, Real.log_mul ha.ne' (hs i).ne',
      Real.log_mul ha.ne' (hs j).ne']
    ring

omit [Nonempty I] in
/-- Log error in each coordinate after choosing any commodity numeraire is
bounded by the full log-ratio gap. -/
theorem normalized_logError_le (k : I) (p s : I → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) (i : I) :
    |Real.log (normalizePrice k p i) - Real.log (normalizePrice k s i)| ≤
      logPriceGap p s := by
  have h := abs_sub_le_spread (Set.finite_range
    (fun i ↦ Real.log (p i) - Real.log (s i))).isBounded i k
  unfold normalizePrice logPriceGap
  rw [Real.log_div (hp i).ne' (hp k).ne', Real.log_div (hs i).ne' (hs k).ne']
  have he : Real.log (p i) - Real.log (p k) - (Real.log (s i) - Real.log (s k)) =
      Real.log (p i) - Real.log (s i) - (Real.log (p k) - Real.log (s k)) := by ring
  rw [he]
  exact h

/-- Positive numeraire normalization preserves the full projective distance. -/
theorem logPriceGap_normalize (k : I) (p s : I → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) :
    logPriceGap (normalizePrice k p) (normalizePrice k s) = logPriceGap p s := by
  have h (u : I → ℝ) : normalizePrice k u = (u k)⁻¹ • u := by
    funext i
    simp [normalizePrice, div_eq_mul_inv, mul_comm]
  rw [h p, h s, logPriceGap_smul _ _ hp hs (inv_pos.mpr (hp k)) (inv_pos.mpr (hs k))]

end Ray

/-- The choice of currency units cancels even in individual normalized prices. -/
theorem normalizePrice_smul (k : I) (p : I → ℝ) {a : ℝ} (ha : 0 < a) :
    normalizePrice k (a • p) = normalizePrice k p := by
  funext i
  simp only [normalizePrice, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ha.ne'

section Residual

variable [Fintype I] [DecidableEq I] [Nonempty I]

/-- Zero implied-charge residual spread is exactly price balance up to a
positive common numeraire. Invertibility also gives the reverse implication. -/
theorem chargeResidual_eq_zero_iff (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (p c : I → ℝ) (hp : ∀ i, 0 < impliedCharge A p i) (hc : ∀ i, 0 < c i) :
    logPriceGap (impliedCharge A p) c = 0 ↔
      ∃ a : ℝ, 0 < a ∧ p = a • priceUpdate A c := by
  rw [logPriceGap_eq_zero_iff _ _ hp hc]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, ?_⟩
    have h' := congrArg (priceUpdate A) h
    rwa [priceUpdate_impliedCharge A hu, priceUpdate_smul] at h'
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, by rw [h, impliedCharge_smul, impliedCharge_priceUpdate A hu]⟩

/-- A computed charge residual controls every normalized price coordinate. -/
theorem normalized_logError_le_chargeResidual (A : Matrix I I ℝ) (hu : IsUnit (1 - A))
    (hL : ∀ i j, 0 < ((1 - A)⁻¹ : Matrix I I ℝ) i j)
    {q : ℝ} (hq : 1 ≤ q) (hr : CrossRatioBound ((1 - A)⁻¹ : Matrix I I ℝ)ᵀ q)
    (p c : I → ℝ) (hp : ∀ i, 0 < impliedCharge A p i) (hc : ∀ i, 0 < c i) (k i : I) :
    |Real.log (normalizePrice k p i) - Real.log (normalizePrice k (priceUpdate A c) i)| ≤
      (q - 1) / (q + 1) * logPriceGap (impliedCharge A p) c := by
  have hpp : ∀ j, 0 < p j := by
    intro j
    rw [← priceUpdate_impliedCharge A hu p]
    exact priceUpdate_pos A hL (impliedCharge A p) hp j
  exact (normalized_logError_le k p (priceUpdate A c) hpp
    (priceUpdate_pos A hL c hc) i).trans
    (logPriceGap_le_chargeResidual A hu hL hq hr p c hp hc)

omit [DecidableEq I] in
/-- Independent currency scales on the candidate price and target charge do
not change the computed charge residual. -/
theorem chargeResidual_smul (A : Matrix I I ℝ) (p c : I → ℝ)
    (hp : ∀ i, 0 < impliedCharge A p i) (hc : ∀ i, 0 < c i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logPriceGap (impliedCharge A (a • p)) (b • c) =
      logPriceGap (impliedCharge A p) c := by
  rw [impliedCharge_smul, logPriceGap_smul _ _ hp hc ha hb]

end Residual


section Homogeneous

variable [Fintype I] [Nonempty I]

/-- A purely intermediate-input price feedback, normalized to commodity k.
Unlike `priceUpdate`, this does not include a fixed primary charge. -/
def feedback (A : Matrix I I ℝ) (k : I) (p : I → ℝ) : I → ℝ :=
  normalizePrice k (p ᵥ* A)

/-- Positivity of all coefficients gives strictly positive feedback input. -/
theorem rowPrice_pos (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) : 0 < (p ᵥ* A) i := by
  rw [Matrix.vecMul_apply_eq_sum]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hp j) (hA j i)) Finset.univ_nonempty

/-- Every normalized feedback iterate remains positive. -/
theorem feedback_pos (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)
    (k : I) (p : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    0 < feedback A k p i :=
  div_pos (rowPrice_pos A hA p hp i) (rowPrice_pos A hA p hp k)

/-- The normalization is exact at the designated numeraire. -/
theorem feedback_numeraire (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)
    (k : I) (p : I → ℝ) (hp : ∀ i, 0 < p i) : feedback A k p k = 1 := by
  exact div_self (rowPrice_pos A hA p hp k).ne'

omit [Nonempty I] in
/-- Currency rescaling before the purely intermediate update cancels exactly. -/
theorem feedback_smul (A : Matrix I I ℝ) (k : I) (p : I → ℝ)
    {a : ℝ} (ha : 0 < a) : feedback A k (a • p) = feedback A k p := by
  unfold feedback
  rw [Matrix.smul_vecMul, normalizePrice_smul _ _ ha]

omit [Nonempty I] in
/-- A supplied positive eigenray is a fixed point after numeraire normalization. -/
theorem feedback_fixed_of_eigenray (A : Matrix I I ℝ) (k : I)
    (s : I → ℝ) {a : ℝ} (ha : 0 < a) (hn : s k = 1)
    (he : s ᵥ* A = a • s) : feedback A k s = s := by
  rw [feedback, he, normalizePrice_smul _ _ ha]
  funext i
  simp [normalizePrice, hn]

/-- The homogeneous positive row-price feedback contracts the relative-price
gap with the native Birkhoff-Hopf coefficient; no eigenray existence is assumed. -/
theorem feedback_contract (A : Matrix I I ℝ)
    (hA : ∀ i j, 0 < A i j) (k : I) {q : ℝ} (hq : 1 ≤ q)
    (hr : CrossRatioBound Aᵀ q) (p s : I → ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i) :
    logPriceGap (feedback A k p) (feedback A k s) ≤
      (q - 1) / (q + 1) * logPriceGap p s := by
  have hep : Real.exp ∘ (fun i ↦ Real.log (p i)) = p := by
    funext i
    exact Real.exp_log (hp i)
  have hes : Real.exp ∘ (fun i ↦ Real.log (s i)) = s := by
    funext i
    exact Real.exp_log (hs i)
  have hh := spread_logMulVec_sub_le_linear (A := Aᵀ) (fun i j ↦ hA j i) hq hr
    (fun i ↦ Real.log (p i)) (fun i ↦ Real.log (s i))
  rw [hep, hes, Matrix.mulVec_transpose, Matrix.mulVec_transpose] at hh
  unfold feedback
  rw [logPriceGap_normalize k _ _ (rowPrice_pos A hA p hp) (rowPrice_pos A hA s hs)]
  exact hh

/-- Actual repeated normalized row-price feedback, from a supplied price vector. -/
def priceOrbit (A : Matrix I I ℝ) (k : I) (p : I → ℝ) : ℕ → I → ℝ
  | 0 => p
  | n + 1 => feedback A k (priceOrbit A k p n)

/-- The iterates are positive at every horizon, including the initial vector. -/
theorem priceOrbit_pos (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)
    (k : I) (p : I → ℝ) (hp : ∀ i, 0 < p i) (n : ℕ) :
    ∀ i, 0 < priceOrbit A k p n i := by
  induction n with
  | zero => exact hp
  | succ n ih => exact feedback_pos A hA k _ ih

/-- Geometric relative-price error bound for the actual normalized iterates
toward a supplied positive fixed ray. This is not a Perron existence theorem. -/
theorem priceOrbit_error (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)
    (k : I) {q : ℝ} (hq : 1 ≤ q) (hr : CrossRatioBound Aᵀ q)
    (p s : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
    (hf : feedback A k s = s) (n : ℕ) :
    logPriceGap (priceOrbit A k p n) s ≤
      ((q - 1) / (q + 1)) ^ n * logPriceGap p s := by
  have hc : 0 ≤ (q - 1) / (q + 1) :=
    div_nonneg (sub_nonneg.mpr hq) (by linarith)
  induction n with
  | zero => simp [priceOrbit]
  | succ n ih =>
    have h := feedback_contract A hA k hq hr _ s (priceOrbit_pos A hA k p hp n) hs
    rw [hf] at h
    change logPriceGap (feedback A k (priceOrbit A k p n)) s ≤ _
    calc
      _ ≤ (q - 1) / (q + 1) * logPriceGap (priceOrbit A k p n) s := h
      _ ≤ (q - 1) / (q + 1) * (((q - 1) / (q + 1)) ^ n * logPriceGap p s) :=
        mul_le_mul_of_nonneg_left ih hc
      _ = ((q - 1) / (q + 1)) ^ (n + 1) * logPriceGap p s := by rw [pow_succ]; ring

/-- Each normalized-coordinate logarithmic error inherits the geometric bound. -/
theorem priceOrbit_coordinate_error (A : Matrix I I ℝ) (hA : ∀ i j, 0 < A i j)
    (k : I) {q : ℝ} (hq : 1 ≤ q) (hr : CrossRatioBound Aᵀ q)
    (p s : I → ℝ) (hp : ∀ i, 0 < p i) (hs : ∀ i, 0 < s i)
    (hf : feedback A k s = s) (n : ℕ) (i : I) :
    |Real.log (normalizePrice k (priceOrbit A k p n) i) -
      Real.log (normalizePrice k s i)| ≤ ((q - 1) / (q + 1)) ^ n * logPriceGap p s :=
  (normalized_logError_le k _ _ (priceOrbit_pos A hA k p hp n) hs i).trans
    (priceOrbit_error A hA k hq hr p s hp hs hf n)

end Homogeneous

end MathEconLibExamples.Leontief.RelativePrice
