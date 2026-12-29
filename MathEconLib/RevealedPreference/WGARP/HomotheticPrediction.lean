/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.RevealedPreference.WGARP.Counterfactual
import MathEconLib.GameTheory.Strategic.Mixed.Minimax

/-!
# Homothetic weak revealed preference and finite minimax

Homothetic WGARP requires WGARP after every independent positive rescaling of
the observed bundles. Equivalently, all pairs satisfy reciprocal expenditure
inequalities. At a new strictly positive price vector, normalize the old bundles
onto the new unit budget. Finite minimax produces a mixture that passes every old
pair test. Scaling the mixture gives a prediction at any positive income.

Victor H. Aguiar posed the prediction question and pointed out the connections to
[John's concavity result](https://doi.org/10.1023/A:1017530926041) and
[Shafer's nontransitive demand](https://doi.org/10.2307/1913797) in
[MathEconLib PR #1637](https://github.com/matheconlib/matheconlib/pull/1637).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MathEconLib.GameTheory MathEconLib.GameTheory.StrategicGame MathEconLib.Probability
open scoped BigOperators

namespace MathEconLib.RevealedPreference

variable {I : Type*}

/-- A matrix with nonnegative symmetric part entrywise has a probability
vector with nonnegative value in every row. -/
private theorem exists_mixture_of_pairwise_nonnegative [Fintype I] [Nonempty I]
    (M : I → I → ℝ) (hM : ∀ i j, 0 ≤ M i j + M j i) :
    ∃ w : FinDist I, ∀ i, 0 ≤ ∑ j, w j * M i j := by
  classical
  let G : StrategicGame (Fin 2) (fun _ ↦ I) ℝ :=
    ⟨fun _ a ↦ M (a 1) (a 0)⟩
  have payoff (s : FiniteMixedStrategy (fun _ : Fin 2 ↦ I)) :
      G.finiteExpectedPayoff 0 s = ∑ j, ∑ i, s 0 j * s 1 i * M i j := by
    rw [StrategicGame.finiteExpectedPayoff_eq_sum, ← (finTwoArrowEquiv I).symm.sum_comp,
      Fintype.sum_prod_type]
    simp [Fin.prod_univ_two, finTwoArrowEquiv, G, smul_eq_mul]
  obtain ⟨s, hmax, hmin⟩ := G.exists_saddlePoint_finiteExpectedPayoff
  have diagonal (w : FinDist I) : 0 ≤ ∑ j, ∑ i, w j * w i * M i j := by
    have h : 0 ≤ ∑ j, ∑ i, w j * w i * (M i j + M j i) :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (w.nonneg j) (w.nonneg i)) (hM i j)
    simp only [mul_add, Finset.sum_add_distrib] at h
    have flip : (∑ j, ∑ i, w j * w i * M j i) = ∑ j, ∑ i, w j * w i * M i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [flip] at h
    linarith
  have hval : 0 ≤ G.finiteExpectedPayoff 0 s := by
    apply le_trans _ (hmax (s 1))
    rw [payoff]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simpa only [Function.update_self, Function.update_of_ne hne] using diagonal (s 1)
  refine ⟨s 0, fun i ↦ ?_⟩
  have h := hval.trans (hmin (FinDist.pure i))
  rw [payoff] at h
  have hne : (0 : Fin 2) ≠ 1 := by decide
  simp only [Function.update_self, Function.update_of_ne hne] at h
  simpa [FinDist.pure_apply, mul_ite, ite_mul] using h

variable {L : ℕ}

/-- Dot product of a weighted mixture. -/
private theorem dot_mixture [Fintype I] (p : Bundle L) (w : I → ℝ) (y : I → Bundle L) :
    dot p (fun k ↦ ∑ j, w j * y j k) = ∑ j, w j * dot p (y j) := by
  unfold dot dotProduct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem dot_pos (p x : Bundle L) (hp : ∀ k, 0 < p k)
    (hx : Nonnegative x) (hn : x ≠ 0) : 0 < dot p x := by
  have h : (0 : Bundle L) < x := lt_iff_le_and_ne.mpr ⟨hx, Ne.symm hn⟩
  simpa using dot_strictlyIncreasing_of_pos hp h

private theorem dot_scale (p x : Bundle L) (c : ℝ) :
    dot p (c • x) = c * dot p x := by
  simp [dot, dotProduct_smul, smul_eq_mul]

private theorem sum_ge_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 1 ≤ a * b) :
    2 ≤ a + b := by
  by_contra! hn
  have hpos := mul_pos (sub_pos.mpr hn) (show 0 < a + b + 2 by linarith)
  nlinarith [sq_nonneg (a - b)]

/-- Normalized pairwise reciprocal inequalities guarantee a simultaneous
nonnegative expenditure margin by mixing old normalized bundles. -/
private theorem exists_normalized_mixture [Finite I] [Nonempty I] (p : Bundle L)
    (q y : I → Bundle L)
    (hq : ∀ i k, 0 < q i k) (hy : ∀ i, Nonnegative (y i))
    (hbudget : ∀ i, dot p (y i) = 1)
    (hpair : ∀ i j, dot (q i) (y i) * dot (q j) (y j) ≤
      dot (q i) (y j) * dot (q j) (y i)) :
    ∃ (x : Bundle L), Nonnegative x ∧ dot p x = 1 ∧
      (∀ i, dot (q i) (y i) ≤ dot (q i) x) := by
  let := Fintype.ofFinite I
  have hn (i : I) : y i ≠ 0 := by
    intro e
    have h := hbudget i
    rw [e, dot_zero_right] at h
    norm_num at h
  have hpos (i j : I) : 0 < dot (q i) (y j) := dot_pos _ _ (hq i) (hy j) (hn j)
  let M (i j : I) := dot (q i) (y j) / dot (q i) (y i) - 1
  have hM (i j : I) : 0 ≤ M i j + M j i := by
    have hm : 1 ≤ (dot (q i) (y j) / dot (q i) (y i)) *
        (dot (q j) (y i) / dot (q j) (y j)) := by
      rw [div_mul_div_comm]
      apply (le_div_iff₀ (mul_pos (hpos i i) (hpos j j))).mpr
      simpa using hpair i j
    have hh := sum_ge_two (div_pos (hpos i j) (hpos i i))
      (div_pos (hpos j i) (hpos j j)) hm
    dsimp [M]
    linarith
  obtain ⟨w, hw⟩ := exists_mixture_of_pairwise_nonnegative M hM
  let x : Bundle L := fun k ↦ ∑ j, w j * y j k
  refine ⟨x, fun k ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (w.nonneg j) (hy j k),
    ?_, ?_⟩
  · rw [show dot p x = ∑ j, w j * dot p (y j) from dot_mixture p w y]
    simp only [hbudget, mul_one]
    exact w.sum_one
  · intro i
    have h := hw i
    change 0 ≤ ∑ j, w j * (dot (q i) (y j) / dot (q i) (y i) - 1) at h
    simp only [mul_sub, Finset.sum_sub_distrib, mul_one] at h
    have hsumw : ∑ j, w j = 1 := w.sum_one
    have hs : (∑ j, w j * (dot (q i) (y j) / dot (q i) (y i))) =
        dot (q i) x / dot (q i) (y i) := by
      rw [show dot (q i) x = ∑ j, w j * dot (q i) (y j) from dot_mixture _ w y]
      simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    rw [hs, hsumw] at h
    have hh := (le_div_iff₀ (hpos i i)).mp
      (show 1 ≤ dot (q i) x / dot (q i) (y i) by linarith)
    simpa using hh

/-- Pairwise products are invariant under normalizing old purchases to a common
positive price vector. For positive-budget observations the resulting mixture
passes every new homothetic pair test. -/
private theorem exists_homothetic_pair_prediction [Finite I] [Nonempty I] (D : Dataset L I)
    (p : Bundle L) (hp : ∀ k, 0 < p k) (hD : ∀ i, D.choice i ≠ 0)
    (hpair : ∀ i j, expenditure D i (D.choice i) * expenditure D j (D.choice j) ≤
      expenditure D i (D.choice j) * expenditure D j (D.choice i))
    (b : ℝ) (hb : 0 < b) :
    ∃ x : Bundle L, Nonnegative x ∧ dot p x = b ∧
      ∀ i, expenditure D i (D.choice i) * b ≤ expenditure D i x * dot p (D.choice i) := by
  let c : I → ℝ := fun i ↦ dot p (D.choice i)
  have hc (i : I) : 0 < c i := dot_pos p _ hp (D.choice_nonneg i) (hD i)
  let y : I → Bundle L := fun i ↦ (c i)⁻¹ • D.choice i
  have hy (i : I) : Nonnegative (y i) := by
    intro k
    exact mul_nonneg (inv_nonneg.mpr (hc i).le) (D.choice_nonneg i k)
  have hbudget (i : I) : dot p (y i) = 1 := by
    rw [show y i = (c i)⁻¹ • D.choice i from rfl, dot_scale]
    change (c i)⁻¹ * c i = 1
    field_simp [(hc i).ne']
  have pair (i j : I) : dot (D.price i) (y i) * dot (D.price j) (y j) ≤
      dot (D.price i) (y j) * dot (D.price j) (y i) := by
    simp only [y, dot_scale]
    have hh := mul_le_mul_of_nonneg_left (hpair i j)
      (mul_nonneg (inv_nonneg.mpr (hc i).le) (inv_nonneg.mpr (hc j).le))
    exact (by
      change (c i)⁻¹ * (c j)⁻¹ * (dot (D.price i) (D.choice i) *
        dot (D.price j) (D.choice j)) ≤
        (c i)⁻¹ * (c j)⁻¹ * (dot (D.price i) (D.choice j) *
          dot (D.price j) (D.choice i)) at hh
      convert hh using 1 <;> ring)
  obtain ⟨v, hv, hvb, hr⟩ :=
    exists_normalized_mixture p D.price y D.price_pos hy hbudget pair
  refine ⟨b • v, fun k ↦ mul_nonneg hb.le (hv k), ?_, fun i ↦ ?_⟩
  · rw [dot_scale, hvb, mul_one]
  · have H := mul_le_mul_of_nonneg_right (hr i) (hc i).le
    rw [show y i = (c i)⁻¹ • D.choice i from rfl, dot_scale] at H
    have cancel : (c i)⁻¹ * dot (D.price i) (D.choice i) * c i =
        dot (D.price i) (D.choice i) := by
      field_simp [(hc i).ne']
    rw [cancel] at H
    unfold expenditure
    rw [dot_scale]
    change dot (D.price i) (D.choice i) * b ≤ b * dot (D.price i) v * c i
    nlinarith [mul_le_mul_of_nonneg_left H hb.le]

/-- Independent positive rescalings of observed bundles, holding prices fixed. -/
def Dataset.scaleChoices (D : Dataset L I) (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    Dataset L I where
  price := D.price
  choice i := r i • D.choice i
  price_pos := D.price_pos
  choice_nonneg i k := mul_nonneg (hr i).le (D.choice_nonneg i k)

/-- WGARP is preserved by every independently chosen positive scaling. -/
def HomotheticWGARP (D : Dataset L I) : Prop :=
  ∀ (r : I → ℝ) (hr : ∀ i, 0 < r i), WGARP (D.scaleChoices r hr)

/-- The reciprocal pair expenditure test, including zero observed bundles. -/
def ReciprocalPairs (D : Dataset L I) : Prop :=
  ∀ i j, expenditure D i (D.choice i) * expenditure D j (D.choice j) ≤
    expenditure D i (D.choice j) * expenditure D j (D.choice i)

private theorem dot_nonnegative (p x : Bundle L) (hp : ∀ k, 0 < p k)
    (hx : Nonnegative x) : 0 ≤ dot p x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k).le (hx k)

private theorem scale_gap (D : Dataset L I) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (i j : I) :
    expenditureGap (D.scaleChoices r hr) i j =
      r i * expenditure D i (D.choice i) - r j * expenditure D i (D.choice j) := by
  rw [expenditureGap_eq]
  simp [Dataset.scaleChoices, expenditure]

/-- The homothetic condition is exactly the pair-product test, which is the
two-cycle restriction of the homothetic axiom of revealed preference (HARP). -/
theorem homotheticWGARP_iff_reciprocalPairs (D : Dataset L I) :
    HomotheticWGARP D ↔ ReciprocalPairs D := by
  classical
  constructor
  · intro H i j
    by_cases e : i = j
    · subst j
      exact le_rfl
    by_cases hi : D.choice i = 0
    · simp [expenditure, hi]
    by_cases hj : D.choice j = 0
    · simp [expenditure, hj]
    let a := expenditure D i (D.choice i)
    let b := expenditure D i (D.choice j)
    have ha : 0 < a := dot_pos _ _ (D.price_pos i) (D.choice_nonneg i) hi
    have hb : 0 < b := dot_pos _ _ (D.price_pos i) (D.choice_nonneg j) hj
    let r : I → ℝ := fun k ↦ if k = j then a / b else 1
    have hr (k : I) : 0 < r k := by
      dsimp [r]
      split
      · exact div_pos ha hb
      · exact zero_lt_one
    have hw : 0 ≤ expenditureGap (D.scaleChoices r hr) i j := by
      rw [scale_gap]
      change 0 ≤ (r i) * a - (r j) * b
      have hri : r i = 1 := by simp [r, e]
      have hrj : r j = a / b := by simp [r]
      simp [hri, hrj, div_mul_cancel₀ _ hb.ne']
    have hh := H r hr j i hw
    rw [scale_gap] at hh
    simp only [r, ite_true, ite_eq_right e, one_mul] at hh
    have hp : a / b * expenditure D j (D.choice j) ≤
        expenditure D j (D.choice i) := sub_nonpos.mp hh
    have hh' := mul_le_mul_of_nonneg_right hp hb.le
    change a * expenditure D j (D.choice j) ≤ b * expenditure D j (D.choice i)
    calc
      a * expenditure D j (D.choice j) =
          (a / b * expenditure D j (D.choice j)) * b := by
        field_simp [hb.ne']
      _ ≤ expenditure D j (D.choice i) * b := hh'
      _ = b * expenditure D j (D.choice i) := mul_comm _ _
  · intro H r hr s t hweak
    rw [scale_gap] at hweak ⊢
    by_cases hs : D.choice s = 0
    · simpa [expenditure, hs] using neg_nonpos.mpr
        (mul_nonneg (hr t).le (dot_nonnegative _ _ (D.price_pos s) (D.choice_nonneg t)))
    have hb : 0 < expenditure D t (D.choice s) :=
      dot_pos _ _ (D.price_pos t) (D.choice_nonneg s) hs
    have hc : 0 ≤ expenditure D s (D.choice s) :=
      dot_nonnegative _ _ (D.price_pos s) (D.choice_nonneg s)
    apply sub_nonpos.mpr
    apply le_of_mul_le_mul_right _ hb
    calc
      (r s * expenditure D s (D.choice s)) * expenditure D t (D.choice s) =
          (r s * expenditure D t (D.choice s)) * expenditure D s (D.choice s) := by ring
      _ ≤ (r t * expenditure D t (D.choice t)) * expenditure D s (D.choice s) :=
        mul_le_mul_of_nonneg_right (sub_nonneg.mp hweak) hc
      _ = r t * (expenditure D t (D.choice t) * expenditure D s (D.choice s)) := by ring
      _ ≤ r t * (expenditure D t (D.choice s) * expenditure D s (D.choice t)) :=
        mul_le_mul_of_nonneg_left (H t s) (hr t).le
      _ = (r t * expenditure D s (D.choice t)) * expenditure D t (D.choice s) := by ring

/-- On a nonempty goods set, every finite homothetically consistent history
admits a one-observation extension at every strictly positive price vector and
positive income. The history can be empty or contain zero bundles. -/
theorem exists_homotheticWGARP_prediction [Finite I] [NeZero L] (D : Dataset L I)
    (H : HomotheticWGARP D) (p : Bundle L) (hp : ∀ k, 0 < p k)
    (b : ℝ) (hb : 0 < b) :
    ∃ (x : Bundle L) (hx : Nonnegative x), dot p x = b ∧
      HomotheticWGARP (D.withPurchase p hp x hx) := by
  classical
  let := Fintype.ofFinite I
  have hpair := (homotheticWGARP_iff_reciprocalPairs D).mp H
  let V := {i : I // D.choice i ≠ 0}
  have candidate : ∃ x : Bundle L, Nonnegative x ∧ dot p x = b ∧
      ∀ i, expenditure D i (D.choice i) * b ≤ expenditure D i x * dot p (D.choice i) := by
    by_cases hV : Nonempty V
    · let : Nonempty V := hV
      let E : Dataset L V := ⟨fun i ↦ D.price i.val, fun i ↦ D.choice i.val,
        fun i ↦ D.price_pos i.val, fun i ↦ D.choice_nonneg i.val⟩
      obtain ⟨x, hx, he, hxpair⟩ := exists_homothetic_pair_prediction E p hp
        (fun i ↦ i.property) (fun i j ↦ hpair i.val j.val) b hb
      refine ⟨x, hx, he, fun i ↦ ?_⟩
      by_cases hi : D.choice i = 0
      · simp [expenditure, hi]
      · exact hxpair ⟨i, hi⟩
    · let k : Fin L := ⟨0, NeZero.pos L⟩
      let x : Bundle L := Pi.single k (b / p k)
      have hx : Nonnegative x := by
        intro j
        simp only [x, Pi.single_apply]
        split
        · exact (div_pos hb (hp k)).le
        · exact le_rfl
      refine ⟨x, hx, ?_, fun i ↦ ?_⟩
      · simp only [x, dot, dotProduct_single]
        field_simp [(hp k).ne']
      · have hi : D.choice i = 0 := by
          by_contra h
          exact hV ⟨⟨i, h⟩⟩
        simp [expenditure, hi]
  obtain ⟨x, hx, he, hxpair⟩ := candidate
  refine ⟨x, hx, he, (homotheticWGARP_iff_reciprocalPairs _).mpr ?_⟩
  intro i j
  cases i with
  | none =>
    cases j with
    | none => exact le_rfl
    | some j =>
      simpa [Dataset.withPurchase, expenditure, he, mul_comm] using hxpair j
  | some i =>
    cases j with
    | none =>
      simpa [Dataset.withPurchase, expenditure, he] using hxpair i
    | some j => exact hpair i j

end MathEconLib.RevealedPreference
