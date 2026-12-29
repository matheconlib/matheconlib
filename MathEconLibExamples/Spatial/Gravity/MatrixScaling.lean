/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib

/-!
# Scaling a positive matrix to given row and column sums

Origins `I` sell to destinations `J`. Given a positive trade kernel `K`, and positive incomes `Y`
and expenditures `E` with the same total, is there a sales table `X i j = a i * K i j * b j` whose
rows add up to incomes and whose columns add up to expenditures? There is exactly one pair of
positive factors `a` and `b`, once `a` is one at a reference origin.

In a gravity model with producer prices `p`, price indices `P`, and demand elasticity `ϕ`, the
factors are `a i = p i ^ (-ϕ)` and `b j = P j ^ ϕ * E j`. This file does not derive prices.

The update sets each row factor to meet its row sum at the current column factors, and each column
factor to meet its column sum at the current row factors. Rows and columns are two unknowns on
their own sets, so the theorem for several unknowns in `MathEconLib.SpreadContraction` applies
directly. It gives the logs of the factors, each up to a constant. The equal totals make the two
constants equal, and one common factor then recovers both margins.

The estimates for the updates hold for any real `Y` and `E`, because their logs only shift the
updates. They describe scaling only when `Y` and `E` are positive, since `Real.log 0 = 0` in Lean.

## Main statements

* `existsUnique_scaling`: Exactly one pair of positive factors.
* `spread_scalingUpdate_sub_le`: Each update multiplies the spread of a log difference by at most
  `(q - 1) / (q + 1)`, where `1 ≤ q` and `q ^ 2` bounds the cross ratios of `K`.
* `spread_iterate_two_scalingUpdate_sub_le`: Two updates make a full round for each side. On each
  side they multiply the spread of the log difference by at most `((q - 1) / (q + 1)) ^ 2`.

## References

* Joel Franklin and Jens Lorenz (1989), *On the scaling of multidimensional matrices*, *Linear
  Algebra and its Applications* **114–115**, 717–735, Theorem 4.
  [DOI: 10.1016/0024-3795(89)90490-4](https://doi.org/10.1016/0024-3795(89)90490-4).
  The rate of Sinkhorn's algorithm, which updates the two sides in turn.

## Tags

matrix scaling, Sinkhorn, gravity equation, Birkhoff-Hopf theorem
-/

@[expose] public noncomputable section

open MathEconLib.BirkhoffHopf MathEconLib.SpreadContraction Set

namespace MathEconLib.Examples.Spatial.Gravity

universe u v

/-- Rows are the block `false`, and columns are the block `true`. -/
abbrev Side (I J : Type u) : Bool → Type u
  | false => I
  | true => J

/-- Update the logs of the row factors and of the column factors at the same time. Each row factor
is set to meet its row sum at the current column factors, and each column factor to meet its column
sum at the current row factors. The formula has this meaning only when `K`, `Y`, and `E` are
positive and both sides are nonempty. -/
def scalingUpdate {I J : Type u} [Fintype I] [Fintype J] (K : Matrix I J ℝ)
    (Y : I → ℝ) (E : J → ℝ) (x : ∀ k, Side I J k → ℝ) : ∀ k, Side I J k → ℝ
  | false => fun i ↦ Real.log (Y i) - Real.log (K.mulVec (Real.exp ∘ x true) i)
  | true => fun j ↦ Real.log (E j) - Real.log (K.transpose.mulVec (Real.exp ∘ x false) j)

/-- Each side depends only on the other one. -/
def offDiagonal (η : ℝ) : Bool → Bool → ℝ := fun k l ↦ if k = l then 0 else η

section TwoBlocks

variable {I J : Type u} [Fintype I] [Fintype J] {K : Matrix I J ℝ} {Y : I → ℝ} {E : J → ℝ} {q : ℝ}

/-- The same bound `q` serves both directions. -/
theorem spread_scalingUpdate_sub_le [Nonempty I] [Nonempty J] (hK : ∀ i j, 0 < K i j) (hq : 1 ≤ q)
    (hr : CrossRatioBound K q) (x y : ∀ k, Side I J k → ℝ) (k : Bool) :
    spread (scalingUpdate K Y E x k - scalingUpdate K Y E y k) ≤
      ∑ l, offDiagonal ((q - 1) / (q + 1)) k l * spread (x l - y l) := by
  have hr' : CrossRatioBound K.transpose q := fun j l i k ↦ by
    simpa only [Matrix.transpose_apply, mul_comm (K k j)] using hr i k j l
  cases k
  · have a := spread_logMulVec_sub_le_linear hK hq hr (y true) (x true)
    rw [spread_sub_comm (y true)] at a
    have e : scalingUpdate K Y E x false - scalingUpdate K Y E y false = fun i ↦
        Real.log (K.mulVec (Real.exp ∘ y true) i) - Real.log (K.mulVec (Real.exp ∘ x true) i) := by
      funext i; simp only [scalingUpdate, Pi.sub_apply]; ring
    rw [e]; simpa [offDiagonal] using a
  · have a := spread_logMulVec_sub_le_linear (A := K.transpose) (fun j i ↦ hK i j) hq hr'
      (y false) (x false)
    rw [spread_sub_comm (y false)] at a
    have e : scalingUpdate K Y E x true - scalingUpdate K Y E y true = fun j ↦
        Real.log (K.transpose.mulVec (Real.exp ∘ y false) j) -
          Real.log (K.transpose.mulVec (Real.exp ∘ x false) j) := by
      funext j; simp only [scalingUpdate, Pi.sub_apply]; ring
    rw [e]; simpa [offDiagonal] using a

/-- Two updates make one full round for each side, and the gap shrinks by the square of the
contraction coefficient. -/
theorem spread_iterate_two_scalingUpdate_sub_le [Nonempty I] [Nonempty J] (hK : ∀ i j, 0 < K i j)
    (hq : 1 ≤ q) (hr : CrossRatioBound K q) (x y : ∀ k, Side I J k → ℝ) (k : Bool) :
    spread ((scalingUpdate K Y E)^[2] x k - (scalingUpdate K Y E)^[2] y k) ≤
      ((q - 1) / (q + 1)) ^ 2 * spread (x k - y k) := by
  have h0 : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  have row (x y : ∀ k, Side I J k → ℝ) :
      spread (scalingUpdate K Y E x false - scalingUpdate K Y E y false) ≤
        (q - 1) / (q + 1) * spread (x true - y true) := by
    simpa [offDiagonal] using spread_scalingUpdate_sub_le (Y := Y) (E := E) hK hq hr x y false
  have col (x y : ∀ k, Side I J k → ℝ) :
      spread (scalingUpdate K Y E x true - scalingUpdate K Y E y true) ≤
        (q - 1) / (q + 1) * spread (x false - y false) := by
    simpa [offDiagonal] using spread_scalingUpdate_sub_le (Y := Y) (E := E) hK hq hr x y true
  rw [sq, mul_assoc]
  cases k
  · exact (row _ _).trans (mul_le_mul_of_nonneg_left (col x y) h0)
  · exact (col _ _).trans (mul_le_mul_of_nonneg_left (row x y) h0)

/-- The theorem for several unknowns, applied to rows and columns with their own anchors. -/
theorem existsUnique_scalingUpdate (o : ∀ k, Side I J k) (hK : ∀ i j, 0 < K i j) (hq : 1 ≤ q)
    (hr : CrossRatioBound K q) :
    ∃! z : ∀ k, Side I J k → ℝ, ∀ k, z k (o k) = 0 ∧
      ∀ s, scalingUpdate K Y E z k s = z k s + scalingUpdate K Y E z k (o k) := by
  have : Nonempty I := ⟨o false⟩
  have : Nonempty J := ⟨o true⟩
  have : ∀ k, Finite (Side I J k) := by rintro (_ | _) <;> infer_instance
  have h1 : (q - 1) / (q + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h0 : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  have key := existsUnique_eq_add_const_system (D := fun _ ↦ univ) (F := scalingUpdate K Y E)
    (B := offDiagonal ((q - 1) / (q + 1))) (w := fun _ ↦ 1) (θ := (q - 1) / (q + 1))
    (fun _ ↦ shiftComplete_univ) (fun _ ↦ univ_nonempty) o (fun _ _ _ ↦ mem_univ _)
    (fun k l ↦ by unfold offDiagonal; split_ifs <;> [exact le_rfl; exact h0])
    (fun _ ↦ one_pos) (fun k ↦ by cases k <;> simp [offDiagonal]) h0 h1
    (fun x y _ _ ↦ spread_scalingUpdate_sub_le hK hq hr x y)
  simpa using key

omit [Fintype I] in
/-- Dividing `Y` by the weighted row sums of `K`, in logs, gives factors that meet the row sums. -/
private theorem exp_log_sub_log_mulVec_mul [Nonempty J] (hK : ∀ i j, 0 < K i j) (hY : ∀ i, 0 < Y i)
    (x : J → ℝ) (i : I) :
    Real.exp (Real.log (Y i) - Real.log (K.mulVec (Real.exp ∘ x) i)) *
      ∑ j, K i j * Real.exp (x j) = Y i := by
  have hp : 0 < ∑ j, K i j * Real.exp (x j) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (Real.exp_pos _)) Finset.univ_nonempty
  simp only [Matrix.mulVec_apply_eq_sum, Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log (hY i), Real.exp_log hp, div_mul_cancel₀ _ hp.ne']

private theorem exp_scalingUpdate_false_mul [Nonempty J] (hK : ∀ i j, 0 < K i j) (hY : ∀ i, 0 < Y i)
    (x : ∀ k, Side I J k → ℝ) (i : I) :
    Real.exp (scalingUpdate K Y E x false i) * ∑ j, K i j * Real.exp (x true j) = Y i :=
  exp_log_sub_log_mulVec_mul hK hY (x true) i

private theorem exp_scalingUpdate_true_mul [Nonempty I] (hK : ∀ i j, 0 < K i j) (hE : ∀ j, 0 < E j)
    (x : ∀ k, Side I J k → ℝ) (j : J) :
    Real.exp (scalingUpdate K Y E x true j) * ∑ i, K i j * Real.exp (x false i) = E j :=
  exp_log_sub_log_mulVec_mul (K := K.transpose) (fun i j ↦ hK j i) hE (x false) j

private theorem existsUnique_scaling_aux (o : I) (hK : ∀ i j, 0 < K i j) (hY : ∀ i, 0 < Y i)
    (hE : ∀ j, 0 < E j) (total : ∑ i, Y i = ∑ j, E j) :
    ∃! x : (I → ℝ) × (J → ℝ), (∀ i, 0 < x.1 i) ∧ (∀ j, 0 < x.2 j) ∧ x.1 o = 1 ∧
      (∀ i, ∑ j, x.1 i * K i j * x.2 j = Y i) ∧ ∀ j, ∑ i, x.1 i * K i j * x.2 j = E j := by
  have : Nonempty I := ⟨o⟩
  have hYs : 0 < ∑ i, Y i := Finset.sum_pos (fun i _ ↦ hY i) Finset.univ_nonempty
  have : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    simp [total] at hYs
  obtain ⟨j₀⟩ := this
  have : Nonempty J := ⟨j₀⟩
  -- an admissible cross-ratio bound
  obtain ⟨m, hm⟩ := Finite.exists_min fun x : I × J ↦ K x.1 x.2
  obtain ⟨M, hM⟩ := Finite.exists_max fun x : I × J ↦ K x.1 x.2
  have hr := crossRatioBound_div (A := K) (hK m.1 m.2) fun i j ↦ ⟨hm (i, j), hM (i, j)⟩
  have hq : 1 ≤ K M.1 M.2 / K m.1 m.2 := (one_le_div (hK _ _)).mpr (hm M)
  let anchor : ∀ k, Side I J k
    | false => o
    | true => j₀
  obtain ⟨z, hz, hu⟩ := existsUnique_scalingUpdate (Y := Y) (E := E) anchor hK hq hr
  obtain ⟨hzo, hrow⟩ := hz false
  obtain ⟨-, hcol⟩ := hz true
  set c := scalingUpdate K Y E z false (anchor false)
  set d := scalingUpdate K Y E z true (anchor true)
  -- row and column sums, each with its own constant
  have row (i : I) : ∑ j, Real.exp (z false i) * K i j * (Real.exp c * Real.exp (z true j)) =
      Y i := by
    rw [← exp_scalingUpdate_false_mul (E := E) hK hY z i, hrow i, Real.exp_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have col (j : J) : ∑ i, Real.exp (z false i) * K i j * (Real.exp d * Real.exp (z true j)) =
      E j := by
    rw [← exp_scalingUpdate_true_mul (Y := Y) hK hE z j, hcol j, Real.exp_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  -- equal totals make the two constants equal
  have hT : 0 < ∑ i, ∑ j, Real.exp (z false i) * K i j * Real.exp (z true j) :=
    Finset.sum_pos (fun i _ ↦ Finset.sum_pos (fun j _ ↦ mul_pos (mul_pos (Real.exp_pos _)
      (hK i j)) (Real.exp_pos _)) Finset.univ_nonempty) Finset.univ_nonempty
  have hcd : Real.exp c = Real.exp d := by
    have hY' : ∑ i, Y i =
        Real.exp c * ∑ i, ∑ j, Real.exp (z false i) * K i j * Real.exp (z true j) := by
      simp only [Finset.mul_sum, ← row]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hE' : ∑ j, E j =
        Real.exp d * ∑ i, ∑ j, Real.exp (z false i) * K i j * Real.exp (z true j) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, ← col]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    exact mul_right_cancel₀ hT.ne' (hY'.symm.trans (total.trans hE'))
  refine ⟨(fun i ↦ Real.exp (z false i), fun j ↦ Real.exp c * Real.exp (z true j)),
    ⟨fun i ↦ Real.exp_pos _, fun j ↦ by positivity, ?_, row, fun j ↦ ?_⟩, ?_⟩
  · exact (congrArg Real.exp hzo).trans Real.exp_zero
  · simpa only [hcd] using col j
  · rintro ⟨a, b⟩ ⟨ha, hb, hao, hra, hcb⟩
    simp only at ha hb hao hra hcb
    -- the logs of any other pair of factors solve the same system
    let y : ∀ k, Side I J k → ℝ
      | false => fun i ↦ Real.log (a i)
      | true => fun j ↦ Real.log (b j) - Real.log (b j₀)
    have hya (i : I) : Real.exp (y false i) = a i := Real.exp_log (ha i)
    have hyb (j : J) : Real.exp (y true j) = b j / b j₀ := by
      simp only [y, Real.exp_sub, Real.exp_log (hb _)]
    have fa (i : I) : scalingUpdate K Y E y false i = y false i + Real.log (b j₀) := by
      have h := exp_scalingUpdate_false_mul (E := E) hK hY y i
      have hp : 0 < ∑ j, K i j * Real.exp (y true j) :=
        Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (Real.exp_pos _)) Finset.univ_nonempty
      have e : a i * b j₀ * ∑ j, K i j * Real.exp (y true j) = Y i := by
        rw [← hra i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hyb]; field_simp [(hb j₀).ne']
      apply Real.exp_injective
      rw [mul_right_cancel₀ hp.ne' (h.trans e.symm), Real.exp_add, hya, Real.exp_log (hb _)]
    have fb (j : J) : scalingUpdate K Y E y true j = y true j + Real.log (b j₀) := by
      have h := exp_scalingUpdate_true_mul (Y := Y) hK hE y j
      have hp : 0 < ∑ i, K i j * Real.exp (y false i) :=
        Finset.sum_pos (fun i _ ↦ mul_pos (hK i j) (Real.exp_pos _)) Finset.univ_nonempty
      have e : b j * ∑ i, K i j * Real.exp (y false i) = E j := by
        rw [← hcb j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hya]; ring
      apply Real.exp_injective
      rw [mul_right_cancel₀ hp.ne' (h.trans e.symm), Real.exp_add, hyb, Real.exp_log (hb _),
        div_mul_cancel₀ _ (hb j₀).ne']
    have y0 : y false o = 0 := by simp [y, hao]
    have y1 : y true j₀ = 0 := by simp [y]
    have fao : scalingUpdate K Y E y false o = Real.log (b j₀) := by rw [fa, y0, zero_add]
    have fbo : scalingUpdate K Y E y true j₀ = Real.log (b j₀) := by rw [fb, y1, zero_add]
    have hyz : y = z := hu y fun
      | false => ⟨y0, fun i ↦ (fa i).trans (congrArg (y false i + ·) fao.symm)⟩
      | true => ⟨y1, fun j ↦ (fb j).trans (congrArg (y true j + ·) fbo.symm)⟩
    have ea : a = fun i ↦ Real.exp (z false i) := by funext i; rw [← hyz, hya]
    refine Prod.ext ea ?_
    funext j
    have hp : 0 < ∑ i, Real.exp (z false i) * K i j :=
      Finset.sum_pos (fun i _ ↦ mul_pos (Real.exp_pos _) (hK i j)) Finset.univ_nonempty
    refine mul_left_cancel₀ hp.ne' ?_
    simp only [Finset.sum_mul]
    rw [hcd, col j, ← hcb j, ea]

end TwoBlocks

/-- A positive matrix has exactly one pair of positive row and column factors that gives it the row
sums `Y` and the column sums `E`, once the row factor at `o` is one. All row and column sums are
positive, and the two totals must agree. -/
theorem existsUnique_scaling {I : Type u} {J : Type v} [Fintype I] [Fintype J] {K : Matrix I J ℝ}
    {Y : I → ℝ} {E : J → ℝ} (o : I) (hK : ∀ i j, 0 < K i j) (hY : ∀ i, 0 < Y i)
    (hE : ∀ j, 0 < E j) (total : ∑ i, Y i = ∑ j, E j) :
    ∃! x : (I → ℝ) × (J → ℝ), (∀ i, 0 < x.1 i) ∧ (∀ j, 0 < x.2 j) ∧ x.1 o = 1 ∧
      (∀ i, ∑ j, x.1 i * K i j * x.2 j = Y i) ∧ ∀ j, ∑ i, x.1 i * K i j * x.2 j = E j := by
  -- the two blocks must have types in one universe
  have sI (f : I → ℝ) : ∑ i : ULift.{v} I, f i.down = ∑ i, f i := Equiv.ulift.sum_comp f
  have sJ (f : J → ℝ) : ∑ j : ULift.{u} J, f j.down = ∑ j, f j := Equiv.ulift.sum_comp f
  obtain ⟨x, ⟨h1, h2, h3, h4, h5⟩, hu⟩ := existsUnique_scaling_aux (I := ULift.{v} I)
    (J := ULift.{u} J) (K := fun i j ↦ K i.down j.down) (Y := fun i ↦ Y i.down)
    (E := fun j ↦ E j.down) ⟨o⟩ (fun i j ↦ hK _ _) (fun i ↦ hY _) (fun j ↦ hE _)
    (by rw [sI, sJ, total])
  refine ⟨(fun i ↦ x.1 ⟨i⟩, fun j ↦ x.2 ⟨j⟩), ⟨fun i ↦ h1 _, fun j ↦ h2 _, h3, fun i ↦ ?_,
    fun j ↦ ?_⟩, ?_⟩
  · rw [← h4 ⟨i⟩, ← sJ]
  · rw [← h5 ⟨j⟩, ← sI]
  · rintro ⟨a, b⟩ ⟨ha, hb, hao, hra, hcb⟩
    have := hu (fun i ↦ a i.down, fun j ↦ b j.down) ⟨fun i ↦ ha _, fun j ↦ hb _, hao,
      fun i ↦ (sJ fun j ↦ a i.down * K i.down j * b j).trans (hra _),
      fun j ↦ (sI fun i ↦ a i * K i j.down * b j.down).trans (hcb _)⟩
    rw [← this]

end MathEconLib.Examples.Spatial.Gravity
