/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Process.RecoveryReach
import Mathlib.Tactic.Linarith

/-!
# Reservation fees for irreversible reconstruction

Pay a common fee to enter a rebuilt regime worth g, or dispatch the
incumbent technology and reconsider next period. The option is nonexpansive
in the exercise payoff. The fee equating reconstruction with optimal delay
is therefore a scalar fixed point, even with continuous controls.
-/

@[expose] public section

namespace MathEconLibExamples.Recovery

open NNReal

noncomputable section

variable {X : Type*} [Fintype X] {β : ℝ≥0} {T : (X → ℝ) → X → ℝ}

private theorem max_bound {a b c d r : ℝ} (ha : |a - c| ≤ r) (hb : |b - d| ≤ r) :
    |max a b - max c d| ≤ r := by
  rw [abs_le] at *
  constructor
  · have e : max c d ≤ r + max a b :=
      max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
    linarith
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])

variable (h : ContractingWith β T)

include h in
private theorem coordinate (u v : X → ℝ) (i : X) :
    |T u i - T v i| ≤ (β : ℝ) * ‖u - v‖ := by
  have he := h.2.dist_le_mul u v
  rw [dist_eq_norm, dist_eq_norm] at he
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (T u - T v) i).trans he

include h in
theorem option_contracts (g : X → ℝ) :
    ContractingWith β (fun v i ↦ max (g i) (T v i)) := by
  refine ⟨h.1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg
    (mul_nonneg β.coe_nonneg (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact max_bound (by simpa using mul_nonneg β.coe_nonneg (norm_nonneg (u - v)))
    (coordinate h u v i)

/-- Value with a single irreversible investment available at any date. -/
def optionWorth (g : X → ℝ) : X → ℝ :=
  ContractingWith.fixedPoint _ (option_contracts h g)

theorem optionWorth_eq (g : X → ℝ) (i : X) :
    optionWorth h g i = max (g i) (T (optionWorth h g) i) :=
  (congrFun (option_contracts h g).fixedPoint_isFixedPt i).symm

/-- Repeated opportunities to pay a one-time fee do not amplify its perturbation. -/
theorem option_stability (g f : X → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hgf : ∀ i, |g i - f i| ≤ r) :
    ‖optionWorth h g - optionWorth h f‖ ≤ r := by
  let d := ‖optionWorth h g - optionWorth h f‖
  have hd : d ≤ max r ((β : ℝ) * d) := by
    apply (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, optionWorth_eq h g i, optionWorth_eq h f i]
    exact max_bound ((hgf i).trans (le_max_left _ _))
      ((coordinate h _ _ i).trans (le_max_right _ _))
  rcases le_max_iff.mp hd with e | e
  · exact e
  · have hb : (β : ℝ) < 1 := h.1
    change d ≤ r
    by_contra! hp
    exact (mul_lt_mul_of_pos_right hb (hr.trans_lt hp)).not_ge (by simpa using e)

variable (g : X → ℝ)

/-- Break-even fee given future opportunities at posted fee c. -/
def bid (i : X) (c : ℝ) : ℝ := g i - T (optionWorth h (fun j ↦ g j - c)) i

theorem bid_contracts (i : X) : ContractingWith β (bid h g i) := by
  refine ⟨h.1, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq, bid, bid, sub_sub_sub_cancel_left, abs_sub_comm]
  refine (coordinate h _ _ i).trans (mul_le_mul_of_nonneg_left
    (option_stability h _ _ (abs_nonneg _) ?_) β.coe_nonneg)
  intro j
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- Unique fee at which rebuilding and optimal postponement tie. -/
def rebuildFee (i : X) : ℝ :=
  ContractingWith.fixedPoint _ (bid_contracts h g i)

theorem rebuild_tie (i : X) (c : ℝ) :
    bid h g i c = c ↔ c = rebuildFee h g i := by
  refine ⟨fun hc ↦ (bid_contracts h g i).fixedPoint_unique hc, ?_⟩
  rintro rfl
  exact (bid_contracts h g i).fixedPoint_isFixedPt

/-- Each extra unit of fee reduces the advantage of immediate reconstruction
by at least one minus the discount factor. -/
theorem delay_margin (i : X) {a b : ℝ} (hab : a ≤ b) :
    bid h g i b - b + (1 - (β : ℝ)) * (b - a) ≤ bid h g i a - a := by
  have e := (bid_contracts h g i).2.dist_le_mul b a
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at e
  linarith [(le_abs_self _).trans e]

/-- Immediate rebuilding is optimal exactly up to the reservation fee. -/
theorem rebuild_iff (i : X) (c : ℝ) :
    optionWorth h (fun j ↦ g j - c) i = g i - c ↔ c ≤ rebuildFee h g i := by
  rw [optionWorth_eq, max_eq_left_iff]
  change T (optionWorth h (fun j ↦ g j - c)) i ≤ g i - c ↔ c ≤ rebuildFee h g i
  have e := (rebuild_tie h g i _).mpr rfl
  have hb : (β : ℝ) < 1 := h.1
  constructor
  · intro hc
    by_contra! hp
    have he := delay_margin h g i hp.le
    have ht : c ≤ bid h g i c := by unfold bid; linarith
    linarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hp)]
  · intro hc
    have he := delay_margin h g i hc
    have ht : c ≤ bid h g i c := by
      linarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hc)]
    unfold bid at ht
    linarith

/-- Uniform gains in completion value pass through one-for-one to the fee. -/
theorem rebuildFee_shift (i : X) (s : ℝ) :
    rebuildFee h (fun j ↦ g j + s) i = rebuildFee h g i + s := by
  symm
  apply (rebuild_tie _ _ _ _).mp
  have e := (rebuild_tie h g i _).mpr rfl
  unfold bid at *
  simp only [add_sub_add_right_eq_sub]
  linarith

variable {I S J R K U V : Type*} [Fintype I] [Fintype S] [Fintype U] [Fintype V]
  [Finite J] [Finite R] [Finite K] (D : X → Routing I S J R K U V X) (hβ : β < 1)

/-- Installing the finer diagnostic for free is optimal immediately.
The strict advantage of doing so may vanish. -/
theorem diagnostic_fee_nonneg (i : X) :
    0 ≤ rebuildFee (update_contracts (fun j ↦ (D j).before) β hβ)
      (worth (fun j ↦ (D j).after) β hβ) i := by
  let L := fun j ↦ (D j).before
  let M := fun j ↦ (D j).after
  let w := worth M β hβ
  let hc := update_contracts L β hβ
  apply (rebuild_iff hc w i 0).mp
  simp only [sub_zero]
  have he : w = optionWorth hc w := by
    apply (option_contracts hc w).fixedPoint_unique
    funext j
    apply max_eq_left
    let x := dispatch L β w j
    exact ((D j).simulate_return β w x).ge.trans
      ((return_le_update M β w j _).trans (congrFun (worth_fixed M β hβ) j).le)
  exact congrFun he.symm i

/-- Keeping the old system forever is optimal from every state exactly when
the common fee covers every permanent upgrade premium. -/
theorem never_upgrade_iff (c : ℝ) :
    optionWorth (update_contracts (fun j ↦ (D j).before) β hβ)
      (fun j ↦ worth (fun k ↦ (D k).after) β hβ j - c) =
      worth (fun j ↦ (D j).before) β hβ ↔ ∀ j, premium D β hβ j ≤ c := by
  let L := fun j ↦ (D j).before
  let M := fun j ↦ (D j).after
  let v := worth L β hβ
  let w := worth M β hβ
  let hc := update_contracts L β hβ
  let f := fun j ↦ w j - c
  change optionWorth hc f = v ↔ ∀ j, w j - v j ≤ c
  constructor
  · intro e j
    have he : f j ≤ optionWorth hc f j := (le_max_left _ _).trans_eq
      (optionWorth_eq hc f j).symm
    rw [e] at he
    change w j - c ≤ v j at he
    linarith
  · intro e
    symm
    apply (option_contracts hc f).fixedPoint_unique
    funext j
    change max (w j - c) (update L β v j) = v j
    have hv : update L β v j = v j := congrFun (worth_fixed L β hβ) j
    rw [hv]
    exact max_eq_right (by linarith [e j])

/-- The option cannot be worth less than permanent incumbent operation.
If they tie, every state reached by the incumbent must also be tied. -/
theorem incumbent_floor (c : ℝ) :
    let u := optionWorth (update_contracts (fun j ↦ (D j).before) β hβ)
      (fun j ↦ worth (fun k ↦ (D k).after) β hβ j - c)
    let v := worth (fun j ↦ (D j).before) β hβ
    v ≤ u ∧ (0 < β → ∀ i j,
      Reaches (incumbent D β hβ) i j → v i = u i → v j = u j) := by
  intro u v
  let L := fun j ↦ (D j).before
  let P := incumbent D β hβ
  let d := fun j ↦ u j - v j
  let r := fun j ↦ d j - (β : ℝ) * (P j).expect d
  have hr (j : X) : 0 ≤ r j := by
    let x := dispatch L β v j
    have he : (L j).returnOf β v x = v j := congrFun (worth_fixed L β hβ) j
    have hu : (L j).returnOf β u x ≤ u j :=
      (return_le_update L β u j x).trans ((le_max_right _ _).trans_eq
        (optionWorth_eq (update_contracts L β hβ)
          (fun k ↦ worth (fun t ↦ (D t).after) β hβ k - c) j).symm)
    change 0 ≤ u j - v j - (β : ℝ) * ((L j).row x).expect (fun k ↦ u k - v k)
    rw [MathEconLib.Probability.FinDist.expect_sub]
    unfold Menu.returnOf at he hu
    linarith
  have hd (j : X) : 0 ≤ d j := by
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ d ⟨j, Finset.mem_univ j⟩
    have he := (P m).expect_mono (fun _ ↦ d m) d (fun k ↦ hm k (Finset.mem_univ k))
    rw [MathEconLib.Probability.FinDist.expect_const] at he
    have hb : (β : ℝ) < 1 := hβ
    have hh : (β : ℝ) * (P m).expect d ≤ d m := sub_nonneg.mp (hr m)
    by_contra! hn
    have hn' := (hm j (Finset.mem_univ j)).trans_lt hn
    linarith [mul_lt_mul_of_neg_right hb hn', mul_le_mul_of_nonneg_left he β.coe_nonneg]
  refine ⟨fun j ↦ sub_nonneg.mp (hd j), ?_⟩
  intro hb i j hij hi
  have hp := positive_iff_reaches (P := P) (t := (β : ℝ)) hb hβ hd hr
    (fun k ↦ (sub_add_cancel _ _).symm)
  apply le_antisymm (sub_nonneg.mp (hd j))
  by_contra! hj
  obtain ⟨k, hjk, hk⟩ := (hp j).mp (sub_pos.mpr hj)
  have e : 0 < u i - v i := (hp i).mpr ⟨k, Relation.ReflTransGen.trans hij hjk, hk⟩
  linarith

/-- A reachable higher premium makes the permanent comparison strictly
too generous as a test for rebuilding now. -/
theorem premature_of_reaches (hb : 0 < β) {i j : X}
    (hij : Reaches (incumbent D β hβ) i j)
    (hp : premium D β hβ i < premium D β hβ j) :
    rebuildFee (update_contracts (fun k ↦ (D k).before) β hβ)
      (worth (fun k ↦ (D k).after) β hβ) i < premium D β hβ i := by
  let v := worth (fun k ↦ (D k).before) β hβ
  let w := worth (fun k ↦ (D k).after) β hβ
  let hc := update_contracts (fun k ↦ (D k).before) β hβ
  let c := premium D β hβ i
  let f := fun k ↦ w k - c
  by_contra! h
  have he : optionWorth hc f i = w i - c := (rebuild_iff hc w i c).mpr h
  have hi : v i = optionWorth hc f i := by
    rw [he]
    change v i = w i - (w i - v i)
    ring
  have hj : v j = optionWorth hc f j := (incumbent_floor D hβ c).2 hb i j hij hi
  have e : w j - c ≤ optionWorth hc f j :=
    (le_max_left _ _).trans_eq (optionWorth_eq hc f j).symm
  change c < w j - v j at hp
  linarith

end

end MathEconLibExamples.Recovery
