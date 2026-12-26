/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Retention under liquidity limits and uncertain outside options

The budget is fixed. Choose payments once, before the season is known. Each member has
a hard floor and ceiling. A member or its complement may depart and redistribute its
outside earnings. These are all proper nonempty groups for three members. With more
members the result concerns only this specified family of threats.

The tolerance is nonnegative and charged once per group. Hard payment limits are never
relaxed. The lowest feasible tolerance is the nonnegative least-core relaxation.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.RetentionPolicy

open Finset

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω]

/-- Interpolate between the lower and upper bills, including zero total slack. -/
theorem split_iff (L U : I → ℝ) (B : ℝ) :
    (∃ x : I → ℝ, (∑ i, x i) = B ∧ ∀ i, L i ≤ x i ∧ x i ≤ U i) ↔
      (∀ i, L i ≤ U i) ∧ (∑ i, L i) ≤ B ∧ B ≤ ∑ i, U i := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨fun i => (h i).1.trans (h i).2,
      (sum_le_sum fun i _ => (h i).1).trans hx.le,
      hx.ge.trans (sum_le_sum fun i _ => (h i).2)⟩
  · rintro ⟨h, hl, hu⟩
    rcases (hl.trans hu).eq_or_lt with he | ht
    · exact ⟨L, le_antisymm hl (hu.trans he.ge), fun i => ⟨le_rfl, h i⟩⟩
    let t := (B - ∑ i, L i) / ((∑ i, U i) - ∑ i, L i)
    have hp := sub_pos.mpr ht
    have h₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hp.le
    have h₁ : t ≤ 1 := (div_le_one hp).mpr (by linarith)
    refine ⟨fun i => L i + t * (U i - L i), ?_, fun i => ?_⟩
    · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      unfold t
      rw [div_mul_cancel₀ _ hp.ne']
      ring
    · have hd := sub_nonneg.mpr (h i)
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg h₀ hd)
      · linarith only [mul_nonneg (sub_nonneg.mpr h₁) hd]

/-- The two entries are the member's claim and the claim of everyone else. -/
def Keeps (lo hi : I → ℝ) (solo rest : I → Ω → ℝ) (B e : ℝ) : Prop :=
  ∃ x : I → ℝ, (∑ i, x i) = B ∧ ∀ i, (lo i ≤ x i ∧ x i ≤ hi i) ∧
    ∀ ω, solo i ω ≤ x i + e ∧ rest i ω ≤ B - x i + e

/-- Lower end of each robust payment interval. -/
def lower (lo : I → ℝ) (solo : I → Ω → ℝ) (e : ℝ) (i : I) : ℝ :=
  max (lo i) (univ.sup' univ_nonempty (solo i) - e)

/-- Upper end of each robust payment interval. -/
def upper (hi : I → ℝ) (rest : I → Ω → ℝ) (B e : ℝ) (i : I) : ℝ :=
  min (hi i) (B + e - univ.sup' univ_nonempty (rest i))

/-- Different groups may attain their outside options in different seasons. -/
theorem keeps_iff (lo hi : I → ℝ) (solo rest : I → Ω → ℝ) (B e : ℝ) :
    Keeps lo hi solo rest B e ↔
      (∀ i, lower lo solo e i ≤ upper hi rest B e i) ∧
      (∑ i, lower lo solo e i) ≤ B ∧ B ≤ ∑ i, upper hi rest B e i := by
  rw [← split_iff]
  unfold Keeps
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  simp only [lower, upper, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hl, hu⟩, h⟩
    have hs : univ.sup' univ_nonempty (solo i) ≤ x i + e :=
      sup'_le _ _ fun ω _ => (h ω).1
    have hr : univ.sup' univ_nonempty (rest i) ≤ B - x i + e :=
      sup'_le _ _ fun ω _ => (h ω).2
    exact ⟨⟨hl, by linarith⟩, hu, by linarith⟩
  · rintro ⟨⟨hl, hs⟩, hu, hr⟩
    refine ⟨⟨hl, hu⟩, fun ω => ?_⟩
    exact ⟨by linarith [le_sup' (solo i) (mem_univ ω)],
      by linarith [le_sup' (rest i) (mem_univ ω)]⟩

omit [Fintype Ω] in
/-- Hard limits must permit a distribution of the budget. Given any feasible
nonnegative tolerance, a smallest one is attained by a single robust payment plan. -/
theorem least_tolerance [Finite Ω] (lo hi : I → ℝ) (solo rest : I → Ω → ℝ) (B : ℝ)
    {e₀ : ℝ} (he : 0 ≤ e₀) (h : Keeps lo hi solo rest B e₀) :
    ∃ e, 0 ≤ e ∧ Keeps lo hi solo rest B e ∧
      ∀ t, 0 ≤ t → Keeps lo hi solo rest B t → e ≤ t := by
  let _ := Fintype.ofFinite Ω
  have hc : IsClosed {e | Keeps lo hi solo rest B e} := by
    simp only [keeps_iff, Set.ofPred_and, Set.ofPred_forall]
    unfold lower upper
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (by fun_prop)))
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := e₀)).inter_right hc
  obtain ⟨e, ⟨he', he''⟩, hm⟩ := hk.exists_isMinOn
    ⟨e₀, ⟨he, le_rfl⟩, h⟩ continuous_id.continuousOn
  refine ⟨e, he'.1, he'', fun t ht ht' => ?_⟩
  rcases le_total t e₀ with hl | hl
  · exact hm (show t ∈ Set.Icc 0 e₀ ∩ {z | Keeps lo hi solo rest B z} from ⟨⟨ht, hl⟩, ht'⟩)
  · exact he'.2.trans hl

/-- A single dollar can be divided after either report, but the two households
each need it in a different state. Booking payments in advance costs half a dollar
of tolerance per claim. The third household has no claim and a zero ceiling. -/
theorem advance_commitment (e : ℝ) :
    Keeps (fun _ : Fin 3 => 0) (fun i => if i = 2 then 0 else 1)
      (fun i (ω : Bool) => if i = (if ω then 0 else 1) then 1 else 0)
      (fun _ _ => 0) 1 e ↔ 1 / 2 ≤ e := by
  constructor
  · rintro ⟨x, hx, h⟩
    rw [Fin.sum_univ_three] at hx
    have ha := (h 0).2 true
    have hb := (h 1).2 false
    norm_num at ha hb
    linarith [((h 2).1).1, ha.1, hb.1]
  · intro he
    refine ⟨fun i => if i = 2 then 0 else 1 / 2, ?_, ?_⟩
    · norm_num [Fin.sum_univ_three]
    · intro i
      constructor
      · fin_cases i <;> norm_num
      · intro ω
        fin_cases i <;> cases ω <;> norm_num <;> first | constructor <;> linarith | linarith

end MathEconLib.Examples.RetentionPolicy
