/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Energy.Dispatch
public import MathEconLibExamples.Energy.Curtailment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cost of minimax curtailment fairness

Read dispatch quantities as cuts and unit costs as lost value per MWh curtailed.
Compare the same total cut at one node. The fairness rule permits excess cuts, but
its proportional solution meets the target exactly. Payments between parties do
not by themselves measure lost value. All opportunity costs are exogenous.
-/

@[expose] public noncomputable section

namespace MathEconLibExamples.FairnessCost

open MathEconLib MathEconLib.Preferences

variable {I : Type*} [Fintype I] {a c x y : I → ℝ} {r p L H : ℝ}

/-- Proportional cuts are eligible for the exact-volume dispatch comparison. -/
theorem balanced (ha : ∀ i, 0 ≤ a i) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (fun i ↦ r * a i) ∈ Dispatch.feasible a (r * ∑ i, a i) :=
  ⟨(Curtailment.proportional ha hr).1, (Finset.mul_sum _ _ _).symm⟩

private theorem cutoff [Nonempty I] (c : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    {D : ℝ} (hd : 0 ≤ D) (hu : D ≤ ∑ i, a i) :
    ∃ p, (∑ i, if c i < p then a i else 0) ≤ D ∧
      D ≤ ∑ i, if c i ≤ p then a i else 0 := by
  classical
  let F := fun p ↦ ∑ i, if c i ≤ p then a i else 0
  let T := Finset.univ.filter fun j ↦ D ≤ F (c j)
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image c Finset.univ_nonempty
  have hj' : j ∈ T := by
    have he : F (c j) = ∑ i, a i :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left (hj i hi)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.trans_eq he.symm⟩
  obtain ⟨k, hk, hmin⟩ := T.exists_min_image c ⟨j, hj'⟩
  refine ⟨c k, ?_, (Finset.mem_filter.mp hk).2⟩
  let B := Finset.univ.filter fun i ↦ c i < c k
  by_cases h : B.Nonempty
  · obtain ⟨b, hb, hmax⟩ := B.exists_max_image c h
    have hn : F (c b) < D := lt_of_not_ge fun he ↦
      ((Finset.mem_filter.mp hb).2).not_ge (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    apply le_trans _ hn.le
    apply Finset.sum_le_sum
    intro i hi
    split
    · rename_i hlt
      rw [ite_eq_left (hmax i (Finset.mem_filter.mpr ⟨hi, hlt⟩))]
    · split
      · exact ha i
      · exact le_rfl
  · have hh (i : I) : ¬ c i < c k := fun hi ↦
      h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simpa [hh] using hd

/-- Fill the cheap plants first and interpolate across the cutoff tie.
This also covers zero available energy, empty fleets and either endpoint. -/
theorem exists_benchmark (c : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p x, x ∈ Dispatch.feasible a (r * ∑ i, a i) ∧ Dispatch.Supports c a p x := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    exact ⟨0, 0, ⟨fun i ↦ isEmptyElim i, by simp⟩, fun i ↦ isEmptyElim i⟩
  | inr h =>
    have hn := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ ha i
    obtain ⟨p, hl, hu⟩ := cutoff c ha (mul_nonneg hr.1 hn) (mul_le_of_le_one_left hn hr.2)
    let l := fun i ↦ if c i < p then a i else 0
    let u := fun i ↦ if c i ≤ p then a i else 0
    let D := r * ∑ i, a i
    let A := ∑ i, l i
    let B := ∑ i, u i
    change A ≤ D at hl
    change D ≤ B at hu
    obtain ⟨t, ht, he⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, A + t * (B - A) = D := by
      rcases (hl.trans hu).eq_or_lt with hz | hz
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using le_antisymm hl (hu.trans_eq hz.symm)⟩
      · have hp := sub_pos.mpr hz
        exact ⟨(D - A) / (B - A), ⟨div_nonneg (sub_nonneg.mpr hl) hp.le,
          (div_le_one hp).mpr (by linarith only [hu])⟩,
          by rw [div_mul_cancel₀ _ hp.ne']; ring⟩
    refine ⟨p, fun i ↦ l i + t * (u i - l i), ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
    · rcases lt_trichotomy (c i) p with hi | hi | hi
      · simp [l, u, hi, hi.le, ha i]
      · simpa [l, u, hi] using
          (show t * a i ∈ Set.Icc 0 (a i) from
            ⟨mul_nonneg ht.1 (ha i), mul_le_of_le_one_left (ha i) ht.2⟩)
      · simp [l, u, hi.not_ge, hi.not_gt, ha i]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      exact he
    · constructor
      · intro hi
        simp [l, u, hi, hi.le]
      · intro hi
        simp [l, u, hi.not_ge, hi.not_gt]

/-- Excess cost of the minimax rule over a specified alternative. -/
def premium (a c : I → ℝ) (r : ℝ) (x : I → ℝ) : ℝ :=
  Dispatch.cost c (fun i ↦ r * a i) - Dispatch.cost c x

/-- The supported benchmark minimizes cost and any fair plan at the optimal ceiling
has exactly the displayed excess cost. Tied plants contribute zero. -/
theorem exact_cost (ha : ∀ i, 0 ≤ a i) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Dispatch.feasible a (r * ∑ i, a i)) (hs : Dispatch.Supports c a p x)
    (hy : y ∈ Curtailment.feasible a r) (hb : ∀ i, y i ≤ r * a i) :
    x ∈ Choice.maximizers (Preference.ofUtility fun z ↦ -Dispatch.cost c z)
      (Dispatch.feasible a (r * ∑ i, a i)) ∧
    Dispatch.cost c y - Dispatch.cost c x =
      ∑ i, a i * ((1 - r) * max (p - c i) 0 + r * max (c i - p) 0) := by
  refine ⟨(Dispatch.mem_maximizers_iff hx hs).mpr ⟨hx, hs⟩, ?_⟩
  rw [Curtailment.unique hy hb]
  have he := Dispatch.cost_gap c p hx (balanced ha hr)
  rw [sub_self, mul_zero, sub_zero] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (c i) p with h | h | h
  · rw [(hs i).1 h, max_eq_left (sub_nonneg.mpr h.le), max_eq_right (sub_nonpos.mpr h.le)]
    ring
  · simp [h]
  · rw [(hs i).2 h, max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le)]
    ring

/-- For an interior cut the rule is free exactly when every producing plant is marginal. -/
theorem zero_iff (ha : ∀ i, 0 ≤ a i) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Dispatch.feasible a (r * ∑ i, a i)) (hs : Dispatch.Supports c a p x) :
    premium a c r x = 0 ↔ ∀ i, 0 < a i → c i = p := by
  have hf := balanced ha (show r ∈ Set.Icc (0 : ℝ) 1 from ⟨hr.1.le, hr.2.le⟩)
  constructor
  · intro hz
    have hopt := (Dispatch.mem_maximizers_iff hx hs).mpr ⟨hx, hs⟩
    rw [Choice.mem_maximizers_ofUtility] at hopt
    have hy : Dispatch.Supports c a p (fun i ↦ r * a i) := by
      apply ((Dispatch.mem_maximizers_iff hx hs).mp _).2
      rw [Choice.mem_maximizers_ofUtility]
      refine ⟨hf, fun z h ↦ ?_⟩
      change -Dispatch.cost c z ≤ -Dispatch.cost c (fun i ↦ r * a i)
      rw [sub_eq_zero.mp hz]
      exact hopt.2 h
    intro i hi
    exact le_antisymm (le_of_not_gt fun h ↦ (mul_pos hr.1 hi).ne' ((hy i).2 h))
      (le_of_not_gt fun h ↦ (mul_lt_of_lt_one_left hi hr.2).ne ((hy i).1 h))
  · intro h
    have hc : ∀ i, (c i - p) * (r * a i - x i) = 0 := by
      intro i
      rcases (ha i).eq_or_lt with he | he
      · have hz := le_antisymm ((hx.1 i).2.trans_eq he.symm) (hx.1 i).1
        simp [hz, ← he]
      · simp [h i he]
    have he := Dispatch.cost_gap c p hx hf
    simpa [premium, hc] using he

/-- Even without a price certificate the savings of any equal-volume alternative
are bounded by the cost spread times the maximum displaced volume. -/
theorem spread_bound (hr : r ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc L H)
    (hx : x ∈ Dispatch.feasible a (r * ∑ i, a i)) :
    premium a c r x ≤ r * (1 - r) * (∑ i, a i) * (H - L) := by
  have hu : Dispatch.cost c (fun i ↦ r * a i) ≤
      r * Dispatch.cost c x + r * H * ((∑ i, a i) - ∑ i, x i) := by
    unfold Dispatch.cost
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_nonneg hr.1 (mul_nonneg (sub_nonneg.mpr (hc i).2)
      (sub_nonneg.mpr (hx.1 i).2))]
  have hl : L * ∑ i, x i ≤ Dispatch.cost c x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i).1 (hx.1 i).1
  rw [hx.2] at hu hl
  unfold premium
  linarith only [hu, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr.2)]

/-- For every target and spread, two plants suffice to attain the bound.
The cheap plant alone can supply precisely the required reduction. -/
theorem sharp {A : ℝ} (hA : 0 ≤ A) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hLH : L ≤ H) :
    let cap : Bool → ℝ := fun i ↦ if i then r * A else (1 - r) * A
    let loss : Bool → ℝ := fun i ↦ if i then L else H
    let cut : Bool → ℝ := fun i ↦ if i then r * A else 0
    (∑ i, cap i) = A ∧ cut ∈ Dispatch.feasible cap (r * A) ∧
      Dispatch.Supports loss cap L cut ∧ premium cap loss r cut = r * (1 - r) * A * (H - L) := by
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  have hl := mul_nonneg hr.1 hA
  have hh := mul_nonneg (sub_nonneg.mpr hr.2) hA
  dsimp only
  refine ⟨?_, ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, ?_⟩
  · simp [hu]; ring
  · cases i <;> simp [hl, hh]
  · simp [hu]
  · cases i <;> simp [hLH.not_gt]
  · simp [premium, Dispatch.cost, hu]
    ring

/-- Cutting 25 MWh uniformly costs 1000 versus 250 under the merit order. -/
example :
    let cap : Bool → ℝ := fun i ↦ if i then 25 else 75
    let loss : Bool → ℝ := fun i ↦ if i then 10 else 50
    let cut : Bool → ℝ := fun i ↦ if i then 25 else 0
    Dispatch.cost loss cut = 250 ∧ premium cap loss (1 / 4) cut = 750 := by
  norm_num [premium, Dispatch.cost, show (Finset.univ : Finset Bool) = {true, false} by decide]

end MathEconLibExamples.FairnessCost
