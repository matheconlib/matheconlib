/-
Copyright (c) 2026 Tetsuya Kaji, Sven Benson, Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tetsuya Kaji, Sven Benson, Bo Cowgill
-/
module

public import MathEconLib.Probability.FinDist.ConditionalOn
public import MathEconLib.Probability.FinDist.Map
public import MathEconLib.Probability.FinDist.TotalVariation

/-!
# Two finite random variables on a common space

Let `X` and `Y` be functions from a finite probability space to a finite type. For each value `b`,
some mass may enter `b`, where only `Y = b`, and some may leave it, where only `X = b`. The laws of
`X` and `Y` show the difference of the two flows and hide the smaller one. Summed over values, the
hidden part is exactly the gap between the probability that `X` and `Y` differ and the total
variation distance between their laws:

`Pr[X ≠ Y] - tv (law X) (law Y) = ∑ b, min (inflow to b) (outflow from b)`.

The coupling bound and its equality case follow. A joint law on `β × β` is the case where `X` and
`Y` are the two projections.

These results hold for a given probability space and given functions. `exists_map_fst_map_snd_tv`
concerns a different question. Given two laws only, it constructs some joint law that attains the
bound. It does not say that a given joint law attains it.

Attainment is also for one pair of laws. With three or more laws, each pair can attain its bound
under some joint law of the pair, while no joint law of all of them attains the bound for every pair
at once. For the uniform laws on `{a, b}`, `{b, c}`, and `{a, c}`, each pairwise distance is `1/2`.
Three functions with these laws are never all equal, so the three probabilities of differing sum to
at least `2`, which is more than the sum `3/2` of the distances. This is Example 1 of Dzhafarov and
Kujala (2016).

## Main statements

* `FinDist.probEvent_diff_sub_max_eq_min`: The mass that leaves an event exceeds the fall in its
  probability by the smaller of the masses that enter and leave.
* `FinDist.probEvent_ne_sub_tv_map`: The gap in the coupling bound is the sum over values of the
  smaller of the two flows.
* `FinDist.tv_map_le_probEvent_ne`: The coupling bound for total variation.
* `FinDist.probEvent_ne_eq_tv_map_iff`: The equality case of the coupling bound.
* `FinDist.exists_map_fst_map_snd_tv`: Every two laws have a joint law that attains the bound.

## Implementation notes

The construction in `exists_map_fst_map_snd_tv`, which keeps the common mass on the diagonal and
couples the residuals by their normalized product, is adapted from Sven Benson's
[Lean proof](https://github.com/Svyable/matheconlib/pull/245).

## References

Ehtibar N. Dzhafarov and Janne V. Kujala (2016), *Contextuality-by-Default 2.0: Systems with Binary
Random Variables*, [arXiv:1604.04799](https://arxiv.org/abs/1604.04799).

## Tags

probability, finite distributions, coupling, total variation
-/

@[expose] public section

namespace MathEconLib.Probability

namespace FinDist

variable {α β : Type*} [Fintype α]

/-! ### Two events -/

section Event

variable (d : FinDist α) (e e' : Set α) [DecidablePred (· ∈ e)] [DecidablePred (· ∈ e')]

/-- The probabilities of the two set differences differ by the difference of the probabilities. -/
theorem probEvent_diff_sub_diff :
    d.probEvent {x | x ∉ e ∧ x ∈ e'} - d.probEvent {x | x ∈ e ∧ x ∉ e'} =
      d.probEvent e' - d.probEvent e := by
  simp only [probEvent_eq_sum_ite, ← Finset.sum_sub_distrib, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ e <;> by_cases h' : x ∈ e' <;> simp [h, h']

/-- Under one law, the change in an event's expected value consists of entries at the new
weight, minus exits at the old weight, plus changes in weight for continuing members.
This decomposition was suggested by Sven Hardy Benson in the review of #1994. -/
theorem expect_indicator_sub_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (g g' : α → V) :
    (d.expect fun x ↦ if x ∈ e' then g' x else 0) -
      (d.expect fun x ↦ if x ∈ e then g x else 0) =
    (d.expect fun x ↦ if x ∉ e ∧ x ∈ e' then g' x else 0) -
      (d.expect fun x ↦ if x ∈ e ∧ x ∉ e' then g x else 0) +
      (d.expect fun x ↦ if x ∈ e ∧ x ∈ e' then g' x - g x else 0) := by
  rw [← expect_sub, ← expect_sub, ← expect_add]
  congr 1
  funext x
  by_cases h : x ∈ e <;> by_cases h' : x ∈ e' <;> simp [h, h']

/-- The change in expected weight on an event is the expected weight of entries minus exits. -/
theorem expect_indicator_diff_sub_diff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : α → V) :
    (d.expect fun x ↦ if x ∉ e ∧ x ∈ e' then g x else 0) -
      (d.expect fun x ↦ if x ∈ e ∧ x ∉ e' then g x else 0) =
    (d.expect fun x ↦ if x ∈ e' then g x else 0) -
      (d.expect fun x ↦ if x ∈ e then g x else 0) := by
  simpa only [sub_self, ite_self, expect_const, add_zero] using
    (d.expect_indicator_sub_eq e e' g g).symm

variable {d e e'}

/-- The part of `e` outside `e'` has probability zero exactly when every outcome of positive
probability in `e` is in `e'`. -/
theorem probEvent_diff_eq_zero_iff :
    d.probEvent {x | x ∈ e ∧ x ∉ e'} = 0 ↔ ∀ x, 0 < d.pmf x → x ∈ e → x ∈ e' := by
  simp only [probEvent, ← pmf_eq_coe]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ d.nonneg x]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  refine forall_congr' fun x ↦ ?_
  rw [(d.nonneg x).lt_iff_ne']
  tauto

variable (d e e') in
/-- The mass that leaves `e` exceeds the fall in probability from `e` to `e'`, or zero if there is
no fall, by the smaller of the masses that enter and leave. -/
theorem probEvent_diff_sub_max_eq_min :
    d.probEvent {x | x ∈ e ∧ x ∉ e'} - max (d.probEvent e - d.probEvent e') 0 =
      min (d.probEvent {x | x ∉ e ∧ x ∈ e'}) (d.probEvent {x | x ∈ e ∧ x ∉ e'}) := by
  have h := probEvent_diff_sub_diff d e e'
  rcases le_total (d.probEvent e) (d.probEvent e') with h' | h'
  · rw [max_eq_right (by linarith), min_eq_right (by linarith), sub_zero]
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    linarith

/-- The smaller of the two flows is zero exactly when, among outcomes of positive probability, one
event contains the other. -/
theorem min_probEvent_diff_eq_zero_iff :
    min (d.probEvent {x | x ∉ e ∧ x ∈ e'}) (d.probEvent {x | x ∈ e ∧ x ∉ e'}) = 0 ↔
      (∀ x, 0 < d.pmf x → x ∈ e → x ∈ e') ∨ ∀ x, 0 < d.pmf x → x ∈ e' → x ∈ e := by
  have hswap : d.probEvent {x | x ∉ e ∧ x ∈ e'} = d.probEvent {x | x ∈ e' ∧ x ∉ e} := by
    simp only [probEvent_eq_sum_ite, Set.mem_ofPred_eq, and_comm]
  rw [← probEvent_diff_eq_zero_iff, ← probEvent_diff_eq_zero_iff, ← hswap]
  have h₁ := d.probEvent_nonneg {x | x ∉ e ∧ x ∈ e'}
  have h₂ := d.probEvent_nonneg {x | x ∈ e ∧ x ∉ e'}
  rw [min_eq_iff]
  exact (or_congr (and_iff_left_of_imp fun h ↦ h ▸ h₂)
    (and_iff_left_of_imp fun h ↦ h ▸ h₁)).trans or_comm

end Event

/-! ### Two random variables -/

section Map

variable [Fintype β] [DecidableEq β]

/-- The pushforward mass of a value is the probability of its fiber. -/
theorem map_pmf_eq_probEvent (d : FinDist α) (X : α → β) (b : β) :
    (d.map X).pmf b = d.probEvent {x | X x = b} := by
  rw [pmf_eq_coe, map_apply]
  rfl

variable (d : FinDist α) (X Y : α → β)

/-- Where `X` and `Y` differ, exactly two values are taken by exactly one of them. -/
private theorem sum_diff_add_diff :
    ∑ b, (d.probEvent {x | X x ≠ b ∧ Y x = b} + d.probEvent {x | X x = b ∧ Y x ≠ b}) =
      2 * d.probEvent {x | X x ≠ Y x} := by
  simp only [probEvent_eq_sum_ite, ← Finset.sum_add_distrib, Set.mem_ofPred_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_add_distrib]
  by_cases h : X x = Y x
  · simp [h]
  · have h₁ (b : β) : (X x ≠ b ∧ Y x = b) ↔ Y x = b := by grind
    have h₂ (b : β) : (X x = b ∧ Y x ≠ b) ↔ X x = b := by grind
    simp only [h₁, h₂, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ne_eq, h, not_false_eq_true]
    ring

/-- **The gap in the coupling bound.** The probability that two random variables differ exceeds the
total variation distance between their laws by the sum, over values, of the smaller of the masses
that enter and leave the value. -/
theorem probEvent_ne_sub_tv_map :
    d.probEvent {x | X x ≠ Y x} - (d.map X).tv (d.map Y) =
      ∑ b, min (d.probEvent {x | X x ≠ b ∧ Y x = b}) (d.probEvent {x | X x = b ∧ Y x ≠ b}) := by
  have habs (b : β) : |(d.map X).pmf b - (d.map Y).pmf b| =
      (d.probEvent {x | X x ≠ b ∧ Y x = b} + d.probEvent {x | X x = b ∧ Y x ≠ b}) -
        2 * min (d.probEvent {x | X x ≠ b ∧ Y x = b}) (d.probEvent {x | X x = b ∧ Y x ≠ b}) := by
    have h := probEvent_diff_sub_diff d {x | X x = b} {x | Y x = b}
    simp only [Set.mem_ofPred_eq] at h
    rw [map_pmf_eq_probEvent, map_pmf_eq_probEvent, abs_sub_comm, ← h, ← max_sub_min_eq_abs,
      max_comm, min_comm]
    linarith [min_add_max (d.probEvent {x | X x ≠ b ∧ Y x = b})
      (d.probEvent {x | X x = b ∧ Y x ≠ b})]
  rw [tv, Finset.sum_congr rfl fun b _ ↦ habs b, Finset.sum_sub_distrib, sum_diff_add_diff,
    ← Finset.mul_sum]
  ring

/-- **Coupling bound.** The probability that two random variables differ is at least the total
variation distance between their laws. -/
theorem tv_map_le_probEvent_ne : (d.map X).tv (d.map Y) ≤ d.probEvent {x | X x ≠ Y x} := by
  rw [← sub_nonneg, probEvent_ne_sub_tv_map]
  exact Finset.sum_nonneg fun b _ ↦ le_min (d.probEvent_nonneg _) (d.probEvent_nonneg _)

/-- **Equality in the coupling bound.** Two random variables differ with probability equal to the
total variation distance between their laws exactly when, for each value, among outcomes of positive
probability, `X` taking the value implies that `Y` does, or the reverse. -/
theorem probEvent_ne_eq_tv_map_iff :
    d.probEvent {x | X x ≠ Y x} = (d.map X).tv (d.map Y) ↔
      ∀ b, (∀ x, 0 < d.pmf x → X x = b → Y x = b) ∨ ∀ x, 0 < d.pmf x → Y x = b → X x = b := by
  rw [← sub_eq_zero, probEvent_ne_sub_tv_map, Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    le_min (d.probEvent_nonneg _) (d.probEvent_nonneg _)]
  simp only [Finset.mem_univ, true_imp_iff]
  exact forall_congr' fun b ↦
    min_probEvent_diff_eq_zero_iff (e := {x | X x = b}) (e' := {x | Y x = b})

end Map

/-! ### Joint laws with given marginals -/

section Joint

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The coupling bound is attained by some joint law.** Any two laws on a finite type are the
marginals of a joint law whose coordinates differ with probability equal to the total variation
distance. This joint law keeps as much mass as possible on the diagonal. For more than two laws, the
bounds for all pairs need not be attained by one joint law. -/
theorem exists_map_fst_map_snd_tv (p q : FinDist α) :
    ∃ J : FinDist (α × α), J.map Prod.fst = p ∧ J.map Prod.snd = q ∧
      (∀ a, J.pmf (a, a) = min (p.pmf a) (q.pmf a)) ∧
      J.probEvent {x | x.1 ≠ x.2} = p.tv q := by
  let r := fun a ↦ p.pmf a - min (p.pmf a) (q.pmf a)
  let s := fun a ↦ q.pmf a - min (p.pmf a) (q.pmf a)
  have hr (a) : 0 ≤ r a := sub_nonneg.2 (min_le_left _ _)
  have hs (a) : 0 ≤ s a := sub_nonneg.2 (min_le_right _ _)
  have hrs : ∑ a, r a = ∑ a, s a := by
    simp only [r, s, Finset.sum_sub_distrib, p.sum_one, q.sum_one]
  -- At each point, at least one residual is zero.
  have hzero (a) : r a = 0 ∨ s a = 0 := by
    rcases le_total (p.pmf a) (q.pmf a) with h | h
    · exact .inl (by simp only [r, min_eq_left h, sub_self])
    · exact .inr (by simp only [s, min_eq_right h, sub_self])
  -- Normalizing also works when the total residual is zero, since every term then vanishes.
  have hnorm {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (a) : f a * (∑ b, f b) / ∑ b, f b = f a :=
    mul_div_cancel_of_imp fun h ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hf b).1 h a (Finset.mem_univ a)
  let j : α × α → ℝ := fun x ↦
    (if x.1 = x.2 then min (p.pmf x.1) (q.pmf x.1) else 0) + r x.1 * s x.2 / ∑ a, r a
  have hrow (a) : ∑ b, j (a, b) = p.pmf a := by
    simp only [j, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_div, ← Finset.mul_sum]
    rw [← hrs, hnorm hr]
    simp only [r, add_sub_cancel]
  have hcol (b) : ∑ a, j (a, b) = q.pmf b := by
    simp only [j, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_div, ← Finset.sum_mul]
    rw [hrs, mul_comm, hnorm hs]
    simp only [s, add_sub_cancel]
  let J : FinDist (α × α) := ⟨j,
    fun x ↦ add_nonneg (by split_ifs; exacts [le_min (p.nonneg _) (q.nonneg _), le_rfl])
      (div_nonneg (mul_nonneg (hr _) (hs _)) (Finset.sum_nonneg fun a _ ↦ hr a)), by
    rw [Fintype.sum_prod_type]
    simp only [hrow, p.sum_one]⟩
  have hfst : J.map Prod.fst = p := FinDist.ext _ _ fun a ↦ by
    rw [map_pmf_eq_probEvent, probEvent_eq_sum_ite, Fintype.sum_prod_type_right, ← hrow a]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [J, ← pmf_eq_coe]
  have hsnd : J.map Prod.snd = q := FinDist.ext _ _ fun b ↦ by
    rw [map_pmf_eq_probEvent, probEvent_eq_sum_ite, Fintype.sum_prod_type, ← hcol b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [J, ← pmf_eq_coe]
  refine ⟨J, hfst, hsnd, fun a ↦ ?_, ?_⟩
  · change (if a = a then min (p.pmf a) (q.pmf a) else 0) + r a * s a / ∑ b, r b = _
    rcases hzero a with h | h <;> simp [h]
  · -- Mass off the diagonal moves from a value with `r ≠ 0` to a value with `s ≠ 0`.
    have hoff {x : α × α} (hx : 0 < J.pmf x) (hne : x.1 ≠ x.2) : r x.1 ≠ 0 ∧ s x.2 ≠ 0 := by
      change 0 < (if x.1 = x.2 then _ else 0) + r x.1 * s x.2 / ∑ a, r a at hx
      constructor <;> intro h <;> simp [h, hne] at hx
    rw [probEvent_ne_eq_tv_map_iff J Prod.fst Prod.snd |>.2 fun a ↦ ?_, hfst, hsnd]
    refine (hzero a).imp (fun h x hx hxa ↦ ?_) fun h x hx hxa ↦ ?_
    · by_contra hne
      exact (hoff hx fun h' ↦ hne (h' ▸ hxa)).1 (hxa ▸ h)
    · by_contra hne
      exact (hoff hx fun h' ↦ hne (h' ▸ hxa)).2 (hxa ▸ h)

end Joint

end FinDist

end MathEconLib.Probability
