/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Decision.ExemplarSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact finite welfare with private diagonal matches

One equally likely observation per exemplar has a correct diagonal match and
no rival diagonal match. Other matches are unrestricted. One dense profile
covers a whole class. Each additional product can protect another observation.
The bound is sharp even for integer training data with unit tolerance.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Decision.Exemplar

open Finset MathEconLib.Probability

variable {C H R : Type*}

/-- Every diagonal weight is safe from use against a different class. -/
def PrivateMatches (a : C × H → C → H → C × H → Prop) : Prop :=
  (∀ c i, a (c, i) c i (c, i)) ∧
    ∀ z d e, d ≠ z.1 → ¬ a z d e (d, e)

/-- The original panel with all rival exemplars also active on the queried feature. -/
def coupled (i : C × H) (d : C) (e : H) (z : C × H) : Prop :=
  panel i d e z ∨ (z = i ∧ d ≠ i.1)

theorem coupled_private : PrivateMatches (coupled (C := C) (H := H)) := by
  classical
  constructor
  · intro c i
    simp [coupled, panel]
  · rintro ⟨c, i⟩ d e hd
    simp [coupled, panel, show d ≠ c from hd]

open Classical in
/-- All rivals have value two on the queried feature. -/
def coupledTraining (d : C) (e : H) (z : C × H) : ℤ :=
  if z.1 = d then (if e = z.2 then 0 else -2) else 2

open Classical in
/-- The query picks the target diagonal, its rivals, and rival off-diagonals. -/
def coupledQuery (i z : C × H) : ℤ :=
  if z.1 = i.1 then (if z.2 = i.2 then 1 else 5) else -3

theorem coupled_iff (i : C × H) (d : C) (e : H) (z : C × H) :
    coupled i d e z ↔ |coupledTraining d e z - coupledQuery i z| ≤ 1 := by
  classical
  simp only [coupled, panel, coupledTraining, coupledQuery, abs_le, Prod.ext_iff]
  grind

variable [Fintype C] [Fintype H]

open Classical in
/-- The set of observations with a correct strict decision. -/
def hits (a : C × H → C → H → C × H → Prop) (M : C → H → C × H → ℝ) :
    Finset (C × H) :=
  univ.filter fun i ↦ wins (score a M i) i.1

open Classical in
theorem coupled_score (M : C → H → C × H → ℝ) (c d : C) (i : H) :
    score coupled M (c, i) d =
      if d = c then M c i (c, i) else leak M d + ∑ e, M d e (c, i) := by
  classical
  have h : score coupled M (c, i) d = score panel M (c, i) d +
      ∑ z, ∑ e, if z = (c, i) ∧ d ≠ c then M d e z else 0 := by
    unfold score
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    by_cases he : z = (c, i) ∧ d ≠ c
    · obtain ⟨rfl, ne⟩ := he
      simp [coupled, panel, ne, Ne.symm ne]
    · simp [coupled, he]
  rw [h, panel_score]
  by_cases hd : d = c
  · simp [hd]
  · simp [hd]


/-- A private match on every observation makes the free identity table perfect. -/
theorem private_full {a : C × H → C → H → C × H → Prop} (ha : PrivateMatches a) :
    hits a identityTable = univ := by
  classical
  apply eq_univ_of_forall
  rintro ⟨c, i⟩
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change ∑ f ∈ univ.erase c, score a identityTable (c, i) f <
    score a identityTable (c, i) c
  rw [sum_eq_zero]
  · have nn : ∀ j e, 0 ≤ if a (c, i) c e j then identityTable c e j else 0 := by
      intro j e
      unfold identityTable
      split_ifs <;> simp
    unfold score
    refine sum_pos' (fun j _ ↦ sum_nonneg fun e _ ↦ nn j e) ⟨(c, i), mem_univ _, ?_⟩
    exact sum_pos' (fun e _ ↦ nn (c, i) e) ⟨i, mem_univ _, by simp [ha.1, identityTable]⟩
  · intro f hf
    refine sum_eq_zero fun j _ ↦ sum_eq_zero fun e _ ↦ ?_
    by_cases h : j = (f, e)
    · subst j
      simp [ha.2 (c, i) f e (mem_erase.mp hf).1]
    · simp [identityTable, h]

variable [Fintype R]

open Classical in
/-- A missed diagonal is dominated by rival terms on the queried feature,
plus its own leakage if one of the products picked its class. -/
theorem missed_diagonal (w : R → C → H → ℝ) (x : R → C × H → ℝ)
    (hw : ∀ t d e, 0 ≤ w t d e) (hx : ∀ t z, 0 ≤ x t z)
    (p : R → C × H) (hp : ∀ t c i, w t c i ≤ w t (p t).1 (p t).2)
    (c : C) (i : H) (hi : (c, i) ∉ univ.image p) :
    products w x c i (c, i) ≤
      (if ∃ t, (p t).1 = c then leak (products w x) c else 0) +
      ∑ d ∈ univ.erase c, ∑ e, products w x d e (c, i) := by
  classical
  let A := fun t ↦ ∑ e, if e ≠ i then w t c e * x t (c, i) else 0
  let B := fun t d ↦ ∑ e, w t d e * x t (c, i)
  have ha : ∀ t, 0 ≤ A t := by
    intro t
    refine sum_nonneg fun e _ ↦ ?_
    split
    · exact mul_nonneg (hw _ _ _) (hx _ _)
    · exact le_rfl
  have hb : ∀ t d, 0 ≤ B t d :=
    fun t d ↦ sum_nonneg fun e _ ↦ mul_nonneg (hw _ _ _) (hx _ _)
  have ha' : ∑ t, A t ≤ leak (products w x) c := by
    unfold leak
    refine le_trans ?_ (single_le_sum ?_ (mem_univ i))
    · unfold A
      rw [sum_comm]
      exact le_of_eq (sum_congr rfl fun e _ ↦ by by_cases h : e = i <;> simp [h, products])
    · intro j _
      refine sum_nonneg fun e _ ↦ ?_
      split
      · exact sum_nonneg fun t _ ↦ mul_nonneg (hw _ _ _) (hx _ _)
      · exact le_rfl
  have eq : ∑ d ∈ univ.erase c, ∑ e, products w x d e (c, i) =
      ∑ t, ∑ d ∈ univ.erase c, B t d := by
    symm
    rw [sum_comm]
    exact sum_congr rfl fun d _ ↦ by unfold B products; rw [sum_comm]
  rw [eq]
  let D := fun t ↦ if ∃ u, (p u).1 = c then A t else 0
  have hd : ∑ t, D t ≤ if ∃ u, (p u).1 = c then leak (products w x) c else 0 := by
    by_cases h : ∃ u, (p u).1 = c
    · simpa [D, h] using ha'
    · simp [D, h]
  refine le_trans ?_ (add_le_add_left hd _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  refine le_trans (mul_le_mul_of_nonneg_right (hp t c i) (hx t (c, i))) ?_
  by_cases h : (p t).1 = c
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun d _ ↦ hb t d)
    have ne : (p t).2 ≠ i := fun he ↦ hi (mem_image.mpr ⟨t, mem_univ _, Prod.ext h he⟩)
    simp only [D, ite_eq_left (show ∃ u, (p u).1 = c from ⟨t, h⟩), h]
    refine le_trans ?_ (single_le_sum (f := fun e ↦
      if e ≠ i then w t c e * x t (c, i) else 0) ?_ (mem_univ (p t).2))
    · simp [ne]
    · intro e _
      split
      · exact mul_nonneg (hw _ _ _) (hx _ _)
      · exact le_rfl
  · have hD : 0 ≤ D t := by
      unfold D
      split
      · exact ha t
      · exact le_rfl
    refine le_add_of_nonneg_of_le hD ?_
    refine le_trans ?_ (single_le_sum (f := B t) (fun d _ ↦ hb t d)
      (mem_erase.mpr ⟨h, mem_univ _⟩))
    exact single_le_sum (f := fun e ↦ w t (p t).1 e * x t (c, i))
      (fun e _ ↦ mul_nonneg (hw _ _ _) (hx _ _)) (mem_univ (p t).2)

/-- Unpicked wins require one and the same class, and that class also has a pick. -/
theorem coupled_bound [Nonempty C] [Nonempty H] (w : R → C → H → ℝ) (x : R → C × H → ℝ)
    (hw : ∀ t d e, 0 ≤ w t d e) (hx : ∀ t z, 0 ≤ x t z) :
    (hits coupled (products w x)).card ≤ Fintype.card H - 1 + Fintype.card R := by
  classical
  let M := products w x
  choose p _ hp using fun t ↦ exists_max_image (univ : Finset (C × H))
    (fun z ↦ w t z.1 z.2) univ_nonempty
  let S := hits coupled M \ univ.image p
  have nn : ∀ d, 0 ≤ leak M d := by
    intro d
    refine sum_nonneg fun j _ ↦ sum_nonneg fun e _ ↦ ?_
    split
    · exact sum_nonneg fun t _ ↦ mul_nonneg (hw _ _ _) (hx _ _)
    · exact le_rfl
  have key : ∀ z ∈ S, (∃ t, (p t).1 = z.1) ∧ ∀ d, d ≠ z.1 → leak M d < leak M z.1 := by
    rintro ⟨c, i⟩ hz
    obtain ⟨hit, miss⟩ := mem_sdiff.mp hz
    have h : ∑ d ∈ univ.erase c, (leak M d + ∑ e, M d e (c, i)) < M c i (c, i) := by
      have win := (mem_filter.mp hit).2
      change ∑ d ∈ univ.erase c, score coupled M (c, i) d < score coupled M (c, i) c at win
      rw [coupled_score, ite_eq_left rfl] at win
      refine lt_of_eq_of_lt (sum_congr rfl fun d hd ↦ ?_) win
      simp [coupled_score, (mem_erase.mp hd).1]
    rw [sum_add_distrib] at h
    have low := missed_diagonal w x hw hx p (fun t b j ↦ hp t (b, j) (mem_univ _)) c i miss
    have top := lt_of_add_lt_add_right (lt_of_lt_of_le h low)
    by_cases hc : ∃ t, (p t).1 = c
    · rw [ite_eq_left hc] at top
      refine ⟨hc, fun d hd ↦ ?_⟩
      exact lt_of_le_of_lt (single_le_sum (fun a _ ↦ nn a)
        (mem_erase.mpr ⟨hd, mem_univ d⟩)) top
    · rw [ite_eq_right hc] at top
      exact (not_lt_of_ge (sum_nonneg fun d _ ↦ nn d) top).elim
  have bound : S.card ≤ Fintype.card H - 1 := by
    by_cases hs : S.Nonempty
    · obtain ⟨z, hz⟩ := hs
      obtain ⟨t, ht⟩ := (key z hz).1
      let row := univ.image (fun i : H ↦ (z.1, i))
      have sub : S ⊆ row.erase (p t) := by
        intro y hy
        have eq : y.1 = z.1 := by
          by_contra ne
          exact (lt_asymm ((key z hz).2 _ ne) ((key y hy).2 _ (Ne.symm ne)))
        refine mem_erase.mpr ⟨fun he ↦ (mem_sdiff.mp hy).2
          (mem_image.mpr ⟨t, mem_univ _, he.symm⟩), ?_⟩
        exact mem_image.mpr ⟨y.2, mem_univ _, Prod.ext eq.symm rfl⟩
      have mem : p t ∈ row := mem_image.mpr ⟨(p t).2, mem_univ _, Prod.ext ht.symm rfl⟩
      refine (card_le_card sub).trans ?_
      rw [card_erase_of_mem mem]
      exact Nat.sub_le_sub_right (card_image_le.trans (card_le_univ _)) _
    · simp [not_nonempty_iff_eq_empty.mp hs]
  have sub : hits coupled M ⊆ S ∪ univ.image p := by
    intro z hz
    by_cases h : z ∈ univ.image p
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz, h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add bound (card_image_le.trans (card_le_univ _))))

open Classical in
/-- One product serves a whole class. Additional products protect arbitrary
observations, even if every other unprotected match is adversarial. -/
theorem protect {a : C × H → C → H → C × H → Prop} (ha : PrivateMatches a)
    (d : C) (b : R → C × H) :
    ∃ (w : Option R → C → H → ℝ) (x : Option R → C × H → ℝ),
      (∀ t c e, 0 ≤ w t c e) ∧ (∀ t z, 0 ≤ x t z) ∧
      ∀ z : C × H, z.1 = d ∨ z ∈ univ.image b → z ∈ hits a (products w x) := by
  classical
  let L := ∑ _z : C × H, ∑ _e : H, (1 : ℝ)
  have hL : 0 ≤ L := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ zero_le_one
  let w : Option R → C → H → ℝ
    | none, c, _ => if c = d then 1 else 0
    | some t, c, e => if b t = (c, e) then L + 1 else 0
  let x : Option R → C × H → ℝ
    | none, _ => 1
    | some t, z => if b t = z then 1 else 0
  have hw : ∀ t c e, 0 ≤ w t c e := by
    rintro (_ | t) c e <;> simp only [w] <;> split <;> linarith
  have hx : ∀ t z, 0 ≤ x t z := by
    rintro (_ | t) z <;> simp only [x] <;> first | exact zero_le_one | split <;> simp
  let M := products w x
  have nn : ∀ c e j, 0 ≤ M c e j :=
    fun c e j ↦ sum_nonneg fun t _ ↦ mul_nonneg (hw _ _ _) (hx _ _)
  refine ⟨w, x, hw, hx, ?_⟩
  rintro ⟨c, i⟩ h
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have own : M c i (c, i) ≤ score a M (c, i) c := by
    have pos : ∀ j e, 0 ≤ if a (c, i) c e j then M c e j else 0 := by
      intro j e
      split
      · exact nn _ _ _
      · exact le_rfl
    unfold score
    refine le_trans ?_ (single_le_sum (fun j _ ↦ sum_nonneg fun e _ ↦ pos j e)
      (mem_univ (c, i)))
    simpa only [ite_eq_left (ha.1 c i)] using single_le_sum (fun e _ ↦ pos (c, i) e) (mem_univ i)
  have rival : ∀ f ∈ univ.erase c, score a M (c, i) f ≤ if f = d then L else 0 := by
    intro f hf
    have ne := (mem_erase.mp hf).1
    have eq : ∀ j e, a (c, i) f e j → M f e j = if f = d then 1 else 0 := by
      intro j e match'
      have hn : j ≠ (f, e) := fun he ↦ ha.2 (c, i) f e ne (he ▸ match')
      unfold M products
      rw [sum_eq_single none]
      · simp [w, x]
      · rintro (_ | t) _ ht
        · exact (ht rfl).elim
        · by_cases he : b t = j
          · simp [w, he, hn]
          · simp [x, he]
      · simp
    unfold score
    by_cases fd : f = d
    · rw [ite_eq_left fd]
      refine sum_le_sum fun j _ ↦ sum_le_sum fun e _ ↦ ?_
      split
      · rename_i h'
        rw [eq j e h', ite_eq_left fd]
      · exact zero_le_one
    · rw [ite_eq_right fd]
      refine le_of_eq (sum_eq_zero fun j _ ↦ sum_eq_zero fun e _ ↦ ?_)
      split
      · rename_i h'
        rw [eq j e h', ite_eq_right fd]
      · rfl
  change ∑ f ∈ univ.erase c, score a M (c, i) f < score a M (c, i) c
  refine lt_of_le_of_lt (sum_le_sum rival) (lt_of_lt_of_le ?_ own)
  have term : ∀ t, w t c i * x t (c, i) ≤ M c i (c, i) := fun t ↦
    single_le_sum (f := fun u ↦ w u c i * x u (c, i))
      (fun u _ ↦ mul_nonneg (hw _ _ _) (hx _ _)) (mem_univ t)
  by_cases cd : c = d
  · refine lt_of_lt_of_le ?_ (term none)
    simp [w, x, cd]
  · obtain ⟨t, _, ht⟩ := mem_image.mp (h.resolve_left cd)
    refine lt_of_lt_of_le ?_ (term (some t))
    simp [w, x, ht, Ne.symm cd]

/-- Sharp guarantee for equal-weight panels. The budget is one plus the number
of additional products. Extra products past saturation are harmless. -/
theorem private_bound [Nonempty H] {a : C × H → C → H → C × H → Prop}
    (ha : PrivateMatches a) (d : C) (R : Type*) [Fintype R] :
    ∃ (w : Option R → C → H → ℝ) (x : Option R → C × H → ℝ),
      (∀ t c e, 0 ≤ w t c e) ∧ (∀ t z, 0 ≤ x t z) ∧
      min (Fintype.card C * Fintype.card H) (Fintype.card H + Fintype.card R) ≤
        (hits a (products w x)).card := by
  classical
  let row := univ.image (fun i : H ↦ (d, i))
  have size : row.card = Fintype.card H := by
    exact (card_image_of_injective _ (fun i j h ↦ congrArg Prod.snd h)).trans card_univ
  let n := min (univ \ row).card (Fintype.card R)
  obtain ⟨s, hs, ns⟩ := exists_subset_card_eq
    (show n ≤ (univ \ row).card from min_le_left _ _)
  obtain ⟨t, _, nt⟩ := exists_subset_card_eq
    (show n ≤ (univ : Finset R).card by rw [card_univ]; exact min_le_right _ _)
  let f := Finset.equivOfCardEq (nt.trans ns.symm)
  let b : R → C × H := fun u ↦
    if hu : u ∈ t then (f ⟨u, hu⟩).val else (d, Classical.arbitrary H)
  obtain ⟨w, x, hw, hx, hit⟩ := protect ha d b
  refine ⟨w, x, hw, hx, ?_⟩
  have sub : row ∪ s ⊆ hits a (products w x) := by
    intro z hz
    apply hit
    rcases mem_union.mp hz with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact Or.inl rfl
    · obtain ⟨u, hu⟩ := f.surjective ⟨z, h⟩
      exact Or.inr (mem_image.mpr ⟨u.val, mem_univ _, by simp [b, u.property, hu]⟩)
  have dis : Disjoint row s :=
    disjoint_left.mpr fun _ hr h ↦ (mem_sdiff.mp (hs h)).2 hr
  refine le_trans ?_ (card_le_card sub)
  rw [card_union_of_disjoint dis, size, ns]
  unfold n
  rw [card_sdiff_of_subset (subset_univ _), size, card_univ, Fintype.card_prod]
  omega

/-- On the coupled panel the guaranteed number of hits is achieved exactly. -/
theorem coupled_exact [Nonempty H] (d : C) (R : Type*) [Fintype R] :
    ∃ (w : Option R → C → H → ℝ) (x : Option R → C × H → ℝ),
      (∀ t c e, 0 ≤ w t c e) ∧ (∀ t z, 0 ≤ x t z) ∧
      (hits coupled (products w x)).card =
        min (Fintype.card C * Fintype.card H) (Fintype.card H + Fintype.card R) := by
  let : Nonempty C := ⟨d⟩
  obtain ⟨w, x, hw, hx, low⟩ := private_bound (H := H) coupled_private d R
  refine ⟨w, x, hw, hx, le_antisymm (le_min ?_ ?_) low⟩
  · rw [← Fintype.card_prod]
    exact card_le_univ _
  · have high := coupled_bound w x hw hx
    rw [Fintype.card_option] at high
    have := Fintype.card_pos (α := H)
    omega

/-- The same hit count measures expected payoff under MEL's uniform prior. -/
theorem hits_value [Nonempty C] [Nonempty H]
    (a : C × H → C → H → C × H → Prop) (M : C → H → C × H → ℝ) :
    (FinDist.uniform (α := C × H)).expect (reward a Prod.fst (fun _ ↦ 1) M) =
      ((hits a M).card : ℝ) / (Fintype.card C * (Fintype.card H : ℝ)) := by
  classical
  rw [FinDist.expect_uniform, Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul]
  simp [reward, hits]

end MathEconLib.Examples.Decision.Exemplar
