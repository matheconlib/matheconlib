/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Decision.ExemplarPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Exact product budget when rival diagonal matches are possible

Suppose every observation matches its own diagonal and some nonnegative
free table makes that contribution alone beat all rival scores combined.
With at least two exemplars per class, all but one of the individual row
profiles suffice. A unit-tolerance example shows necessity whenever there
are at least two classes. Rival matches are unrestricted in the guarantee.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Decision.Exemplar

open Finset MathEconLib.Probability

variable {C H R : Type*}

/-- A rival selected by the observation can match on its diagonal too. -/
def overlap (root : C × H) (next : C × H → C × H) (u : C × H)
    (d : C) (e : H) (j : C × H) : Prop :=
  coupled u d e j ∨ (u ≠ root ∧ (d, e) = next u ∧ j = next u)

open Classical in
/-- On one rival feature shift the query from −3 to −1. -/
def overlapQuery (root : C × H) (next : C × H → C × H) (u j : C × H) : ℤ :=
  if u ≠ root ∧ j = next u then -1 else coupledQuery u j

theorem overlap_iff (root : C × H) (next : C × H → C × H)
    (hn : ∀ u, (next u).1 ≠ u.1) (u : C × H) (d : C) (e : H) (j : C × H) :
    overlap root next u d e j ↔ |coupledTraining d e j - overlapQuery root next u j| ≤ 1 := by
  classical
  by_cases h : u ≠ root ∧ j = next u
  · obtain ⟨ne, rfl⟩ := h
    have := hn u
    simp only [overlap, coupled, panel, overlapQuery, coupledTraining, abs_le, Prod.ext_iff]
    grind
  · rw [overlapQuery, ite_eq_right h, ← coupled_iff]
    unfold overlap
    grind

variable [Fintype C] [Fintype H]

open Classical in
/-- The full rival score facing the correct class. -/
def opposition (a : C × H → C → H → C × H → Prop)
    (M : C → H → C × H → ℝ) (u : C × H) : ℝ :=
  ∑ d ∈ univ.erase u.1, score a M u d

/-- Diagonal contributions suffice to win even allowing arbitrary other matches. -/
def Decisive (a : C × H → C → H → C × H → Prop) (M : C → H → C × H → ℝ) : Prop :=
  (∀ u : C × H, a u u.1 u.2 u) ∧ ∀ u : C × H, opposition a M u < M u.1 u.2 u

open Classical in
theorem overlap_score (root : C × H) (next : C × H → C × H)
    (hn : ∀ u, (next u).1 ≠ u.1) (M : C → H → C × H → ℝ) (u : C × H) (d : C) :
    score (overlap root next) M u d = score coupled M u d +
      if u ≠ root ∧ d = (next u).1 then M d (next u).2 (next u) else 0 := by
  classical
  have eq : (if u ≠ root ∧ d = (next u).1 then M d (next u).2 (next u) else 0) =
      ∑ j, ∑ e, if u ≠ root ∧ (d, e) = next u ∧ j = next u then M d e j else 0 := by
    symm
    rw [sum_eq_single (next u)]
    · rw [sum_eq_single (next u).2]
      · simp [Prod.ext_iff]
      · intro e _ he
        simp [Prod.ext_iff, he]
      · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [eq]
  unfold score
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h : u ≠ root ∧ (d, e) = next u ∧ j = next u
  · have he := h.2.1
    have hd : d = (next u).1 := congrArg Prod.fst he
    have ht : e = (next u).2 := congrArg Prod.snd he
    have hj := h.2.2
    have ne : next u ≠ u := fun eq' ↦ hn u (congrArg Prod.fst eq')
    simp [overlap, coupled, panel, hj, hd, ht, hn u, ne, h.1]
  · simp [overlap, h]

open Classical in
theorem overlap_opposition (root : C × H) (next : C × H → C × H)
    (hn : ∀ u, (next u).1 ≠ u.1) (M : C → H → C × H → ℝ) (u : C × H) :
    opposition (overlap root next) M u =
      (∑ d ∈ univ.erase u.1, leak M d) +
      (∑ d ∈ univ.erase u.1, ∑ e, M d e u) +
      if u ≠ root then M (next u).1 (next u).2 (next u) else 0 := by
  classical
  rcases u with ⟨c, i⟩
  simp only [opposition, overlap_score root next hn, sum_add_distrib]
  congr 1
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun d hd ↦ by simp [coupled_score, (mem_erase.mp hd).1]
  · rw [sum_eq_single (next (c, i)).1]
    · simp
    · intro d _ hd
      simp [hd]
    · exact fun h ↦ (h (mem_erase.mpr ⟨hn _, mem_univ _⟩)).elim

theorem overlap_wins (root : C × H) (next : C × H → C × H)
    (hn : ∀ u, (next u).1 ≠ u.1) (M : C → H → C × H → ℝ)
    (hall : hits (overlap root next) M = univ) (u : C × H) :
    opposition (overlap root next) M u < M u.1 u.2 u := by
  classical
  rcases u with ⟨c, i⟩
  have win := (mem_filter.mp (show (c, i) ∈ hits (overlap root next) M by
    rw [hall]; exact mem_univ _)).2
  change opposition (overlap root next) M (c, i) < score (overlap root next) M (c, i) c at win
  have ne : c ≠ (next (c, i)).1 := Ne.symm (hn (c, i))
  simpa [overlap_score root next hn, coupled_score, ne] using win

/-- Every non-root observation must be a global row maximizer of a distinct product. -/
theorem overlap_necessary [Fintype R] (root : C × H) (next : C × H → C × H)
    (hn : ∀ u, (next u).1 ≠ u.1)
    (w : R → C → H → ℝ) (x : R → C × H → ℝ)
    (hw : ∀ t d e, 0 ≤ w t d e) (hx : ∀ t j, 0 ≤ x t j)
    (hall : hits (overlap root next) (products w x) = univ) :
    Fintype.card C * Fintype.card H - 1 ≤ Fintype.card R := by
  classical
  let M := products w x
  let : Nonempty (C × H) := ⟨root⟩
  choose p _ hp using fun t ↦ exists_max_image (univ : Finset (C × H))
    (fun z ↦ w t z.1 z.2) univ_nonempty
  have pos : ∀ d e j, 0 ≤ M d e j :=
    fun d e j ↦ sum_nonneg fun t _ ↦ mul_nonneg (hw _ _ _) (hx _ _)
  have nn : ∀ d, 0 ≤ leak M d := by
    intro d
    refine sum_nonneg fun j _ ↦ sum_nonneg fun e _ ↦ ?_
    split
    · exact pos _ _ _
    · exact le_rfl
  have sub : univ.erase root ⊆ univ.image p := by
    rintro ⟨c, i⟩ h
    by_contra miss
    have ne := (mem_erase.mp h).1
    let v := next (c, i)
    have better : leak M c < M v.1 v.2 v := by
      have lr : leak M c ≤ score (overlap root next) M v c := by
        rw [overlap_score root next hn]
        refine le_add_of_le_of_nonneg ?_ ?_
        · have hv : c ≠ v.1 := Ne.symm (hn (c, i))
          rw [show v = (v.1, v.2) from rfl, coupled_score, ite_eq_right hv]
          exact le_add_of_nonneg_right (sum_nonneg fun e _ ↦ pos _ _ _)
        · split
          · exact pos _ _ _
          · exact le_rfl
      exact lt_of_le_of_lt (lr.trans (single_le_sum
        (f := score (overlap root next) M v)
        (fun d _ ↦ score_nonneg _ pos _ d)
        (mem_erase.mpr ⟨Ne.symm (hn (c, i)), mem_univ _⟩)))
        (overlap_wins root next hn M hall v)
    have win := overlap_wins root next hn M hall (c, i)
    rw [overlap_opposition root next hn, ite_eq_left ne] at win
    have low := missed_diagonal w x hw hx p (fun t d e ↦ hp t (d, e) (mem_univ _)) c i miss
    have le : (if ∃ t, (p t).1 = c then leak M c else 0) ≤ leak M c := by
      split
      · exact le_rfl
      · exact nn _
    have extra : 0 ≤ ∑ d ∈ univ.erase c, leak M d := sum_nonneg fun d _ ↦ nn d
    have bound := low.trans (add_le_add_left le _)
    change (∑ d ∈ univ.erase c, leak M d) + (∑ d ∈ univ.erase c, ∑ e, M d e (c, i)) +
      M v.1 v.2 v < M c i (c, i) at win
    change M c i (c, i) ≤ leak M c + ∑ d ∈ univ.erase c, ∑ e, M d e (c, i) at bound
    linarith
  simpa only [card_erase_of_mem (mem_univ root), card_univ, Fintype.card_prod] using
    (card_le_card sub).trans (card_image_le.trans (card_le_univ _))

open Classical in
/-- A depth-two pattern. Targets outside the root class face the root.
Other non-root observations face the bridge. -/
def rival (root bridge u : C × H) : C × H :=
  if u.1 = root.1 then bridge else root

omit [Fintype C] [Fintype H] in
theorem rival_ne {root bridge : C × H} (hb : bridge.1 ≠ root.1) (u : C × H) :
    (rival root bridge u).1 ≠ u.1 := by
  classical
  unfold rival
  split
  · rename_i h
    exact fun h' ↦ hb (h'.trans h)
  · rename_i h
    exact Ne.symm h

/-- Three strictly separated diagonal weights certify full free-table success. -/
theorem overlap_feasible {root bridge : C × H} (hb : bridge.1 ≠ root.1) :
    ∃ M : C → H → C × H → ℝ, (∀ d e j, 0 ≤ M d e j) ∧
      Decisive (overlap root (rival root bridge)) M := by
  classical
  let g : C × H → ℝ := fun z ↦ if z = root then 1 else if z = bridge then 2 else 3
  let M := fun (d : C) (e : H) (j : C × H) ↦ if (d, e) = j then g j else 0
  have hl : ∀ d, leak M d = 0 := by
    intro d
    exact sum_eq_zero fun j _ ↦ sum_eq_zero fun e _ ↦ by
      by_cases h : e = j <;> simp [M, h]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro d e j
    unfold M g
    split_ifs <;> norm_num
  · rintro ⟨c, i⟩
    exact Or.inl (coupled_private.1 c i)
  · intro u
    have hc : ∑ d ∈ univ.erase u.1, ∑ e, M d e u = 0 := by
      refine sum_eq_zero fun d hd ↦ sum_eq_zero fun e _ ↦ ?_
      have ne : (d, e) ≠ u := fun h ↦ (mem_erase.mp hd).1 (congrArg Prod.fst h)
      simp [M, ne]
    rw [overlap_opposition root _ (rival_ne hb), hc, sum_eq_zero fun d _ ↦ hl d]
    have ne : bridge ≠ root := fun h ↦ hb (congrArg Prod.fst h)
    by_cases hu : u = root
    · subst u
      simp [M, g]
    by_cases he : u = bridge
    · subst u
      norm_num [M, g, rival, hb, ne]
    have self : M u.1 u.2 u = 3 := by simp [M, g, hu, he]
    rw [self]
    by_cases hc' : u.1 = root.1 <;> norm_num [M, g, rival, hc', hu, ne]

/-- A chosen matching term is a lower bound on the whole class score. -/
theorem score_term (a : C × H → C → H → C × H → Prop) {M : C → H → C × H → ℝ}
    (hM : ∀ d e j, 0 ≤ M d e j) {u : C × H} {d : C} {e : H} {j : C × H}
    (hit : a u d e j) : M d e j ≤ score a M u d := by
  classical
  have pos : ∀ j' e', 0 ≤ if a u d e' j' then M d e' j' else 0 := by
    intro j' e'
    split
    · exact hM _ _ _
    · exact le_rfl
  refine le_trans ?_ (single_le_sum (fun j' _ ↦ sum_nonneg fun e' _ ↦ pos j' e') (mem_univ j))
  simpa only [ite_eq_left hit] using single_le_sum (fun e' _ ↦ pos j e') (mem_univ e)

theorem decisive_perfect {a : C × H → C → H → C × H → Prop} {M : C → H → C × H → ℝ}
    (h : Decisive a M) (hM : ∀ d e j, 0 ≤ M d e j) : hits a M = univ := by
  classical
  exact eq_univ_of_forall fun u ↦ mem_filter.mpr
    ⟨mem_univ _, lt_of_lt_of_le (h.2 u) (score_term a hM (h.1 u))⟩

/-- A uniform entrywise perturbation can be chosen small enough for all
strict margins. The omitted row itself will use a separate zero-rival argument. -/
theorem margin_slack [Nonempty C] [Nonempty H]
    {a : C × H → C → H → C × H → Prop} {M : C → H → C × H → ℝ}
    (h : Decisive a M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : C → H → C × H → ℝ,
      (∀ d e j, N d e j ≤ M d e j + δ) →
      ∀ u : C × H, opposition a N u < M u.1 u.2 u := by
  classical
  let gap := fun u : C × H ↦ M u.1 u.2 u - opposition a M u
  obtain ⟨z, _, best⟩ := exists_min_image univ gap univ_nonempty
  have pos : 0 < gap z := sub_pos.mpr (h.2 z)
  let K := (Fintype.card C : ℝ) * (Fintype.card (C × H) * (Fintype.card H : ℝ))
  have hk : 0 < K := mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))
  let δ := gap z / (K + 1)
  have den := add_pos hk zero_lt_one
  have hd : 0 < δ := div_pos pos den
  refine ⟨δ, hd, fun N hb u ↦ ?_⟩
  let s := ∑ _j : C × H, ∑ _e : H, δ
  have hs : ∀ d, score a N u d ≤ score a M u d + s := by
    intro d
    unfold score s
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    split
    · exact hb _ _ _
    · simpa using hd.le
  have err : opposition a N u ≤ opposition a M u + K * δ := by
    unfold opposition
    refine (sum_le_sum fun d _ ↦ hs d).trans ?_
    rw [sum_add_distrib]
    refine add_le_add le_rfl ?_
    calc
      _ ≤ ∑ _d : C, s := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hd.le)
      _ = K * δ := by simp [s, K, mul_assoc]
  have eq : (K + 1) * δ = gap z := mul_div_cancel₀ _ den.ne'
  have low : gap z ≤ M u.1 u.2 u - opposition a M u := best u (mem_univ _)
  linarith

/-- Merge a least diagonal into a second row of its class. All rivals of
that observation must miss every rival diagonal, because it was least. -/
theorem decisive_sufficient [Nonempty C] [Nontrivial H]
    {a : C × H → C → H → C × H → Prop} {M : C → H → C × H → ℝ}
    (hM : ∀ d e j, 0 ≤ M d e j) (h : Decisive a M)
    (R : Type*) [Fintype R] (hr : Fintype.card C * Fintype.card H - 1 ≤ Fintype.card R) :
    ∃ (w : R → C → H → ℝ) (x : R → C × H → ℝ),
      (∀ t d e, 0 ≤ w t d e) ∧ (∀ t j, 0 ≤ x t j) ∧ hits a (products w x) = univ := by
  classical
  obtain ⟨δ, hd, slack⟩ := margin_slack h
  let g := fun u : C × H ↦ M u.1 u.2 u
  obtain ⟨z, _, best⟩ := exists_min_image univ g univ_nonempty
  have safe : ∀ d e, d ≠ z.1 → ¬ a z d e (d, e) := by
    intro d e ne hit
    have le : M d e (d, e) ≤ opposition a M z :=
      (score_term a hM hit).trans (single_le_sum (f := score a M z)
        (fun f _ ↦ score_nonneg a hM z f) (mem_erase.mpr ⟨ne, mem_univ _⟩))
    exact (not_lt_of_ge (best (d, e) (mem_univ _))) (le.trans_lt (h.2 z))
  obtain ⟨i, hi⟩ := exists_ne z.2
  let S := univ.erase z
  have size : Fintype.card S ≤ Fintype.card R := by
    simpa [S, card_erase_of_mem, Fintype.card_prod] using hr
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le size
  let v : S := ⟨(z.1, i), mem_erase.mpr ⟨fun e ↦ hi (congrArg Prod.snd e), mem_univ _⟩⟩
  let pick := fun u : C × H ↦ if hu : u ∈ S then b ⟨u, hu⟩ else b v
  have pz : pick z = b v := by simp [pick, S]
  have inj : ∀ u j, u ≠ z → j ≠ z → pick u = pick j → u = j := by
    intro u j hu hj eq
    have um : u ∈ S := mem_erase.mpr ⟨hu, mem_univ _⟩
    have jm : j ∈ S := mem_erase.mpr ⟨hj, mem_univ _⟩
    simp only [pick, dite_eq_left um, dite_eq_left jm] at eq
    exact congrArg Subtype.val (b.injective eq)
  have partner : ∀ u, u ≠ z → pick u = pick z → u = v.val := by
    intro u hu eq
    apply inj u v.val hu (mem_erase.mp v.property).1
    rw [eq, pz]
    simp [pick, v.property]
  have gp : 0 ≤ g v.val := hM _ _ _
  let α := δ / (g v.val + δ)
  have den := add_pos_of_nonneg_of_pos gp hd
  have ap : 0 < α := div_pos hd den
  have al : α ≤ 1 := (div_le_one den).mpr (le_add_of_nonneg_left gp)
  have small : g v.val * α ≤ δ := by
    have eq : (g v.val + δ) * α = δ := mul_div_cancel₀ _ den.ne'
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) ap.le) eq.le
  let W := fun u ↦ if u = z then δ else g u
  let X := fun j ↦ if j = z then α else 1
  let w := fun (t : R) d e ↦ if pick (d, e) = t then W (d, e) else 0
  let x := fun (t : R) j ↦ if pick j = t then X j else 0
  let N := products w x
  have hw : ∀ t d e, 0 ≤ w t d e := by
    intro t d e
    unfold w W
    split_ifs
    · exact hd.le
    · exact hM _ _ _
    · exact le_rfl
  have hx : ∀ t j, 0 ≤ x t j := by
    intro t j
    unfold x X
    split_ifs <;> first | exact ap.le | exact zero_le_one | exact le_rfl
  have nn : ∀ d e j, 0 ≤ N d e j :=
    fun d e j ↦ sum_nonneg fun t _ ↦ mul_nonneg (hw _ _ _) (hx _ _)
  have formula : ∀ (u j : C × H), N u.1 u.2 j =
      if pick j = pick u then W u * X j else 0 := by
    intro u j
    unfold N products
    rw [sum_eq_single (pick u)]
    · by_cases eq : pick j = pick u <;> simp [w, x, eq]
    · intro t _ ht
      simp [w, Ne.symm ht]
    · simp
  have bound : ∀ d e j, N d e j ≤ M d e j + δ := by
    intro d e j
    have add : δ ≤ M d e j + δ := le_add_of_nonneg_left (hM d e j)
    have eqn : N d e j = _ := formula (d, e) j
    rw [eqn]
    split
    · rename_i eq
      by_cases hrow : (d, e) = z
      · refine le_trans ?_ add
        simp only [W, ite_eq_left hrow]
        exact mul_le_of_le_one_right hd.le (by unfold X; split <;> first | exact al | exact le_rfl)
      by_cases hj : j = z
      · subst j
        refine le_trans ?_ add
        simpa [W, X, hrow, ← partner (d, e) hrow eq.symm] using small
      have he := inj j (d, e) hj hrow eq
      subst j
      simpa [W, X, hrow, g] using (show M d e (d, e) ≤ M d e (d, e) + δ from
        le_add_of_nonneg_right hd.le)
    · exact (hM d e j).trans (le_add_of_nonneg_right hd.le)
  refine ⟨w, x, hw, hx, decisive_perfect ⟨h.1, fun u ↦ ?_⟩ nn⟩
  change opposition a N u < N u.1 u.2 u
  by_cases hu : u = z
  · subst u
    have zero : opposition a N z = 0 := by
      refine sum_eq_zero fun d hd' ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun e _ ↦ ?_
      split
      · rename_i hit
        have ne := (mem_erase.mp hd').1
        have row : (d, e) ≠ z := fun eq ↦ ne (congrArg Prod.fst eq)
        have diff : pick j ≠ pick (d, e) := by
          intro eq
          by_cases hj : j = z
          · subst j
            exact ne (congrArg Prod.fst (partner (d, e) row eq.symm))
          · exact safe d e ne ((inj j (d, e) hj row eq) ▸ hit)
        simpa only [ite_eq_right diff] using formula (d, e) j
      · rfl
    rw [zero, formula]
    simpa [W, X] using mul_pos hd ap
  · rw [formula]
    simpa [W, X, hu, g] using slack N bound u

/-- A finite unit-tolerance panel with full free success has an exact recovery
threshold of k m − 1, including equality at the threshold. -/
theorem overlap_exact [Nontrivial H] {root bridge : C × H} (hb : bridge.1 ≠ root.1)
    (R : Type*) [Fintype R] :
    (∃ (w : R → C → H → ℝ) (x : R → C × H → ℝ),
      (∀ t d e, 0 ≤ w t d e) ∧ (∀ t j, 0 ≤ x t j) ∧
        hits (overlap root (rival root bridge)) (products w x) = univ) ↔
      Fintype.card C * Fintype.card H - 1 ≤ Fintype.card R := by
  let : Nonempty C := ⟨root.1⟩
  constructor
  · rintro ⟨w, x, hw, hx, hall⟩
    exact overlap_necessary root _ (rival_ne hb) w x hw hx hall
  · obtain ⟨M, hM, h⟩ := overlap_feasible hb
    exact decisive_sufficient hM h R

/-- In the uniform decision problem, full expected reward is attainable
exactly at and above the same budget. -/
theorem overlap_welfare [Nontrivial H] {root bridge : C × H} (hb : bridge.1 ≠ root.1)
    (R : Type*) [Fintype R] [Nonempty C] :
    (∃ (w : R → C → H → ℝ) (x : R → C × H → ℝ),
      (∀ t d e, 0 ≤ w t d e) ∧ (∀ t j, 0 ≤ x t j) ∧
      FinDist.uniform.expect (reward (overlap root (rival root bridge))
        Prod.fst (fun _ ↦ 1) (products w x)) = 1) ↔
      Fintype.card C * Fintype.card H - 1 ≤ Fintype.card R := by
  have pos : 0 < (Fintype.card C : ℝ) * (Fintype.card H : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have eq : ∀ M : C → H → C × H → ℝ,
      FinDist.uniform.expect (reward (overlap root (rival root bridge))
        Prod.fst (fun _ ↦ 1) M) = 1 ↔ hits (overlap root (rival root bridge)) M = univ := by
    intro M
    rw [hits_value, div_eq_iff pos.ne', one_mul, ← Nat.cast_mul, Nat.cast_inj,
      ← Fintype.card_prod, card_eq_iff_eq_univ]
  simp only [eq]
  exact overlap_exact hb R

end MathEconLib.Examples.Decision.Exemplar
