/-
Copyright (c) 2026 Arthur Freitas Ramos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos
-/
module

public import MathEconLib.Mechanism.AffineMaximizer
public import MathEconLib.Mechanism.CyclicMonotonicity
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Bounds.Lattice
import Mathlib.Tactic.Linarith

/-!
# Roberts' theorem

On the unrestricted quasilinear domain every agent's type is a valuation `vᵢ : A → ℝ` of the
outcomes. Roberts' theorem says that with at least three outcomes, every onto outcome rule that is
weakly monotone on each agent's slice is an affine maximizer: there are nonnegative weights `k`,
not all zero, and outcome constants `C` such that the rule always selects a maximizer of
`Σᵢ kᵢ vᵢ(a) + C(a)`. Since DSIC rules and slice cyclically monotone rules are slice weakly
monotone, both are affine maximizers.

## Proof

1. **Positive association of differences.** If `f v = a` and every agent's advantage of `a` over
   every other outcome strictly increases from `v` to `w`, then `f w = a`
   (`positiveAssociation_of_sliceWeaklyMonotone`). Change one agent at a time and apply weak
   monotonicity on that agent's slice.
2. **Difference sets.** For outcomes `a ≠ b`, `Roberts.diffSet f a b` is the set of vectors
   `(vᵢ(a) - vᵢ(b))ᵢ` at profiles where `f v = a`. Ontoness gives, for each outcome, a threshold
   above which a uniform advantage forces that outcome. Valuations that are very low on the
   remaining outcomes then show:
   * `diffSet f a b` and `diffSet f b a` never sum to a strictly negative vector;
   * for every `α`, either `α ∈ diffSet f a b` or `-α ∈ diffSet f b a`;
   * for distinct `a, b, c`, `diffSet f a b + diffSet f b c` plus any strictly positive vector
     lies in `diffSet f a c`.
3. **Boundary functions.** `Roberts.openDiffSet f a b` is the set of vectors that strictly
   dominate an element of `diffSet f a b`. For each `α`, `Roberts.level f a b α` is the least
   uniform shift `r` such that `α + r` lies in `openDiffSet f a b`. With a third outcome `c` the
   level functions are exactly additive:
   `level f a b (α + γ) = level f a c α + level f c b γ` (`Roberts.level_add`).
4. **Weights and constants.** So `α ↦ level f a b 0 - level f a b α` is additive, monotone and
   sends the all-ones vector to `1`. It is therefore `α ↦ Σᵢ kᵢ αᵢ` for nonnegative weights with
   `Σᵢ kᵢ = 1`, the same for every pair. The values `level f a b 0` are additive along
   `a → c → b`, so they are `C b - C a` for one `C : A → ℝ`. Every difference vector at a profile
   selecting `a` lies in the closure of `openDiffSet f a b`, which gives `f v ∈ argmax`.

The difference sets and the three properties in step 2 are those of the first proof of Lavi,
Mu'alem and Nisan (2009). Steps 3 and 4 replace their separating hyperplane: once the level
functions are additive, monotonicity alone makes them linear, so no separation theorem is needed.

## Main definitions

* `DirectMechanism.Quasilinear.PositiveAssociation f`: positive association of differences.

## Main statements

* `DirectMechanism.Quasilinear.positiveAssociation_of_sliceWeaklyMonotone`: slice weak
  monotonicity implies positive association of differences.
* `DirectMechanism.Quasilinear.isAffineMaximizer_of_sliceWeaklyMonotone`: **Roberts' theorem**.
* `DirectMechanism.Quasilinear.isAffineMaximizer_of_sliceCyclicallyMonotone`: slice cyclically
  monotone onto rules are affine maximizers.
* `DirectMechanism.Quasilinear.isAffineMaximizer_of_isDSIC`: onto DSIC rules are affine
  maximizers.

## References

* Kevin Roberts (1979), *The characterization of implementable choice rules*, in J.-J. Laffont
  (ed.), *Aggregation and Revelation of Preferences*, North-Holland, 321–348.
* Ron Lavi, Ahuva Mu'alem and Noam Nisan (2009), *Two simplified proofs for Roberts' theorem*,
  *Social Choice and Welfare* **32**(3), 407–423.
  [DOI: 10.1007/s00355-008-0331-y](https://doi.org/10.1007/s00355-008-0331-y).

## Tags

mechanism design, Roberts' theorem, affine maximizer, weak monotonicity, dominant-strategy
incentive compatibility, quasilinear utility
-/

@[expose] public section

namespace MathEconLib.Mechanism.DirectMechanism.Quasilinear

variable {I A : Type*}

/-- Positive association of differences: if `f v = a` and, from `v` to `w`, every agent's
advantage of `a` over every other outcome strictly increases, then `f w = a`. -/
def PositiveAssociation (f : (I → A → ℝ) → A) : Prop :=
  ∀ v w : I → A → ℝ, (∀ i d, d ≠ f v → v i (f v) - v i d < w i (f v) - w i d) → f w = f v

theorem PositiveAssociation.eq {f : (I → A → ℝ) → A} (h : PositiveAssociation f)
    {v w : I → A → ℝ} {a : A} (hv : f v = a)
    (hw : ∀ i d, d ≠ a → v i a - v i d < w i a - w i d) : f w = a := by
  subst hv
  exact h v w hw

/-- **Weak monotonicity implies positive association of differences.** Change one agent's report
at a time: by weak monotonicity on that agent's slice, an outcome other than `a` cannot appear. -/
theorem positiveAssociation_of_sliceWeaklyMonotone [Finite I] [DecidableEq I] {f : (I → A → ℝ) → A}
    (hmon : SliceWeaklyMonotone (fun _ (t : A → ℝ) a ↦ t a) f) : PositiveAssociation f := by
  classical
  have := Fintype.ofFinite I
  intro v w hvw
  let hyb : Finset I → I → A → ℝ := fun S i ↦ if i ∈ S then w i else v i
  suffices h : ∀ S, f (hyb S) = f v by simpa [hyb] using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [hyb]
  | insert j S hj ih =>
    have hupd : hyb (insert j S) = Function.update (hyb S) j (w j) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [hyb]
      · simp [hyb, hi]
    rw [hupd]
    by_contra hne
    have hW := (weaklyMonotone_iff _ _).1 (hmon j (hyb S)) (v j) (w j)
    have hself : Function.update (hyb S) j (v j) = hyb S := by
      rw [Function.update_eq_iff]
      exact ⟨by simp [hyb, hj], fun _ _ ↦ rfl⟩
    simp only [hself, ih] at hW
    have := hvw j _ hne
    linarith

namespace Roberts

variable {f : (I → A → ℝ) → A}

section Bounds

/-- Finitely many reals have a common upper bound. -/
theorem exists_forall_le [Finite I] [Finite A] (X : I → A → ℝ) : ∃ M, ∀ i d, X i d ≤ M := by
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove (Set.toFinite (Set.range (Function.uncurry X)))
  exact ⟨M, fun i d ↦ hM ⟨(i, d), rfl⟩⟩

/-- Finitely many reals have a common upper bound. -/
theorem exists_forall_le' [Finite I] (X : I → ℝ) : ∃ M, ∀ i, X i ≤ M := by
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove (Set.toFinite (Set.range X))
  exact ⟨M, fun i ↦ hM ⟨i, rfl⟩⟩

/-- Finitely many positive reals have a common positive lower bound. -/
theorem exists_pos_lt [Finite I] {δ : I → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ ε, 0 < ε ∧ ∀ i, ε < δ i := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, one_pos, fun i ↦ isEmptyElim i⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min δ
    exact ⟨δ j / 2, by linarith [hδ j], fun i ↦ by linarith [hj i, hδ j]⟩

end Bounds

section Thresholds

variable [Finite I] [Finite A] (hpad : PositiveAssociation f) (hf : Function.Surjective f)
include hpad hf

/-- By ontoness, a large enough uniform advantage of `x` over every other outcome forces `x`. -/
theorem exists_threshold (x : A) :
    ∃ D, ∀ w : I → A → ℝ, (∀ i d, d ≠ x → D < w i x - w i d) → f w = x := by
  obtain ⟨u, hu⟩ := hf x
  obtain ⟨D, hD⟩ := exists_forall_le fun i d ↦ u i x - u i d
  exact ⟨D, fun w hw ↦ hpad.eq hu fun i d hd ↦ (hD i d).trans_lt (hw i d hd)⟩

/-- If the outcomes outside `H` are valued low enough, the rule selects an outcome in `H`. -/
theorem exists_mem_of_low [DecidableEq A] (H : Finset A) {x : A} (hx : x ∈ H)
    (g : I → A → ℝ) : ∃ M, f (fun i d ↦ if d ∈ H then g i d else -M) ∈ H := by
  obtain ⟨D, hD⟩ := exists_threshold hpad hf x
  obtain ⟨B, hB⟩ := exists_forall_le fun i d ↦ |g i d|
  refine ⟨B + |D| + 2, ?_⟩
  set v : I → A → ℝ := fun i d ↦ if d ∈ H then g i d else -(B + |D| + 2)
  by_contra hc
  set c := f v with hcdef
  have hcx : c ≠ x := fun h ↦ hc (h ▸ hx)
  let w : I → A → ℝ := fun i d ↦ if d = x then D + 2 else if d = c then 1 else 0
  have hwx : f w = x := hD w fun i d hd ↦ by
    have : w i d ≤ 1 := by simp only [w, hd, ↓reduceIte]; split_ifs <;> norm_num
    have hx' : w i x = D + 2 := by simp [w]
    linarith
  have hwc : f w = c := hpad.eq hcdef.symm fun i d hd ↦ by
    have hvc : v i c = -(B + |D| + 2) := by simp [v, hc]
    have hwc' : w i c = 1 := by simp [w, hcx]
    rw [hvc, hwc']
    by_cases hdx : d = x
    · subst hdx
      have h1 : v i d = g i d := by simp [v, hx]
      have h2 : w i d = D + 2 := by simp [w]
      rw [h1, h2]
      linarith [le_abs_self D, neg_le_abs (g i d), hB i d]
    · have h2 : w i d = 0 := by simp [w, hdx, hd]
      rw [h2]
      by_cases hdH : d ∈ H
      · have h1 : v i d = g i d := by simp [v, hdH]
        rw [h1]
        linarith [neg_abs_le (g i d), hB i d, abs_nonneg D]
      · have h1 : v i d = -(B + |D| + 2) := by simp [v, hdH]
        rw [h1]
        norm_num
  exact hcx (hwc.symm.trans hwx)

end Thresholds

/-- The difference vectors `(vᵢ(a) - vᵢ(b))ᵢ` at profiles where `f` selects `a`. -/
def diffSet (f : (I → A → ℝ) → A) (a b : A) : Set (I → ℝ) :=
  {α | ∃ v, f v = a ∧ ∀ i, v i a - v i b = α i}

section DiffSet

variable [Finite I] [Finite A] (hpad : PositiveAssociation f) (hf : Function.Surjective f)
include hpad

/-- The difference sets of `(a, b)` and `(b, a)` never sum to a strictly negative vector:
otherwise one profile would strictly improve both on a profile selecting `a` and on a profile
selecting `b`. -/
theorem not_forall_add_neg {a b : A} (hab : a ≠ b) {α γ : I → ℝ} (hα : α ∈ diffSet f a b)
    (hγ : γ ∈ diffSet f b a) : ¬ ∀ i, α i + γ i < 0 := by
  classical
  intro hneg
  obtain ⟨u, hu, huα⟩ := hα
  obtain ⟨u', hu', huγ⟩ := hγ
  let t : I → ℝ := fun i ↦ (α i - γ i) / 2
  obtain ⟨B, hB⟩ := exists_forall_le fun i d ↦ |u i a - u i d| + |u' i b - u' i d| + |t i|
  let w : I → A → ℝ := fun i d ↦ if d = a then t i else if d = b then 0 else -(B + 1)
  have hwa' : ∀ i, w i a = t i := fun i ↦ by simp [w]
  have hwb' : ∀ i, w i b = 0 := fun i ↦ by simp [w, hab.symm]
  have hwd : ∀ i d, d ≠ a → d ≠ b → w i d = -(B + 1) := fun i d hda hdb ↦ by simp [w, hda, hdb]
  have hwa : f w = a := hpad.eq hu fun i d hd ↦ by
    rw [hwa' i]
    by_cases hdb : d = b
    · subst hdb
      rw [hwb' i, huα i]
      simp only [t]
      linarith [hneg i]
    · rw [hwd i d hd hdb]
      linarith [hB i d, le_abs_self (u i a - u i d), neg_abs_le (t i),
        abs_nonneg (u' i b - u' i d)]
  have hwb : f w = b := hpad.eq hu' fun i d hd ↦ by
    rw [hwb' i]
    by_cases hda : d = a
    · subst hda
      rw [hwa' i, huγ i]
      simp only [t]
      linarith [hneg i]
    · rw [hwd i d hda hd]
      linarith [hB i d, le_abs_self (u' i b - u' i d), abs_nonneg (u i a - u i d),
        abs_nonneg (t i)]
  exact hab (hwa.symm.trans hwb)

include hf

/-- Every vector or its negative is a difference vector, for the pair in one order or the
other. -/
theorem mem_or_neg_mem {a b : A} (hab : a ≠ b) (y : I → ℝ) :
    y ∈ diffSet f a b ∨ (fun i ↦ -y i) ∈ diffSet f b a := by
  classical
  obtain ⟨M, hM⟩ := exists_mem_of_low hpad hf {a, b} (Finset.mem_insert_self a {b})
    fun i d ↦ if d = a then y i else 0
  set v : I → A → ℝ := fun i d ↦ if d ∈ ({a, b} : Finset A) then
    (if d = a then y i else 0) else -M
  have hb : b ∈ ({a, b} : Finset A) := by simp
  rcases Finset.mem_insert.1 hM with h | h
  · exact Or.inl ⟨v, h, fun i ↦ by simp [v, hab.symm]⟩
  · exact Or.inr ⟨v, Finset.mem_singleton.1 h, fun i ↦ by simp [v, hab.symm]⟩

/-- Difference vectors add along `a → b → c`, up to any strictly positive vector. -/
theorem add_mem {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {α β η : I → ℝ}
    (hα : α ∈ diffSet f a b) (hβ : β ∈ diffSet f b c) (hη : ∀ i, 0 < η i) :
    (fun i ↦ α i + β i + η i) ∈ diffSet f a c := by
  classical
  obtain ⟨M, hM⟩ := exists_mem_of_low hpad hf {a, b, c} (Finset.mem_insert_self a {b, c})
    fun i d ↦ if d = a then α i + β i + η i else if d = b then β i + η i / 2 else 0
  set v : I → A → ℝ := fun i d ↦ if d ∈ ({a, b, c} : Finset A) then
    (if d = a then α i + β i + η i else if d = b then β i + η i / 2 else 0) else -M
  have hva : ∀ i, v i a = α i + β i + η i := fun i ↦ by simp [v]
  have hvb : ∀ i, v i b = β i + η i / 2 := fun i ↦ by simp [v, hab.symm]
  have hvc : ∀ i, v i c = 0 := fun i ↦ by simp [v, hac.symm, hbc.symm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with h | h | h
  · exact ⟨v, h, fun i ↦ by rw [hva, hvc, sub_zero]⟩
  · exfalso
    refine not_forall_add_neg hpad hab hα ⟨v, h, fun i ↦ rfl⟩ fun i ↦ ?_
    rw [hva, hvb]
    linarith [hη i]
  · exfalso
    refine not_forall_add_neg hpad hbc hβ ⟨v, h, fun i ↦ rfl⟩ fun i ↦ ?_
    rw [hvb, hvc]
    linarith [hη i]

end DiffSet

/-- The vectors that strictly dominate some difference vector of `(a, b)`. -/
def openDiffSet (f : (I → A → ℝ) → A) (a b : A) : Set (I → ℝ) :=
  {α | ∃ p ∈ diffSet f a b, ∀ i, p i < α i}

section OpenDiffSet

theorem openDiffSet_mono {a b : A} {α β : I → ℝ} (hα : α ∈ openDiffSet f a b)
    (hle : ∀ i, α i ≤ β i) : β ∈ openDiffSet f a b := by
  obtain ⟨p, hp, hpα⟩ := hα
  exact ⟨p, hp, fun i ↦ (hpα i).trans_le (hle i)⟩

theorem exists_sub_mem_openDiffSet [Finite I] {a b : A} {α : I → ℝ}
    (hα : α ∈ openDiffSet f a b) : ∃ ε, 0 < ε ∧ (fun i ↦ α i - ε) ∈ openDiffSet f a b := by
  obtain ⟨p, hp, hpα⟩ := hα
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_lt (δ := fun i ↦ α i - p i) fun i ↦ sub_pos.2 (hpα i)
  exact ⟨ε, hε, p, hp, fun i ↦ by linarith [hεlt i]⟩

end OpenDiffSet

/-- The uniform shifts `r` that move `α` into `openDiffSet f a b`. -/
def shifts (f : (I → A → ℝ) → A) (a b : A) (α : I → ℝ) : Set ℝ :=
  {r | (fun i ↦ α i + r) ∈ openDiffSet f a b}

/-- The least uniform shift that moves `α` into `openDiffSet f a b`. -/
noncomputable def level (f : (I → A → ℝ) → A) (a b : A) (α : I → ℝ) : ℝ :=
  sInf (shifts f a b α)

section Level

variable [Finite I] [Finite A] (hpad : PositiveAssociation f) (hf : Function.Surjective f)
include hpad hf

theorem shifts_nonempty {a b : A} (hab : a ≠ b) (α : I → ℝ) : (shifts f a b α).Nonempty := by
  classical
  obtain ⟨D, hD⟩ := exists_threshold hpad hf a
  obtain ⟨B, hB⟩ := exists_forall_le' fun i ↦ -α i
  let w : I → A → ℝ := fun i d ↦ if d = a then D + 1 else 0
  have hw : f w = a := hD w fun i d hd ↦ by simp [w, hd]
  refine ⟨D + 2 + B, fun _ ↦ D + 1, ⟨w, hw, fun i ↦ by simp [w, hab.symm]⟩, fun i ↦ ?_⟩
  linarith [hB i]

theorem shifts_bddBelow {a b : A} (hab : a ≠ b) (α : I → ℝ) : BddBelow (shifts f a b α) := by
  classical
  obtain ⟨D, hD⟩ := exists_threshold hpad hf b
  obtain ⟨B, hB⟩ := exists_forall_le' fun i ↦ α i
  let w : I → A → ℝ := fun i d ↦ if d = b then D + 1 else 0
  have hw : f w = b := hD w fun i d hd ↦ by simp [w, hd]
  have hq : (fun _ ↦ D + 1) ∈ diffSet f b a := ⟨w, hw, fun i ↦ by simp [w, hab]⟩
  refine ⟨-D - 1 - B, fun r ⟨p, hp, hpr⟩ ↦ ?_⟩
  by_contra hlt
  refine not_forall_add_neg hpad hab hp hq fun i ↦ ?_
  linarith [hpr i, hB i]

/-- `α + r` lies in `openDiffSet f a b` exactly when `r` exceeds the level of `α`. -/
theorem shift_mem_iff {a b : A} (hab : a ≠ b) (α : I → ℝ) (r : ℝ) :
    (fun i ↦ α i + r) ∈ openDiffSet f a b ↔ level f a b α < r := by
  constructor
  · intro h
    obtain ⟨ε, hε, hmem⟩ := exists_sub_mem_openDiffSet h
    have : r - ε ∈ shifts f a b α := by
      simpa only [shifts, Set.mem_ofPred_eq, add_sub_assoc] using hmem
    exact (csInf_le (shifts_bddBelow hpad hf hab α) this).trans_lt (by linarith)
  · intro h
    obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt (shifts_nonempty hpad hf hab α) h
    exact openDiffSet_mono hs fun i ↦ by linarith

theorem mem_openDiffSet_iff {a b : A} (hab : a ≠ b) (α : I → ℝ) :
    α ∈ openDiffSet f a b ↔ level f a b α < 0 := by
  simpa using shift_mem_iff hpad hf hab α 0

theorem level_add_const {a b : A} (hab : a ≠ b) (α : I → ℝ) (s : ℝ) :
    level f a b (fun i ↦ α i + s) = level f a b α - s := by
  refine eq_of_forall_gt_iff fun r ↦ ?_
  rw [← shift_mem_iff hpad hf hab, sub_lt_iff_lt_add, ← shift_mem_iff hpad hf hab]
  simp only [add_assoc, add_comm s]

theorem level_anti {a b : A} (hab : a ≠ b) {α β : I → ℝ} (hle : ∀ i, α i ≤ β i) :
    level f a b β ≤ level f a b α :=
  le_of_forall_gt fun r hr ↦ (shift_mem_iff hpad hf hab β r).1 <|
    openDiffSet_mono ((shift_mem_iff hpad hf hab α r).2 hr) fun i ↦ by linarith [hle i]

/-- **Translation.** If `β` lies on the boundary of `openDiffSet f c b`, translating by `β` maps
`openDiffSet f a c` onto `openDiffSet f a b`. -/
theorem mem_openDiffSet_iff_add {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {β : I → ℝ} (hβ : ∀ δ : I → ℝ, (∀ i, 0 < δ i) → (fun i ↦ β i + δ i) ∈ openDiffSet f c b)
    (hβ' : β ∉ openDiffSet f c b) (x : I → ℝ) :
    x ∈ openDiffSet f a c ↔ (fun i ↦ x i + β i) ∈ openDiffSet f a b := by
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨q, hq, hqβ⟩ := hβ (fun i ↦ (x i - p i) / 2) fun i ↦ by linarith [hpx i]
    refine ⟨_, add_mem hpad hf hac hbc.symm hab hp hq (η := fun i ↦ (x i - p i) / 2)
      fun i ↦ by linarith [hpx i], fun i ↦ ?_⟩
    linarith [hqβ i]
  · rintro ⟨p, hp, hpx⟩
    rcases mem_or_neg_mem hpad hf hac (fun i ↦ x i - (x i + β i - p i) / 2) with h | h
    · exact ⟨_, h, fun i ↦ by linarith [hpx i]⟩
    · exfalso
      refine hβ' ⟨_, add_mem hpad hf hac.symm hab hbc.symm h hp
        (η := fun i ↦ (x i + β i - p i) / 4) fun i ↦ by linarith [hpx i], fun i ↦ ?_⟩
      linarith [hpx i]

/-- **Additivity of levels** along `a → c → b`. -/
theorem level_add {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (α γ : I → ℝ) :
    level f a b (α + γ) = level f a c α + level f c b γ := by
  set β : I → ℝ := fun i ↦ γ i + level f c b γ
  have hβ : ∀ δ : I → ℝ, (∀ i, 0 < δ i) → (fun i ↦ β i + δ i) ∈ openDiffSet f c b := by
    intro δ hδ
    obtain ⟨ε, hε, hεδ⟩ := exists_pos_lt hδ
    refine openDiffSet_mono ((shift_mem_iff hpad hf hbc.symm γ (level f c b γ + ε)).2
      (by linarith)) fun i ↦ ?_
    simp only [β]
    linarith [hεδ i]
  have hβ' : β ∉ openDiffSet f c b := fun h ↦
    lt_irrefl _ ((shift_mem_iff hpad hf hbc.symm γ _).1 h)
  refine eq_of_forall_gt_iff fun r ↦ ?_
  rw [← shift_mem_iff hpad hf hab, ← lt_sub_iff_add_lt, ← shift_mem_iff hpad hf hac,
    mem_openDiffSet_iff_add hpad hf hab hbc hac hβ hβ']
  constructor <;> intro h <;> convert h using 2 <;> simp only [β, Pi.add_apply] <;> ring

end Level

section Linear

/-- A monotone additive function on `ℝ` is multiplication by its value at `1`. -/
theorem eq_mul_of_add_of_monotone {h : ℝ → ℝ} (hadd : ∀ s t, h (s + t) = h s + h t)
    (hmono : Monotone h) (t : ℝ) : h t = t * h 1 := by
  let H : ℝ →+ ℝ := AddMonoidHom.mk' h hadd
  have hq : ∀ q : ℚ, h q = q * h 1 := fun q ↦ by
    have := map_ratCast_smul H ℝ ℝ q 1
    simpa [H] using this
  have h0 : h 0 = 0 := by simpa using hadd 0 0
  have hc : 0 ≤ h 1 := h0 ▸ hmono zero_le_one
  rcases hc.lt_or_eq with hc | hc
  · refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((lt_div_iff₀ hc).2 hlt)
      have := hmono hq1.le
      rw [hq] at this
      have := (lt_div_iff₀ hc).1 hq2
      linarith
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((div_lt_iff₀ hc).2 hlt)
      have := hmono hq2.le
      rw [hq] at this
      have := (div_lt_iff₀ hc).1 hq1
      linarith
  · rw [← hc, mul_zero]
    obtain ⟨q₁, hq₁⟩ := exists_rat_lt t
    obtain ⟨q₂, hq₂⟩ := exists_rat_gt t
    have h1 := hmono hq₁.le
    have h2 := hmono hq₂.le
    rw [hq, ← hc, mul_zero] at h1 h2
    exact le_antisymm h2 h1

/-- A monotone additive function on `I → ℝ` is a nonnegative weighted sum. -/
theorem exists_weights [Fintype I] {L : (I → ℝ) → ℝ}
    (hadd : ∀ α γ, L (α + γ) = L α + L γ) (hmono : ∀ α β : I → ℝ, (∀ i, α i ≤ β i) → L α ≤ L β) :
    ∃ k : I → ℝ, 0 ≤ k ∧ ∀ α, L α = ∑ i, k i * α i := by
  classical
  let H : (I → ℝ) →+ ℝ := AddMonoidHom.mk' L hadd
  have h0 : L 0 = 0 := by simpa using hadd 0 0
  have hsingle : ∀ i t, L (Pi.single i t) = t * L (Pi.single i 1) := fun i t ↦
    eq_mul_of_add_of_monotone (h := fun t ↦ L (Pi.single i t))
      (fun s t ↦ by simpa [Pi.single_add] using hadd (Pi.single i s) (Pi.single i t))
      (fun s t hst ↦ hmono _ _ fun j ↦ by
        by_cases hj : j = i
        · subst hj
          simpa using hst
        · simp [hj]) t
  refine ⟨fun i ↦ L (Pi.single i 1), fun i ↦ ?_, fun α ↦ ?_⟩
  · have := hmono 0 (Pi.single i 1) fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    simpa [h0] using this
  · have : L α = H (∑ i, Pi.single i (α i)) := by rw [Finset.univ_sum_single]; rfl
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change L (Pi.single i (α i)) = _
      rw [hsingle, mul_comm]

end Linear

end Roberts

open Roberts

variable [Fintype I] [DecidableEq I]

/-- **Roberts' theorem.** On the unrestricted quasilinear domain with at least three outcomes,
every onto outcome rule that is weakly monotone on each agent's slice is an affine maximizer. -/
theorem isAffineMaximizer_of_sliceWeaklyMonotone [Finite A] (hA : 2 < Nat.card A)
    {f : (I → A → ℝ) → A} (hf : Function.Surjective f)
    (hmon : SliceWeaklyMonotone (fun _ (t : A → ℝ) a ↦ t a) f) : IsAffineMaximizer f := by
  classical
  have hpad := positiveAssociation_of_sliceWeaklyMonotone hmon
  have hthird : ∀ x y : A, ∃ z, z ≠ x ∧ z ≠ y := by
    intro x y
    by_contra h
    push Not at h
    have := Fintype.ofFinite A
    have hsub : (Finset.univ : Finset A) ⊆ {x, y} := fun z _ ↦ by
      by_cases hz : z = x
      · simp [hz]
      · simp [h z hz]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
    omega
  have hpos : 0 < Nat.card A := by omega
  have : Nonempty A := (Nat.card_pos_iff.1 hpos).1
  obtain a₀ : A := Classical.arbitrary A
  obtain ⟨b₀, hb₀, -⟩ := hthird a₀ a₀
  -- The common linear part of every level function.
  have hsame : ∀ {a b c : A}, a ≠ b → b ≠ c → a ≠ c → ∀ α : I → ℝ,
      level f a b α - level f a b 0 = level f a c α - level f a c 0 ∧
        level f a b α - level f a b 0 = level f c b α - level f c b 0 := by
    intro a b c hab hbc hac α
    have h1 := level_add hpad hf hab hbc hac α 0
    have h2 := level_add hpad hf hab hbc hac 0 α
    have h3 := level_add hpad hf hab hbc hac 0 0
    simp only [add_zero, zero_add] at h1 h2 h3
    constructor <;> linarith
  have hall : ∀ {x y : A}, x ≠ y → ∀ α : I → ℝ,
      level f x y α - level f x y 0 = level f a₀ b₀ α - level f a₀ b₀ 0 := by
    have hfirst : ∀ {y : A}, a₀ ≠ y → ∀ α : I → ℝ,
        level f a₀ y α - level f a₀ y 0 = level f a₀ b₀ α - level f a₀ b₀ 0 := by
      intro y hy α
      by_cases hyb : y = b₀
      · subst hyb
        rfl
      · exact ((hsame hb₀.symm (Ne.symm hyb) hy) α).1.symm
    intro x y hxy α
    by_cases hx : x = a₀
    · subst hx
      exact hfirst hxy α
    by_cases hy : y = a₀
    · rw [hy] at hxy ⊢
      obtain ⟨c, hcx, hca⟩ := hthird x a₀
      rw [(hsame hxy (Ne.symm hca) (Ne.symm hcx) α).1,
        ← (hsame (Ne.symm hca) hcx (Ne.symm hxy) α).2]
      exact hfirst (Ne.symm hca) α
    · rw [← (hsame (Ne.symm hy) (Ne.symm hxy) (Ne.symm hx) α).2]
      exact hfirst (Ne.symm hy) α
  -- The weights.
  set L : (I → ℝ) → ℝ := fun α ↦ level f a₀ b₀ 0 - level f a₀ b₀ α
  obtain ⟨c₀, hc₀a, hc₀b⟩ := hthird a₀ b₀
  have hLadd : ∀ α γ, L (α + γ) = L α + L γ := by
    intro α γ
    have := hsame hb₀.symm (Ne.symm hc₀b) (Ne.symm hc₀a)
    have h := level_add hpad hf hb₀.symm (Ne.symm hc₀b) (Ne.symm hc₀a) α γ
    have h1 := (this α).1
    have h2 := (this γ).2
    have h3 := level_add hpad hf hb₀.symm (Ne.symm hc₀b) (Ne.symm hc₀a) 0 0
    simp only [add_zero] at h3
    simp only [L]
    linarith
  have hLmono : ∀ α β : I → ℝ, (∀ i, α i ≤ β i) → L α ≤ L β := fun α β hle ↦ by
    simp only [L]
    linarith [level_anti hpad hf hb₀.symm hle]
  obtain ⟨k, hk, hkL⟩ := exists_weights hLadd hLmono
  have hksum : ∑ i, k i = 1 := by
    have := level_add_const hpad hf hb₀.symm 0 1
    have hL1 : L (fun _ ↦ 1) = 1 := by
      simp only [L]
      simp only [Pi.zero_apply, zero_add] at this
      rw [this]
      ring
    rw [hkL] at hL1
    simpa using hL1
  -- The constants.
  set θ : A → A → ℝ := fun x y ↦ level f x y 0
  have htri : ∀ {a b c : A}, a ≠ b → b ≠ c → a ≠ c → θ a b = θ a c + θ c b := by
    intro a b c hab hbc hac
    simpa [θ] using level_add hpad hf hab hbc hac 0 0
  have hanti : ∀ {x y : A}, x ≠ y → θ y x = -θ x y := by
    intro x y hxy
    obtain ⟨c, hcx, hcy⟩ := hthird x y
    have h1 := htri (Ne.symm hcx) hcy hxy
    have h2 := htri (Ne.symm hcy) hcx (Ne.symm hxy)
    linarith
  set C : A → ℝ := fun x ↦ if x = a₀ then 0 else θ a₀ x
  have hθC : ∀ {x y : A}, x ≠ y → θ x y = C y - C x := by
    intro x y hxy
    by_cases hx : x = a₀
    · subst hx
      simp [C, Ne.symm hxy]
    by_cases hy : y = a₀
    · subst hy
      simp [C, hx, hanti (Ne.symm hx)]
    · simp only [C, hx, hy, ↓reduceIte]
      linarith [htri (Ne.symm hy) (Ne.symm hxy) (Ne.symm hx)]
  have hlevel : ∀ {x y : A}, x ≠ y → ∀ α : I → ℝ,
      level f x y α = θ x y - ∑ i, k i * α i := by
    intro x y hxy α
    have := hall hxy α
    have hL := hkL α
    simp only [L] at hL
    simp only [θ]
    linarith
  refine ⟨k, C, hk, fun h0 ↦ by simp [h0] at hksum, fun v ↦ isMaxOn_univ_iff.2 fun b ↦ ?_⟩
  by_cases hb : b = f v
  · rw [hb]
  set a := f v
  have hab : a ≠ b := Ne.symm hb
  set α : I → ℝ := fun i ↦ v i a - v i b
  have hα : ∀ ε, 0 < ε → θ a b - (∑ i, k i * α i) - ε < 0 := by
    intro ε hε
    have hmem : (fun i ↦ α i + ε) ∈ openDiffSet f a b :=
      ⟨α, ⟨v, rfl, fun i ↦ rfl⟩, fun i ↦ by linarith⟩
    rw [mem_openDiffSet_iff hpad hf hab, hlevel hab] at hmem
    have : ∑ i, k i * (α i + ε) = ∑ i, k i * α i + ε := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hksum, one_mul]
    linarith
  have hge : θ a b ≤ ∑ i, k i * α i := le_of_forall_pos_lt_add fun ε hε ↦ by
    linarith [hα ε hε]
  rw [hθC hab] at hge
  simp only [affineWelfare, α, mul_sub, Finset.sum_sub_distrib] at hge ⊢
  linarith

/-- Onto slice cyclically monotone rules are affine maximizers. -/
theorem isAffineMaximizer_of_sliceCyclicallyMonotone [Finite A] (hA : 2 < Nat.card A)
    {f : (I → A → ℝ) → A} (hf : Function.Surjective f)
    (hcm : SliceCyclicallyMonotone (fun _ (t : A → ℝ) a ↦ t a) f) : IsAffineMaximizer f :=
  isAffineMaximizer_of_sliceWeaklyMonotone hA hf hcm.sliceWeaklyMonotone

/-- Onto DSIC rules on the unrestricted domain are affine maximizers. -/
theorem isAffineMaximizer_of_isDSIC [Finite A] (hA : 2 < Nat.card A)
    {M : DirectMechanism I (fun _ ↦ A → ℝ) A} (hf : Function.Surjective M.outcome)
    (hM : IsDSIC (.ofPrivate fun _ t a ↦ t a) M) : IsAffineMaximizer M.outcome :=
  isAffineMaximizer_of_sliceWeaklyMonotone hA hf hM.sliceWeaklyMonotone

end MathEconLib.Mechanism.DirectMechanism.Quasilinear

end
