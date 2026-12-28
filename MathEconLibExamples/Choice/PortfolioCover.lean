/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.ActivityPortfolio
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Fixed-cost portfolios and weighted set cover

Pay once for access to each selected column, independently of its operating scale.
Compress a possibly infinite family of obligations by recording which projects
can meet each one. This classical construction need not be efficient.
Conversely, delivery constraints realize arbitrary finite coverage systems.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.PortfolioCover

open Optimization.FiniteLP Finset ActivityPortfolio

variable {J W X : Type*}

/-- Every obligation has a selected provider. -/
def CoversAll (U : Finset W) (hits : J → W → Prop) (s : Finset J) : Prop :=
  ∀ w ∈ U, ∃ j ∈ s, hits j w

/-- Total setup bill, including selected projects run at zero scale. -/
def bill (f : J → ℝ) (s : Finset J) : ℝ := ∑ j ∈ s, f j

/-- A lower bound on every cover bill. Assign nonnegative values to obligations
so each project's total covered value fits its charge. Equality certifies
optimality, though such tight values need not exist for indivisible projects. -/
theorem value_le_bill {U : Finset W} {hits : J → W → Prop} [∀ j w, Decidable (hits j w)]
    {s : Finset J} (h : CoversAll U hits s) (f : J → ℝ) (v : W → ℝ)
    (hv : ∀ w ∈ U, 0 ≤ v w)
    (hf : ∀ j ∈ s, (∑ w ∈ U, if hits j w then v w else 0) ≤ f j) :
    (∑ w ∈ U, v w) ≤ bill f s := by
  calc
    _ ≤ ∑ w ∈ U, ∑ j ∈ s, if hits j w then v w else 0 := by
      apply sum_le_sum
      intro w hw
      obtain ⟨j, hj, he⟩ := h w hw
      calc
        v w = (if hits j w then v w else 0) := by simp [he]
        _ ≤ _ := single_le_sum (f := fun k => if hits k w then v w else 0)
          (fun k _ => by split; exacts [hv w hw, le_rfl]) hj
    _ ≤ _ := by rw [sum_comm]; exact sum_le_sum hf

/-- Realized provider sets, retaining the empty set if an obligation is impossible. -/
def patterns (m : Finset J) (P : X → Prop) (E : J → X → Prop) : Finset (Finset J) := by
  classical
  exact m.powerset.filter fun T => ∃ x, P x ∧ ∀ j ∈ m, (j ∈ T ↔ E j x)

theorem card_patterns_le (m : Finset J) (P : X → Prop) (E : J → X → Prop) :
    (patterns m P E).card ≤ 2 ^ m.card := by
  classical
  rw [← card_powerset]
  exact card_le_card (filter_subset _ _)

/-- No finiteness assumption on the underlying states. -/
theorem patterns_iff {m s : Finset J} (hs : s ⊆ m) (P : X → Prop) (E : J → X → Prop) :
    CoversAll (patterns m P E) (fun j T => j ∈ T) s ↔
      ∀ x, P x → ∃ j ∈ s, E j x := by
  classical
  unfold patterns
  constructor
  · intro h x hx
    obtain ⟨j, hj, he⟩ := h (m.filter fun j => E j x) (mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), x, hx, fun j hj => by simp [hj]⟩)
    exact ⟨j, hj, (mem_filter.mp he).2⟩
  · intro h T hT
    obtain ⟨_, x, hx, ht⟩ := mem_filter.mp hT
    obtain ⟨j, hj, he⟩ := h x hx
    exact ⟨j, hj, (ht j (hs hj)).mpr he⟩

section Prices

variable {R I : Type*} [Fintype R] [Fintype I]
  {A : Matrix R I ℝ} {b : R → ℝ} {c x : I → ℝ} {D : Matrix R J ℝ}
  {d : J → ℝ} {t : ℝ} {m s : Finset J}

/-- One obligation for each distinct way a low-bill incumbent price can
underprice projects in the menu. -/
def obligations (A : Matrix R I ℝ) (b : R → ℝ) (c : I → ℝ)
    (D : Matrix R J ℝ) (d : J → ℝ) (t : ℝ) (m : Finset J) : Finset (Finset J) :=
  patterns m (fun p => Covers A c p ∧ dotProduct b p ≤ t)
    (fun j p => D.transpose.mulVec p j < d j)

/-- The reduction preserves the selected projects themselves. -/
theorem beats_cover (hx : Feasible A b x) (hs : s ⊆ m) :
    Beats A b c D d t s ↔ CoversAll (obligations A b c D d t m) (fun j T => j ∈ T) s := by
  rw [beats_iff hx, obligations, patterns_iff hs]
  simp only [and_imp]

/-- Infeasibility is equivalent to an obligation with no possible provider. -/
theorem impossible_iff (hx : Feasible A b x) :
    ¬ Beats A b c D d t m ↔ ∅ ∈ obligations A b c D d t m := by
  classical
  rw [blocked_iff hx]
  unfold obligations patterns
  simp only [mem_filter, mem_powerset, empty_subset, true_and, notMem_empty,
    false_iff, not_lt, and_assoc]

/-- The same portfolio attains both minima, with ties allowed. -/
theorem minimum (hx : Feasible A b x) (hm : Beats A b c D d t m) (f : J → ℝ) :
    ∃ s ⊆ m, Beats A b c D d t s ∧
      CoversAll (obligations A b c D d t m) (fun j T => j ∈ T) s ∧
      ∀ u ⊆ m, (Beats A b c D d t u ∨
        CoversAll (obligations A b c D d t m) (fun j T => j ∈ T) u) → bill f s ≤ bill f u := by
  classical
  let S := m.powerset.filter (Beats A b c D d t)
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (bill f)
    ⟨m, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hm⟩⟩
  obtain ⟨hsub, hb⟩ := mem_filter.mp hs
  have hsm := mem_powerset.mp hsub
  refine ⟨s, hsm, hb, (beats_cover hx hsm).mp hb, fun u hu h => hmin u ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr hu, h.elim id (beats_cover hx hu).mpr⟩

end Prices

/-- A unit incumbent bundle or free operation of the unlocked providers.
Each required item has its own row, even when no project supplies it. -/
def delivers (U : Finset W) (hits : J → W → Prop) (s : Finset J) : Prop := by
  classical
  exact Beats (Matrix.of fun (_ : ↥U) (_ : Unit) => (-1 : ℝ)) (fun _ => -1) (fun _ => -1)
    (Matrix.of fun w j => if hits j w.val then -1 else 0) (fun _ => 0) (-1) s

/-- Every finite set cover is a portfolio instance with unchanged setup charges. -/
theorem delivers_iff (U : Finset W) (hits : J → W → Prop) (s : Finset J) :
    delivers U hits s ↔ CoversAll U hits s := by
  classical
  have hx : Feasible (Matrix.of fun (_ : ↥U) (_ : Unit) => (-1 : ℝ))
      (fun _ => -1) (fun _ => 1) := by
    simp [Feasible, Matrix.mulVec, dotProduct]
  unfold delivers
  rw [beats_iff hx]
  simp only [Covers, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    neg_mul, one_mul, sum_neg_distrib, neg_le_neg_iff, forall_const, ite_mul,
    zero_mul, and_imp]
  constructor
  · intro h w hw
    let i : ↥U := ⟨w, hw⟩
    obtain ⟨j, hj, he⟩ := h (Pi.single i 1)
      (fun k => by simp [Pi.single_apply]; split <;> norm_num)
      (by simp [Pi.single_apply]) (by simp [Pi.single_apply])
    refine ⟨j, hj, ?_⟩
    by_contra hn
    apply he.not_ge
    apply sum_nonneg
    intro k _
    by_cases hk : k = i
    · simp [hk, i, hn]
    · simp [Pi.single_eq_of_ne hk]
  · intro h p hp _ hsum
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra! hn
      exact one_pos.not_ge (hsum.trans (sum_nonpos fun k _ => hn k))
    obtain ⟨j, hj, he⟩ := h i.val i.property
    refine ⟨j, hj, sum_neg' (fun k _ => ?_) ?_⟩
    · split
      · exact neg_nonpos.mpr (hp k)
      · exact le_rfl
    · exact ⟨i, mem_univ _, by simp [he, hi]⟩

end MathEconLib.Examples.PortfolioCover
