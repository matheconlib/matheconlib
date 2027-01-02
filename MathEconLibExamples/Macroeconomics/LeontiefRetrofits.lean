/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Macroeconomics.LeontiefOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selecting indivisible Leontief retrofits

Each project removes a nonnegative matrix of intermediate requirements.
Feasibility of the full menu guarantees feasibility of every subportfolio.
At fixed final demand, primary intensities and nonnegative prices, overlap
implies diminishing marginal savings even on a cyclic production network.
-/

@[expose] public section

namespace MathEconLibExamples.Leontief

open Matrix

variable {I R J : Type*} [Fintype I] [DecidableEq I] [Fintype R]
  {A : Matrix I I ℝ} {C : J → Matrix I I ℝ}
  {B : Matrix R I ℝ} {p : R → ℝ} {d : I → ℝ}

/-- Technology after installing each selected retrofit once. -/
noncomputable def installed (A : Matrix I I ℝ) (C : J → Matrix I I ℝ)
    (s : Finset J) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ A i j - ∑ a ∈ s, C a i j

/-- Total saving relative to the unmodified plant at fixed resource prices. -/
noncomputable def retrofitValue (A : Matrix I I ℝ) (C : J → Matrix I I ℝ)
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) (s : Finset J) : ℝ :=
  ∑ r, p r * (((B * (1 - A)⁻¹) *ᵥ d) r - ((B * (1 - installed A C s)⁻¹) *ᵥ d) r)

@[simp] theorem retrofit_empty (A : Matrix I I ℝ) (C : J → Matrix I I ℝ)
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) :
    retrofitValue A C B p d ∅ = 0 := by
  have he : installed A C ∅ = A := by ext; simp [installed]
  simp [retrofitValue, he]

omit [Fintype I] [DecidableEq I] in
private theorem installed_le (hc : ∀ a i j, 0 ≤ C a i j) {s t : Finset J}
    (h : s ⊆ t) (i j : I) : installed A C t i j ≤ installed A C s i j :=
  sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ ↦ hc a i j)) _

omit [Fintype I] [DecidableEq I] in
private theorem installed_nonneg [Fintype J] (hc : ∀ a i j, 0 ≤ C a i j)
    (hall : ∀ i j, ∑ a, C a i j ≤ A i j) (s : Finset J) (i j : I) :
    0 ≤ installed A C s i j :=
  (show 0 ≤ installed A C Finset.univ i j from sub_nonneg.mpr (hall i j)).trans
    (installed_le hc (Finset.subset_univ s) i j)

omit [DecidableEq I] in
/-- Every subportfolio still admits productive operation. -/
theorem installed_productive (ha : Productive A) (hc : ∀ a i j, 0 ≤ C a i j)
    (s : Finset J) : Productive (installed A C s) :=
  productive_of_reduction ha fun i j ↦ sub_le_self _ (Finset.sum_nonneg fun a _ ↦ hc a i j)

private theorem retrofit_change (A : Matrix I I ℝ) (C : J → Matrix I I ℝ)
    (B : Matrix R I ℝ) (p : R → ℝ) (d : I → ℝ) (s t : Finset J) :
    retrofitValue A C B p d t - retrofitValue A C B p d s =
      ∑ r, p r * (((B * (1 - installed A C s)⁻¹) *ᵥ d) r -
        ((B * (1 - installed A C t)⁻¹) *ᵥ d) r) := by
  unfold retrofitValue
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Savings are monotone under installation of additional projects. -/
theorem retrofit_mono [Fintype J] (ha : Productive A) (hc : ∀ a i j, 0 ≤ C a i j)
    (hall : ∀ i j, ∑ a, C a i j ≤ A i j) (hb : ∀ r i, 0 ≤ B r i)
    (hp : 0 ≤ p) (hd : 0 ≤ d) : Monotone (retrofitValue A C B p d) := by
  intro s t h
  rw [← sub_nonneg, retrofit_change]
  have hm := resource_mono (installed_nonneg hc hall t) (installed_le hc h)
    (installed_productive ha hc s) hb hd
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hp r) (sub_nonneg.mpr (hm r))

variable [DecidableEq J]

/-- Submodularity in diminishing-returns form. A candidate may itself
remove many input coefficients and may overlap previous projects. -/
theorem retrofit_diminishing [Fintype J] (ha : Productive A) (hc : ∀ a i j, 0 ≤ C a i j)
    (hall : ∀ i j, ∑ a, C a i j ≤ A i j) (hb : ∀ r i, 0 ≤ B r i)
    (hp : 0 ≤ p) (hd : 0 ≤ d) {s t : Finset J} (hst : s ⊆ t) {a : J} (hat : a ∉ t) :
    retrofitValue A C B p d (insert a t) - retrofitValue A C B p d t ≤
      retrofitValue A C B p d (insert a s) - retrofitValue A C B p d s := by
  have has : a ∉ s := fun h ↦ hat (hst h)
  have he : installed A C s - installed A C (insert a s) =
      installed A C t - installed A C (insert a t) := by
    ext i j
    simp only [Matrix.sub_apply, installed, of_apply, Finset.sum_insert has,
      Finset.sum_insert hat]
    ring
  have hm := savings_substitutes (installed_productive ha hc s)
    (installed_nonneg hc hall (insert a t))
    (installed_le hc (Finset.insert_subset_insert a hst))
    (installed_le hc (Finset.subset_insert a t)) he hb hd
  rw [retrofit_change, retrofit_change]
  exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hm r) (hp r)


/-- One greedy step, with arbitrary tie breaking and the option to stop
when no remaining project adds value. -/
def BestAddition (F : Finset J → ℝ) (s t : Finset J) : Prop :=
  (t = s ∨ ∃ a, t = insert a s) ∧ F s ≤ F t ∧ ∀ a, F (insert a s) ≤ F t

/-- A greedy choice always exists, including on an empty project menu. -/
theorem bestAddition_exists [Finite J] (F : Finset J → ℝ) (s : Finset J) :
    ∃ t, BestAddition F s t := by
  let _ := Fintype.ofFinite J
  let options := insert s (Finset.univ.image fun a ↦ insert a s)
  obtain ⟨t, ht, hm⟩ := Finset.exists_max_image options F
    ⟨s, Finset.mem_insert_self _ _⟩
  refine ⟨t, ?_, hm s (Finset.mem_insert_self _ _), fun a ↦ hm _ ?_⟩
  · rcases Finset.mem_insert.mp ht with h | h
    · exact Or.inl h
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨a, ha.symm⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)


/-- Finite maximization supplies a whole greedy trajectory. -/
theorem greedy_exists [Finite J] (F : Finset J → ℝ) :
    ∃ g : ℕ → Finset J, g 0 = ∅ ∧ ∀ n, BestAddition F (g n) (g (n + 1)) := by
  choose step hstep using bestAddition_exists F
  exact ⟨fun n ↦ Nat.rec ∅ (fun _ s ↦ step s) n, rfl, fun _ ↦ hstep _⟩
/-- A posteriori certificate. The best remaining gain times the competitor's
project count bounds the entire remaining gap. -/
theorem addition_bound {F : Finset J → ℝ} (hm : Monotone F)
    (hr : ∀ {s t : Finset J}, s ⊆ t → ∀ {a}, a ∉ t →
      F (insert a t) - F t ≤ F (insert a s) - F s)
    {s t : Finset J} (h : BestAddition F s t) (o : Finset J) :
    F o - F s ≤ (o.card : ℝ) * (F t - F s) := by
  have hu : F (o ∪ s) - F s ≤ (o.card : ℝ) * (F t - F s) := by
    induction o using Finset.induction_on with
    | empty => simp
    | @insert a o ha ih =>
      rw [Finset.insert_union, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      by_cases he : a ∈ o ∪ s
      · rw [Finset.insert_eq_of_mem he]
        linarith [h.2.1]
      · have hd := hr (Finset.subset_union_right : s ⊆ o ∪ s) he
        linarith [h.2.2 a]
  exact (sub_le_sub_right (hm (Finset.subset_union_left : o ⊆ o ∪ s)) _).trans hu

/-- Finite-step guarantee against every portfolio of at most k equal-cost
projects. Holds for every tie resolution. -/
theorem greedy_bound {F : Finset J → ℝ} (h0 : F ∅ = 0) (hm : Monotone F)
    (hr : ∀ {s t : Finset J}, s ⊆ t → ∀ {a}, a ∉ t →
      F (insert a t) - F t ≤ F (insert a s) - F s)
    {g : ℕ → Finset J} (hg : g 0 = ∅) (hs : ∀ n, BestAddition F (g n) (g (n + 1)))
    {k : ℕ} (hk : 0 < k) {o : Finset J} (ho : o.card ≤ k) (n : ℕ) :
    (g n).card ≤ n ∧ (1 - (1 - 1 / (k : ℝ)) ^ n) * F o ≤ F (g n) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k := by linarith
  have hq : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by linarith))
  induction n with
  | zero => simp [hg, h0]
  | succ n ih =>
    constructor
    · rcases (hs n).1 with h | ⟨a, h⟩
      · rw [h]; exact ih.1.trans (Nat.le_succ _)
      · rw [h]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih.1)
    · have hb := (addition_bound hm hr (hs n) o).trans
        (mul_le_mul_of_nonneg_right (show (o.card : ℝ) ≤ k by exact_mod_cast ho)
          (sub_nonneg.mpr (hs n).2.1))
      have hd := (div_le_iff₀ hpos).mpr (show F o - F (g n) ≤
          (F (g (n + 1)) - F (g n)) * k by rwa [mul_comm])
      rw [pow_succ]
      rw [div_eq_mul_one_div] at hd
      linarith only [hd, mul_le_mul_of_nonneg_right ih.2 hq]

/-- Greedy installation with freshly recomputed network savings. -/
theorem retrofit_guarantee [Fintype J] (ha : Productive A) (hc : ∀ a i j, 0 ≤ C a i j)
    (hall : ∀ i j, ∑ a, C a i j ≤ A i j) (hb : ∀ r i, 0 ≤ B r i)
    (hp : 0 ≤ p) (hd : 0 ≤ d) {g : ℕ → Finset J} (hg : g 0 = ∅)
    (hs : ∀ n, BestAddition (retrofitValue A C B p d) (g n) (g (n + 1)))
    {k : ℕ} (hk : 0 < k) {o : Finset J} (ho : o.card ≤ k) :
    (g k).card ≤ k ∧ (1 - (1 - 1 / (k : ℝ)) ^ k) * retrofitValue A C B p d o ≤
      retrofitValue A C B p d (g k) :=
  greedy_bound (retrofit_empty _ _ _ _ _) (retrofit_mono ha hc hall hb hp hd)
    (fun {_s _t} h {_a} he ↦ retrofit_diminishing ha hc hall hb hp hd h he) hg hs hk ho k

-- Two serial link removals each save four alone. A separate improvement
-- saves three. Ranking once selects both links and leaves three on the table.
open SerialUpgrades in
example :
    let F := fun s : Finset (Option Bool) ↦
      4 * (SerialUpgrades.bill 1 1 - SerialUpgrades.bill
        (if some false ∈ s then 0 else 1) (if some true ∈ s then 0 else 1)) +
      (if none ∈ s then 3 else 0)
    F {some false} = 4 ∧ F {some true} = 4 ∧ F {none} = 3 ∧
      F {some false, some true} = 4 ∧ F {some false, none} = 7 ∧
      BestAddition F {some false} {some false, none} := by
  obtain ⟨h₁, h₂, h₃⟩ := full_overlap
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, Or.inr ⟨none, by ext; simp [or_comm]⟩, ?_, ?_⟩
  · norm_num [h₁]
  · norm_num [h₂]
  · norm_num
  · norm_num [h₃]
  · norm_num [h₁]
  · norm_num [h₁]
  · rintro (_ | (_ | _)) <;> norm_num [h₁, h₃]

end MathEconLibExamples.Leontief
