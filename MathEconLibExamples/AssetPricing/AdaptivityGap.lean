/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.ResearchTree
import Mathlib.Tactic.Linarith

/-!
# Sharp bounds on the value of adaptive purchases

Both buyers pay fees and face worst-case terminal loss. A fixed buyer commits to
a bundle but may condition the terminal action on all its answers. A strict saving
requires at least one path with two purchases. The example uses a bit
selection problem embedded in one-factor pricing. For a different benchmark with
expected costs and fixed orders see *Non-Adaptive Evaluation of k-of-n Functions:
Tight Gap and a Unit-Cost PTAS* (2025).
-/

@[expose] public section

namespace MathEconLibExamples.AdaptivityGap

open ResearchTree

variable {S J P : Type*} {D : J → Type*} [DecidableEq J]
variable (report : ∀ j, S → D j) (cost : J → ℝ) (act : Set S → P → ℝ → Prop)

/-- One policy per joint answer cell, paying for the same bundle on every path. -/
def Fixed (X : Set S) (M : Finset J) (B L : ℝ) : Prop :=
  ∃ C ⊆ M, (∑ j ∈ C, cost j) ≤ B ∧ ∀ s ∈ X, ∃ p l,
    (∑ j ∈ C, cost j) + l ≤ L ∧ act {u ∈ X | ∀ j ∈ C, report j u = report j s} p l

variable {report cost act} {X : Set S} {M : Finset J} {B L c H A F : ℝ}

/-- Precommitted purchases can be implemented by a tree. -/
theorem simulate (hx : X.Nonempty) (hc : ∀ j, 0 ≤ cost j)
    (hf : Fixed report cost act X M B L) :
    ∃ a l, l ≤ L ∧ Works report cost act a X M B l := by
  classical
  obtain ⟨C, hs, hb, hw⟩ := hf
  induction C using Finset.induction_on generalizing X M B L with
  | empty =>
    obtain ⟨s, hs'⟩ := hx
    obtain ⟨p, l, hl, hp⟩ := hw s hs'
    exact ⟨.stop p, l, by simpa using hl, by rw [Works]; simpa using hp⟩
  | @insert j C hj ih =>
    rw [Finset.sum_insert hj] at hb
    have hs' : C ⊆ M.erase j := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨fun he ↦ hj (he ▸ hk), hs (Finset.mem_insert_of_mem hk)⟩
    have branch (t : D j) (ht : t ∈ report j '' X) :
        ∃ a l, cost j + l ≤ L ∧
          Works report cost act a (cell report X j t) (M.erase j) (B - cost j) l := by
      obtain ⟨s, hxs, rfl⟩ := ht
      have hn : (cell report X j (report j s)).Nonempty := ⟨s, hxs, rfl⟩
      have he := ih (L := L - cost j) hn hs' (le_sub_iff_add_le'.mpr hb)
      have hh : ∀ u ∈ cell report X j (report j s), ∃ p l,
          (∑ k ∈ C, cost k) + l ≤ L - cost j ∧
          act {v ∈ cell report X j (report j s) | ∀ k ∈ C, report k v = report k u} p l := by
        rintro u ⟨hu, heq⟩
        obtain ⟨p, l, hl, hp⟩ := hw u hu
        rw [Finset.sum_insert hj] at hl
        refine ⟨p, l, by linarith, ?_⟩
        simpa only [cell, Finset.forall_mem_insert, Set.mem_ofPred_eq, heq, and_assoc] using hp
      obtain ⟨a, l, hl, ha⟩ := he hh
      exact ⟨a, l, by linarith, ha⟩
    obtain ⟨s, hxs⟩ := hx
    obtain ⟨p, _⟩ := hw s hxs
    have : Nonempty (Tree D P) := ⟨.stop p⟩
    choose! next hn using branch
    refine ⟨.ask j next, L, le_rfl, ?_⟩
    rw [Works]
    exact ⟨hs (Finset.mem_insert_self _ _),
      le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ hc k)) hb, hn⟩

variable (hc : 0 < c) (floorFee : ∀ j, c ≤ cost j)
variable (hn : ∀ Y : Set S, Y.Nonempty → ∀ p l, act Y p l → 0 ≤ l)

include hc floorFee hn in
private theorem nonneg (hx : X.Nonempty) (a : Tree D P)
    (ha : Works report cost act a X M B L) : 0 ≤ L := by
  induction a generalizing X M B L with
  | stop p =>
    rw [Works] at ha
    exact hn _ hx p L ha
  | ask j next ih =>
    rw [Works] at ha
    obtain ⟨s, hs⟩ := hx
    obtain ⟨l, hl, hw⟩ := ha.2.2 _ ⟨s, hs, rfl⟩
    exact (add_nonneg (hc.le.trans (floorFee j)) (ih _
       (X := cell report X j (report j s)) ⟨s, hs, rfl⟩ hw)).trans hl

include hc floorFee hn in
/-- Below the cost of two reports, all reachable continuations must stop. -/
theorem cheap (hb : 0 ≤ B) (a : Tree D P)
    (ha : Works report cost act a X M B L) (hl : L < 2 * c) :
    Fixed report cost act X M B L := by
  cases a with
  | stop p =>
    rw [Works] at ha
    exact ⟨∅, Finset.empty_subset _, by simpa using hb,
      fun _ _ ↦ ⟨p, L, by simp, by simpa using ha⟩⟩
  | ask j next =>
    rw [Works] at ha
    refine ⟨{j}, Finset.singleton_subset_iff.mpr ha.1, by simpa using ha.2.1, ?_⟩
    intro s hs
    obtain ⟨l, he, hw⟩ := ha.2.2 _ ⟨s, hs, rfl⟩
    cases hq : next (report j s) with
    | stop p =>
      rw [hq, Works] at hw
      exact ⟨p, l, by simpa using he, by simpa [cell] using hw⟩
    | ask k more =>
      rw [hq, Works] at hw
      obtain ⟨z, hz, hm⟩ := hw.2.2 _ ⟨s, ⟨hs, rfl⟩, rfl⟩
      have h0 := nonneg (X := cell report (cell report X j (report j s)) k (report k s))
        hc floorFee hn ⟨s, ⟨hs, rfl⟩, rfl⟩ _ hm
      linarith [floorFee j, floorFee k]

include hc floorFee hn in
/-- Sharp absolute and relative loss bounds. The ratio is only used at positive loss. -/
theorem bounds (hx : X.Nonempty) (hb : 0 ≤ B)
    (ha : IsLeast {l | ∃ a, Works report cost act a X M B l} A)
    (hf : IsLeast {l | Fixed report cost act X M B l} F)
    (stop : ∃ p, act X p H) :
    A ≤ F ∧ F - A ≤ max 0 (H - 2 * c) ∧
      (0 < A → F / A ≤ max 1 (H / (2 * c))) := by
  obtain ⟨a, l, hl, hw⟩ := simulate hx (fun j ↦ hc.le.trans (floorFee j)) hf.1
  have hle := (ha.2 ⟨a, hw⟩).trans hl
  obtain ⟨p, hp⟩ := stop
  have hF : F ≤ H := hf.2 ⟨∅, Finset.empty_subset _, by simpa using hb,
    fun _ _ ↦ ⟨p, H, by simp, by simpa using hp⟩⟩
  obtain ⟨b, h⟩ := ha.1
  refine ⟨hle, ?_⟩
  by_cases he : A < 2 * c
  · have eq := le_antisymm (hf.2 (cheap hc floorFee hn hb b h he)) hle
    rw [eq, sub_self]
    exact ⟨le_max_left _ _, fun hpos ↦ by rw [div_self hpos.ne']; exact le_max_left _ _⟩
  · have h2 := le_of_not_gt he
    exact ⟨(sub_le_sub hF h2).trans (le_max_right _ _), fun _ ↦
      (div_le_div₀ (hn X hx p H hp) hF (by positivity) h2).trans (le_max_right _ _)⟩

namespace Market

open FactorInformation FactorPremia

/-- A common index selects one of three private bits. -/
abbrev State := Fin 3 × (Fin 3 → Bool)

/-- Each report reveals the index and its own bit. -/
def read (j : Fin 3) (s : State) := (s.1, s.2 j)

/-- The loading of asset zero is the selected sign. -/
noncomputable def loading (s : State) (i : ℕ) (_ : Unit) : ℝ :=
  if i = 0 then (if s.2 s.1 then 1 else -1) else 0

/-- Only asset zero earns a nonzero mean. -/
noncomputable def mean (m : ℝ) (i : ℕ) := if i = 0 then m else 0

/-- Curvature one half makes regret equal squared error. -/
def trade (m : ℝ) := price (mean m) loading (fun _ ↦ ()) (1/2)

private theorem blind (m : ℝ) : trade m Set.univ (fun _ _ ↦ 0) (m ^ 2) := by
  intro s _ I
  rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)]
  by_cases hi : 0 ∈ I
  · simp [error, mean, hi, ite_pow]
  · simp [error, mean, hi, ite_pow, sq_nonneg]

private theorem positive (m : ℝ) (Y : Set State) (hy : Y.Nonempty) (p : Unit → Unit → ℝ)
    (l : ℝ) (hp : trade m Y p l) : 0 ≤ l := by
  obtain ⟨s, hs⟩ := hy
  have he := hp s hs ∅
  rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)] at he
  simpa using he

/-- An omitted bit can be decisive. Every fixed bundle leaves the full loss. -/
theorem fixed (m : ℝ) {c : ℝ} (hc : 0 < c) :
    IsLeast {l | Fixed (D := fun _ ↦ Fin 3 × Bool) read (fun _ ↦ c) (trade m)
      Set.univ Finset.univ (2 * c) l} (m ^ 2) := by
  constructor
  · refine ⟨∅, Finset.empty_subset _, ?_, fun _ _ ↦ ⟨fun _ _ ↦ 0, m ^ 2, ?_, ?_⟩⟩
    · simp only [Finset.sum_empty]
      positivity
    · simp
    · simpa using blind m
  · rintro L ⟨C, _, hb, h⟩
    have hm : ∃ k, k ∉ C := by
      by_contra! hall
      rw [Finset.eq_univ_of_forall hall] at hb
      norm_num [Finset.sum_const, nsmul_eq_mul] at hb
      linarith
    obtain ⟨k, hk⟩ := hm
    let s : State := (k, fun _ ↦ false)
    let t : State := (k, fun i ↦ decide (i = k))
    obtain ⟨p, l, hl, hp⟩ := h s (Set.mem_univ _)
    have ha := hp s ⟨Set.mem_univ _, fun _ _ ↦ rfl⟩ {0}
    have ht : ∀ j ∈ C, read j t = read j s := by
      intro j hj
      have hne : j ≠ k := fun he ↦ hk (he ▸ hj)
      simp [read, t, s, hne]
    have hd := hp t ⟨Set.mem_univ _, ht⟩ {0}
    rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)] at ha hd
    norm_num [error, loading, mean, s, t] at ha hd
    have hn : 0 ≤ ∑ _j ∈ C, c := Finset.sum_nonneg fun _ _ ↦ hc.le
    nlinarith [sq_nonneg (p () ())]

private theorem informed (m : ℝ) (Y : Set State) (b : Bool)
    (h : ∀ s ∈ Y, s.2 s.1 = b) :
    trade m Y (fun _ _ ↦ if b then m else -m) 0 := by
  intro s hs I
  rw [regret_eq _ _ _ (by norm_num : (0:ℝ) < 1/2)]
  have he (i : ℕ) : error (mean m) (loading s) (fun _ ↦ if b then m else -m) i = 0 := by
    have hb := h s hs
    cases b <;> by_cases hi : i = 0 <;> simp [error, loading, mean, hi, hb]
  simp [he]

/-- Achievable adaptive losses at a two-report budget. -/
def Adaptive (m c l : ℝ) : Prop :=
  ∃ a, Works (D := fun _ ↦ Fin 3 × Bool) read (fun _ ↦ c) (trade m)
    a Set.univ Finset.univ (2 * c) l

private theorem route (m : ℝ) {c : ℝ} (hc : 0 < c) : Adaptive m c (2 * c) := by
  let guess (b : Bool) : Unit → Unit → ℝ := fun _ _ ↦ if b then m else -m
  refine ⟨.ask 0 (fun t ↦ if t.1 = 0 then .stop (guess t.2)
    else .ask t.1 (fun u ↦ .stop (guess u.2))), ?_⟩
  rw [Works]
  refine ⟨Finset.mem_univ _, by linarith, ?_⟩
  rintro t _
  split
  · rename_i ht
    refine ⟨0, by linarith, ?_⟩
    rw [Works]
    apply informed
    rintro s ⟨_, he⟩
    have hi : s.1 = t.1 := congrArg Prod.fst he
    rw [hi, ht]
    exact congrArg Prod.snd he
  · rename_i ht
    refine ⟨c, by linarith, ?_⟩
    rw [Works]
    refine ⟨Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, by linarith,
      fun u _ ↦ ⟨0, by linarith, ?_⟩⟩
    rw [Works]
    apply informed
    rintro s ⟨⟨_, he⟩, hu⟩
    have hi : s.1 = t.1 := congrArg Prod.fst he
    rw [hi]
    exact congrArg Prod.snd hu

/-- The adaptive optimum is exactly the cheaper of immediate action and two fees.
Together with fixed this attains both bounds, including the tie. -/
theorem adaptive (m : ℝ) {c : ℝ} (hc : 0 < c) :
    IsLeast {l | Adaptive m c l} (min (m ^ 2) (2 * c)) := by
  constructor
  · rcases le_total (m ^ 2) (2 * c) with h | h
    · rw [min_eq_left h]
      exact ⟨.stop _, by rw [Works]; exact blind m⟩
    · rw [min_eq_right h]
      exact route m hc
  · rintro l ⟨a, ha⟩
    by_cases h : l < 2 * c
    · exact (min_le_left _ _).trans ((fixed m hc).2
        (cheap hc (fun _ ↦ le_rfl) (positive m) (by positivity) a ha h))
    · exact (min_le_right _ _).trans (le_of_not_gt h)

/-- With unit baseline loss the ratio exceeds any target, at strictly positive
adaptive loss. The report menu stays fixed while prices and budget shrink. -/
theorem unbounded_ratio (K : ℝ) :
    ∃ c F A : ℝ, 0 < c ∧
      IsLeast {l | Fixed (D := fun _ ↦ Fin 3 × Bool) read (fun _ ↦ c) (trade 1)
        Set.univ Finset.univ (2 * c) l} F ∧
      IsLeast {l | Adaptive 1 c l} A ∧ 0 < A ∧ K < F / A := by
  let c := 1 / (2 * (|K| + 1))
  have hc : 0 < c := by unfold c; positivity
  have he : 2 * c = 1 / (|K| + 1) := by unfold c; field_simp
  refine ⟨c, _, _, hc, fixed 1 hc, adaptive 1 hc, by positivity, ?_⟩
  rw [he, one_pow, min_eq_right (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by simp : 1 ≤ |K| + 1) |>.trans (by norm_num)), one_div_one_div]
  linarith [le_abs_self K]

/-- Even at a fixed unit fee and budget two, the absolute saving is unbounded
when the scale of the mean return is unrestricted. -/
theorem unbounded_saving (K : ℝ) :
    ∃ m F A : ℝ, IsLeast {l | Fixed (D := fun _ ↦ Fin 3 × Bool) read (fun _ ↦ 1)
        (trade m) Set.univ Finset.univ 2 l} F ∧
      IsLeast {l | Adaptive m 1 l} A ∧ K < F - A := by
  refine ⟨K + 3, (K + 3) ^ 2, _, by simpa using fixed (K + 3) zero_lt_one,
    adaptive (K + 3) zero_lt_one, ?_⟩
  nlinarith [min_le_right ((K + 3) ^ 2) (2 * 1), sq_nonneg (K + 5/2)]

end Market
end MathEconLibExamples.AdaptivityGap
