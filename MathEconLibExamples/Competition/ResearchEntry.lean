/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entry and dissipation in a research race

One lab suffices to make the discovery. Each entrant pays a real cost f and
receives an equal share of the prize V (or the expected award in a fair lottery).
The social value of the discovery can differ from the private prize. Replication
adds no speed, reliability or knowledge in this benchmark.

See Mankiw and Whinston (1986), *Free Entry and Social Inefficiency*, for entry
externalities. The game here has binary entry and no subsequent output choice.
-/

@[expose] public section

namespace MathEconLibExamples.ResearchEntry

open MathEconLib.GameTheory

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Labs that enter. -/
def labs (u : I → Bool) : Finset I := Finset.univ.filter (fun i ↦ u i)

/-- Equal division of a single prize among all entrants. -/
noncomputable def game (I : Type*) [Fintype I] (V f : ℝ) :
    StrategicGame I (fun _ ↦ Bool) ℝ where
  payoff i u := if u i then V / (labs u).card - f else 0

variable {V f : ℝ} {u : I → Bool}

private theorem join (i : I) (h : u i = false) :
    (labs (Function.update u i true)).card = (labs u).card + 1 := by
  have he : labs (Function.update u i true) = insert i (labs u) := by
    ext j
    by_cases hj : j = i <;> simp [labs, hj]
  rw [he, Finset.card_insert_of_notMem (by simp [labs, h])]

/-- Count test, with no exit test at zero and no entry test at capacity. -/
theorem nash_iff (V f : ℝ) (u : I → Bool) :
    (game I V f).IsNash u ↔
      (0 < (labs u).card → (labs u).card * f ≤ V) ∧
      ((labs u).card < Fintype.card I → V ≤ ((labs u).card + (1 : ℝ)) * f) := by
  rw [StrategicGame.isNash_iff]
  constructor
  · intro h
    constructor
    · intro hn
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hn
      have hu : u i = true := by simpa [labs] using hi
      have he : 0 ≤ V / (labs u).card - f := by simpa [game, hu] using h i false
      exact (le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < (labs u).card)).mp
        (sub_nonneg.mp he)
    · intro hn
      rw [← Finset.card_univ] at hn
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
      have hu : u i = false := by simpa [labs] using hi
      have he : V / ((labs u).card + (1 : ℝ)) - f ≤ 0 := by
        simpa [game, hu, join i hu] using h i true
      exact (div_le_iff₀' (by positivity)).mp (sub_nonpos.mp he)
  · rintro ⟨hout, hin⟩ i z
    by_cases he : z = u i
    · rw [he, Function.update_eq_self]
    cases hu : u i with
    | false =>
      have hz : z = true := by cases z <;> simp_all
      have hn : (labs u).card < Fintype.card I := by
        apply ((labs u).card_lt_iff_ne_univ).mpr
        exact fun h ↦ (show i ∉ labs u by simp [labs, hu]) (h.symm ▸ Finset.mem_univ i)
      simpa [game, hz, hu, join i hu] using
        sub_nonpos.mpr ((div_le_iff₀' (by positivity)).mpr (hin hn))
    | true =>
      have hz : z = false := by cases z <;> simp_all
      have hn := Finset.card_pos.mpr (show (labs u).Nonempty from ⟨i, by simp [labs, hu]⟩)
      simpa [game, hz, hu] using sub_nonneg.mpr
        ((le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < (labs u).card)).mpr (hout hn))

omit [DecidableEq I] in
/-- Every feasible count can be realized by an entry profile. -/
theorem realize {n : ℕ} (hn : n ≤ Fintype.card I) :
    ∃ u : I → Bool, (labs u).card = n := by
  classical
  obtain ⟨S, _, hs⟩ := Finset.exists_subset_card_eq
    (show n ≤ (Finset.univ : Finset I).card by simpa using hn)
  refine ⟨fun i ↦ decide (i ∈ S), ?_⟩
  have he : labs (fun i ↦ decide (i ∈ S)) = S := by ext i; simp [labs]
  rw [he, hs]

/-- Choose the largest affordable count. Ties may also admit one fewer entrant. -/
theorem exists_nash (I : Type*) [Fintype I] [DecidableEq I] (hV : 0 ≤ V) (f : ℝ) :
    ∃ u, (game I V f).IsNash u := by
  classical
  let S := (Finset.range (Fintype.card I + 1)).filter fun (n : ℕ) ↦ n * f ≤ V
  have hs : S.Nonempty := ⟨0, by simp [S, hV]⟩
  let n := S.max' hs
  have hm : n ∈ S := Finset.max'_mem _ _
  obtain ⟨hn, he⟩ := Finset.mem_filter.mp hm
  obtain ⟨u, hu⟩ := realize (I := I) (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  refine ⟨u, ?_⟩
  rw [nash_iff, hu]
  refine ⟨fun _ ↦ he, fun h ↦ ?_⟩
  by_contra! hl
  have ht : n + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa using hl.le⟩
  exact (Nat.not_succ_le_self n) (Finset.le_max' S _ ht)

/-- Strictly between consecutive cost thresholds, every equilibrium has the
same number of entrants, and every such profile is strict. -/
theorem strict_count {n : ℕ} (hn : n ≤ Fintype.card I) (hf : 0 < f)
    (hl : n * f < V) (hu : V < ((n : ℝ) + 1) * f) (u : I → Bool) :
    ((game I V f).IsNash u ↔ (labs u).card = n) ∧
      ((labs u).card = n → (game I V f).IsStrictNash u) := by
  constructor
  · rw [nash_iff]
    constructor
    · rintro ⟨hout, hin⟩
      rcases lt_trichotomy (labs u).card n with h | h | h
      · have he : ((labs u).card : ℝ) + 1 ≤ n := by exact_mod_cast h
        exact ((hin (h.trans_le hn)).not_gt
          ((mul_le_mul_of_nonneg_right he hf.le).trans_lt hl)).elim
      · exact h
      · have he : (n : ℝ) + 1 ≤ (labs u).card := by exact_mod_cast h
        exact ((hout (by omega)).not_gt (hu.trans_le (mul_le_mul_of_nonneg_right he hf.le))).elim
    · rintro h
      rw [h]
      exact ⟨fun _ ↦ hl.le, fun _ ↦ hu.le⟩
  · intro h i z hz
    cases hi : u i with
    | false =>
      have he : z = true := by cases z <;> simp_all
      simpa [game, he, hi, join i hi, h] using
        sub_neg.mpr ((div_lt_iff₀' (by positivity)).mpr hu)
    | true =>
      have hn' : 0 < n := h ▸ Finset.card_pos.mpr ⟨i, by simp [labs, hi]⟩
      have he : z = false := by cases z <;> simp_all
      simpa [game, he, hi, h] using sub_pos.mpr
        ((lt_div_iff₀' (by exact_mod_cast hn' : (0 : ℝ) < n)).mpr hl)

/-- One successful discovery creates H, regardless of how many labs replicate it.
The award is a transfer and the resource cost is paid by every lab. -/
noncomputable def surplus (H f : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else H - n * f

/-- Net gain from allowing at most one lab to operate, including abstention. -/
theorem planner {H : ℝ} (hf : 0 < f) {N : ℕ} (hN : 0 < N) :
    IsGreatest (surplus H f '' Set.Iic N) (max 0 (H - f)) := by
  constructor
  · rcases le_total 0 (H - f) with h | h
    · exact ⟨1, hN, by simp [surplus, max_eq_right h]⟩
    · exact ⟨0, Nat.zero_le N, by simp [surplus, max_eq_left h]⟩
  · rintro _ ⟨n, _, rfl⟩
    by_cases hn : n = 0
    · simp [surplus, hn]
    have he : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    simp only [surplus, hn, ↓reduceIte]
    exact (sub_le_sub_left (by simpa using mul_le_mul_of_nonneg_right he hf.le) H).trans
      (le_max_right _ _)

/-- With a socially valuable discovery and positive participation the entire
shortfall is the cost of redundant labs. -/
theorem duplication {H : ℝ} (h : f ≤ H) {n : ℕ} (hn : 0 < n) :
    max 0 (H - f) - surplus H f n = ((n : ℝ) - 1) * f := by
  simp only [max_eq_right (sub_nonneg.mpr h), surplus, hn.ne', ↓reduceIte]
  ring

/-- When the private prize equals discovery value, positive entry leaves
nonnegative surplus. With an outsider it leaves at most one entry cost. -/
theorem residual_bounds (h : (game I V f).IsNash u) (hn : 0 < (labs u).card) :
    0 ≤ surplus V f (labs u).card ∧
    ((labs u).card < Fintype.card I → surplus V f (labs u).card ≤ f) := by
  obtain ⟨hout, hin⟩ := (nash_iff V f u).mp h
  simp only [surplus, hn.ne', ↓reduceIte]
  exact ⟨sub_nonneg.mpr (hout hn), fun he ↦ by linarith [hin he]⟩

/-- Full dissipation is possible at the exact break-even count. -/
theorem full_iff (hf : 0 < f) (hn : 0 < (labs u).card) :
    (game I V f).IsNash u ∧ surplus V f (labs u).card = 0 ↔ V = (labs u).card * f := by
  simp only [nash_iff, surplus, hn.ne', ↓reduceIte, sub_eq_zero]
  exact ⟨fun h ↦ h.2, fun he ↦ ⟨⟨fun _ ↦ he.ge, fun _ ↦ by linarith⟩, he⟩⟩

/-- A prize strictly between one and two costs implements single entry in
every pure equilibrium. The prize can be set independently of social value. -/
theorem single [Nonempty I] (hl : f < V) (hu : V < 2 * f) (u : I → Bool) :
    (game I V f).IsNash u ↔ (labs u).card = 1 :=
  (strict_count (n := 1) (Fintype.card_pos (α := I)) (by linarith : 0 < f)
    (by simpa using hl) (by simpa [add_mul, two_mul] using hu) u).1

/-- With three potential labs and unit costs, every pure equilibrium can retain
arbitrarily little positive surplus compared with efficient discovery. All such
equilibria are strict, with two entrants and one outsider. -/
theorem severe (K : ℝ) :
    ∃ V : ℝ, (∃ u, (game (Fin 3) V 1).IsNash u) ∧
      ∀ u, (game (Fin 3) V 1).IsNash u →
        (game (Fin 3) V 1).IsStrictNash u ∧ (labs u).card = 2 ∧
        0 < surplus V 1 (labs u).card ∧ K * surplus V 1 (labs u).card < max 0 (V - 1) := by
  let δ := 1 / (|K| + 2)
  have hp : 0 < δ := by unfold δ; positivity
  have he : δ * (|K| + 2) = 1 := div_mul_cancel₀ _ (by positivity)
  have hk := mul_le_mul_of_nonneg_left (le_abs_self K) hp.le
  have ha : δ < 1 := by nlinarith [abs_nonneg K]
  refine ⟨2 + δ, exists_nash _ (by linarith) _, ?_⟩
  intro u h
  have ht := strict_count (n := 2) (I := Fin 3) (by simp) zero_lt_one
    (by norm_num; linarith : (↑(2 : ℕ) : ℝ) * 1 < 2 + δ) (by norm_num; linarith) u
  have hn := ht.1.mp h
  refine ⟨ht.2 hn, hn, ?_⟩
  rw [hn, max_eq_right (by linarith : 0 ≤ 2 + δ - 1)]
  norm_num [surplus]
  constructor <;> linarith

end MathEconLibExamples.ResearchEntry
