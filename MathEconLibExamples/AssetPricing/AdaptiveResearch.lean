/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.ResearchPortfolio
import Mathlib.Tactic.Linarith

/-!
# Adaptive factor research

Buy a diagnostic j, then complete the bundle using only its answer t. The baseline
and the purchased reports inform the final premium policy. Both the budget and the
guarantee hold pathwise. Fees and residual losses must be added in the same cell.

See Krause and Guestrin (2005), *Optimal Nonmyopic Value of Information in Graphical
Models*, and Vayanos et al., *Robust Optimization with Decision-Dependent Information
Discovery*. The separation below uses the standard address function.
-/

@[expose] public section

namespace MathEconLibExamples.AdaptiveResearch

open FactorInformation ResearchPortfolio

variable {S T J K : Type*} {D : J → Type*} [Fintype K]
variable (μ : ℕ → ℝ) (β : S → ℕ → K → ℝ) (base : S → T)
variable (report : ∀ j, S → D j) (cost : J → ℝ)
variable (j : J) (A : D j → Finset J)

/-- States consistent with the diagnostic. -/
abbrev Cell (t : D j) := {s : S // report j s = t}

/-- The final bundle includes the diagnostic, so it is charged exactly once. -/
def Affordable (menu : Finset J) (B : ℝ) : Prop :=
  ∀ t, Nonempty (Cell report j t) → j ∈ A t ∧ A t ⊆ menu ∧ fee cost (A t) ≤ B

/-- A contingent premium rule for each answer must work simultaneously for every
state producing that answer and every finite trading menu. -/
def Guarantees (γ g : ℝ) : Prop :=
  ∀ t, Nonempty (Cell report j t) → ∃ q, ∀ L,
    (∃ p, ∀ s I, regret μ β base γ p s I ≤ L) →
    ∀ (s : Cell report j t) I,
      regret μ β (observe base report (A t)) γ q s.val I + fee cost (A t) + g ≤ L

variable {R γ B : ℝ} {r : D j → ℝ}

/-- Solve every conditional pricing problem using the baseline policy for feasibility. -/
theorem conditional_radii (h : Optimal μ β base R) :
    ∃ r : D j → ℝ, ∀ t, Optimal μ (fun s : Cell report j t ↦ β s.val)
      (fun s ↦ observe base report (A t) s.val) (r t) := by
  obtain ⟨hr, p, hp⟩ := h.1
  suffices ∀ t, ∃ x, Optimal μ (fun s : Cell report j t ↦ β s.val)
      (fun s ↦ observe base report (A t) s.val) x from Classical.axiomOfChoice this
  intro t
  apply exists_optimal
  refine ⟨R, hr, fun z ↦ p z.1, (meets_iff _ _ _ _ _).mpr ?_⟩
  exact fun s ↦ (meets_iff _ _ _ _ _).mp hp s.val

variable [Nonempty S]

/-- Exact test, including varying fees and possibly infinitely many answers. -/
theorem guarantees_iff (hg : 0 < γ) (h : Optimal μ β base R)
    (hr : ∀ t, Optimal μ (fun s : Cell report j t ↦ β s.val)
      (fun s ↦ observe base report (A t) s.val) (r t)) (g : ℝ) :
    Guarantees μ β base report cost j A γ g ↔ ∀ t, Nonempty (Cell report j t) →
      (r t) ^ 2 / (2 * γ) + fee cost (A t) + g ≤ R ^ 2 / (2 * γ) := by
  have hb := welfare_iff μ β base hg h
  constructor
  · intro ha t ht
    obtain ⟨q, hq⟩ := ha t ht
    have he := hq _ ((hb _).mpr le_rfl)
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, ← welfare_iff _ _ _ hg (hr t)]
    refine ⟨q, fun s I ↦ ?_⟩
    rw [le_sub_iff_add_le, le_sub_iff_add_le]
    exact he s I
  · intro ha t ht
    have he := ha t ht
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, ← welfare_iff _ _ _ hg (hr t)] at he
    obtain ⟨q, hq⟩ := he
    refine ⟨q, fun L hl s I ↦ le_trans ?_ ((hb L).mp hl)⟩
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le]
    exact hq s I

/-- Strict dominance requires a uniform margin, even with infinitely many answers.
The fixed optimum F is attained by ResearchPortfolio.optimal_acquisition. -/
theorem strict_iff (hg : 0 < γ) (h : Optimal μ β base R)
    (hr : ∀ t, Optimal μ (fun s : Cell report j t ↦ β s.val)
      (fun s ↦ observe base report (A t) s.val) (r t))
    (menu : Finset J)
    {F : ℝ} (win : ∃ C ⊆ menu, fee cost C ≤ B ∧ Secures μ β base report cost γ C F)
    (best : ∀ C ⊆ menu, fee cost C ≤ B → ∀ z, Secures μ β base report cost γ C z → z ≤ F) :
    (Affordable report cost j A menu B ∧ ∃ g, Guarantees μ β base report cost j A γ g ∧
      ∀ C ⊆ menu, fee cost C ≤ B → ∀ z, Secures μ β base report cost γ C z → z < g) ↔
    Affordable report cost j A menu B ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t, Nonempty (Cell report j t) →
      (r t) ^ 2 / (2 * γ) + fee cost (A t) + (F + δ) ≤ R ^ 2 / (2 * γ) := by
  have he := guarantees_iff μ β base report cost j A hg h hr
  constructor
  · rintro ⟨ha, g, hq, hw⟩
    obtain ⟨C, hc, hf, hz⟩ := win
    refine ⟨ha, g - F, sub_pos.mpr (hw C hc hf F hz), ?_⟩
    rwa [add_sub_cancel, ← he]
  · rintro ⟨ha, δ, hd, hw⟩
    exact ⟨ha, F + δ, (he _).mpr hw, fun C hc hf z hz ↦
      lt_of_le_of_lt (best C hc hf z hz) (lt_add_of_pos_right _ hd)⟩

namespace Address

open FactorPremia

/-- The index (none) selects one of two specialist reports (some b). -/
abbrev State := Option Bool → Bool

/-- The relevant bit is the sign of the first asset's loading. -/
def bit (s : State) := s (some (s none))

/-- Only the first asset has a nonzero mean. -/
noncomputable def mean (i : ℕ) : ℝ := if i = 0 then 1 else 0

/-- A single factor with an uncertain sign. -/
noncomputable def loading (s : State) (i : ℕ) (_ : Unit) : ℝ :=
  if i = 0 then (if bit s then 1 else -1) else 0

/-- No initial information. -/
def blind (_ : State) : Unit := ()

/-- Each report discloses its own bit. -/
def readBit (k : Option Bool) (s : State) := s k

/-- Pay for the index and only the relevant specialist. -/
def route (b : Bool) : Finset (Option Bool) := {none, some b}

private theorem collision {U : Type} (obs : State → U) (u v : State)
    (hu : bit u = true) (hv : bit v = false) (h : obs u = obs v) :
    Optimal mean loading obs 1 := by
  constructor
  · refine ⟨zero_le_one, fun _ _ ↦ 0, (meets_iff mean loading obs _ _).mpr ?_⟩
    intro s
    have hs : HasSum (fun i ↦ error mean (loading s) (fun _ ↦ 0) i ^ 2) 1 := by
      have he : (fun i ↦ error mean (loading s) (fun _ ↦ 0) i ^ 2) =
          fun i ↦ if i = 0 then (1 : ℝ) else 0 := by
        funext i
        by_cases hi : i = 0 <;> simp [mean, error, hi]
      rw [he]
      exact hasSum_ite_eq _ _
    exact ⟨hs.summable, by rw [hs.tsum_eq, one_pow]⟩
  · rintro r ⟨hr, q, hq⟩
    have ha := (meets_iff mean loading obs q r).mp hq
    have hb (s : State) := ((ha s).1.sum_le_tsum {0} (fun _ _ ↦ sq_nonneg _)).trans (ha s).2
    have hp := hb u
    have hn := hb v
    rw [h] at hp
    norm_num [error, mean, loading, hu, hv] at hp hn
    apply (sq_le_sq₀ zero_le_one hr).mp
    nlinarith [sq_nonneg (q (obs v) ())]

private theorem start : Optimal mean loading blind 1 :=
  collision _ (fun _ ↦ true) (fun _ ↦ false) rfl rfl rfl

private theorem missing (k : Option Bool) :
    ∃ u v : State, bit u = true ∧ bit v = false ∧ ∀ i, i ≠ k → u i = v i := by
  cases k with
  | none =>
    refine ⟨fun i ↦ i.getD true, fun i ↦ i.getD false, rfl, rfl, ?_⟩
    rintro (_ | b) hi
    · exact (hi rfl).elim
    · rfl
  | some b =>
    refine ⟨fun i ↦ if i = some b then true else b,
      fun i ↦ if i = some b then false else b, ?_, ?_, ?_⟩
    · simp [bit]
    · simp [bit]
    · intro i hi
      simp [hi]

/-- Every affordable fixed purchase leaves opposite signs indistinguishable. -/
theorem fixed {c : ℝ} (hc : 0 < c) (C : Finset (Option Bool))
    (hf : fee (fun _ ↦ c) C ≤ 2 * c) (g : ℝ) :
    Secures mean loading blind (D := fun _ ↦ Bool) readBit (fun _ ↦ c) (1/2) C g ↔
      g ≤ -fee (fun _ ↦ c) C := by
  have hm : ∃ k, k ∉ C := by
    by_contra! hall
    have he : C = Finset.univ := Finset.eq_univ_of_forall hall
    rw [he] at hf
    norm_num [fee, Finset.sum_const, nsmul_eq_mul] at hf
    linarith
  obtain ⟨k, hk⟩ := hm
  obtain ⟨u, v, hu, hv, he⟩ := missing k
  have ho : Optimal mean loading (observe (D := fun _ ↦ Bool) blind readBit C) 1 := by
    refine collision _ u v hu hv (Prod.ext rfl ?_)
    funext i
    exact he i.val (fun hi ↦ hk (hi ▸ i.property))
  rw [Secures, welfare_gain_iff _ _ _ (by norm_num : (0:ℝ) < 1/2) start _ ho]
  simp only [willingness, sub_self, zero_div]
  constructor <;> intro h <;> linarith

private theorem exact_cell (t : Bool) :
    Optimal mean (fun s : Cell (D := fun _ ↦ Bool) readBit none t ↦ loading s.val)
      (fun s ↦ observe (D := fun _ ↦ Bool) blind readBit (route t) s.val) 0 := by
  let q : Unit × (route t → Bool) → Unit → ℝ :=
    fun z _ ↦ if z.2 ⟨some t, by simp [route]⟩ then 1 else -1
  refine ⟨⟨le_rfl, q, (meets_iff _ _ _ _ _).mpr ?_⟩, fun _ h ↦ h.1⟩
  intro s
  have ht : s.val none = t := s.property
  have he : (fun i ↦ error mean (loading s.val)
      (q (observe (D := fun _ ↦ Bool) blind readBit (route t) s.val)) i ^ 2) =
      fun _ ↦ (0 : ℝ) := by
    funext i
    by_cases hi : i = 0 <;> cases hb : s.val (some t) <;>
      norm_num [error, mean, loading, bit, q, observe, readBit, ht, hb, hi]
  rw [he]
  simp

/-- Exact adaptive net gain at curvature one half. -/
theorem routed (c g : ℝ) :
    Guarantees mean loading blind (D := fun _ ↦ Bool) readBit (fun _ ↦ c) none route (1/2) g ↔
      g ≤ 1 - 2 * c := by
  rw [guarantees_iff _ _ _ _ _ _ _ (by norm_num : (0:ℝ) < 1/2) start
    (r := fun _ ↦ 0) exact_cell]
  constructor
  · intro h
    have he := h true ⟨⟨fun _ ↦ true, rfl⟩⟩
    norm_num [fee, route] at he
    linarith
  · intro h t _
    norm_num [fee, route]
    linarith

/-- With a two-report budget the diagnostic strategy strictly beats every fixed
portfolio precisely below the break-even price. Buying nothing pins down necessity. -/
theorem separation {c : ℝ} (hc : 0 < c) :
    (Affordable (D := fun _ ↦ Bool) readBit (fun _ ↦ c) none route Finset.univ (2 * c) ∧
      ∃ g, Guarantees mean loading blind (D := fun _ ↦ Bool) readBit (fun _ ↦ c) none
        route (1/2) g ∧
        ∀ C : Finset (Option Bool), fee (fun _ ↦ c) C ≤ 2 * c → ∀ z,
          Secures mean loading blind (D := fun _ ↦ Bool) readBit (fun _ ↦ c) (1/2) C z →
            z < g) ↔ c < 1/2 := by
  constructor
  · rintro ⟨_, g, hg, hw⟩
    have he : fee (fun _ : Option Bool ↦ c) ∅ ≤ 2 * c := by
      simp only [fee, Finset.sum_empty]
      positivity
    have hz := hw ∅ he 0 ((fixed hc ∅ he 0).mpr (by simp [fee]))
    linarith [(routed c g).mp hg]
  · intro h
    refine ⟨?_, 1 - 2 * c, (routed c _).mpr le_rfl, ?_⟩
    · intro t _
      simp [route, fee, two_mul]
    · intro C hf z hz
      have hn : 0 ≤ fee (fun _ ↦ c) C := Finset.sum_nonneg (fun _ _ ↦ hc.le)
      linarith [(fixed hc C hf z).mp hz]

end Address
end MathEconLibExamples.AdaptiveResearch
