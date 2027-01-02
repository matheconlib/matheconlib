/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.FactorInformation

/-!
# Optimal multistage research

A deterministic report partitions the current set of possible states. Pay once,
remove the report and spend the remaining funds on the realized branch. A leaf
chooses one terminal policy for its entire cell. Neither the state space nor the
answer spaces need be finite. The finite menu bounds depth even for free reports.

See Krause and Guestrin (2005), *Optimal Nonmyopic Value of Information in Graphical
Models*, and Vayanos et al., *Robust Optimization with Decision-Dependent Information
Discovery*. Here the objective is worst-case loss including fees.
-/

@[expose] public section

namespace MathEconLibExamples.ResearchTree

variable {S J P : Type*} {D : J → Type*} [DecidableEq J]

/-- The continuation observes only the purchased answer. -/
inductive Tree (D : J → Type*) (P : Type*)
  | stop (p : P)
  | ask (j : J) (next : D j → Tree D P)

variable (report : ∀ j, S → D j) (cost : J → ℝ)
variable (act : Set S → P → ℝ → Prop)

/-- States consistent with the history and the new answer. -/
def cell (X : Set S) (j : J) (t : D j) : Set S := {s ∈ X | report j s = t}

/-- A certificate for total loss at most L. Each reachable branch has its own
certified loss and the same remaining budget. The root budget is nonnegative. -/
def Works : Tree D P → Set S → Finset J → ℝ → ℝ → Prop
  | .stop p, X, _, _, L => act X p L
  | .ask j next, X, M, B, L => j ∈ M ∧ cost j ≤ B ∧
      ∀ t ∈ report j '' X, ∃ l, cost j + l ≤ L ∧
        Works (next t) (cell report X j t) (M.erase j) (B - cost j) l

/-- Infimum over actual research trees and their loss certificates. -/
noncomputable def value (X : Set S) (M : Finset J) (B : ℝ) : ℝ :=
  sInf {L | ∃ a, Works report cost act a X M B L}

/-- Fee plus the worst optimal continuation, taking only feasible answers. -/
noncomputable def query (X : Set S) (M : Finset J) (B : ℝ) (j : J) : ℝ :=
  cost j + sSup ((fun t ↦ value report cost act (cell report X j t)
    (M.erase j) (B - cost j)) '' (report j '' X))

variable (loss : Set S → ℝ)

/-- Stopping and all affordable first purchases. -/
noncomputable def options (X : Set S) (M : Finset J) (B : ℝ) : Set ℝ :=
  insert (loss X) (query report cost act X M B '' {j | j ∈ M ∧ cost j ≤ B})

/-- A terminal optimum exists in each cell and is uniformly bounded above.
The bound ensures finite worst-case continuation costs for infinite answer sets. -/
def Terminal : Prop :=
  (∀ X : Set S, X.Nonempty → IsLeast {L | ∃ p, act X p L} (loss X)) ∧
  ∃ U, ∀ X : Set S, X.Nonempty → loss X ≤ U

variable {report cost act loss}
variable {X : Set S} {M : Finset J} {B : ℝ}

private theorem solve (h : Terminal act loss) (hx : X.Nonempty) (hb : 0 ≤ B) :
    IsLeast {L | ∃ a, Works report cost act a X M B L} (value report cost act X M B) ∧
    IsLeast (options report cost act loss X M B) (value report cost act X M B) := by
  classical
  obtain ⟨U, hu⟩ := h.2
  induction M using Finset.strongInductionOn generalizing X B with
  | _ M ih =>
    let V := value report cost act
    let Q := query report cost act X M B
    let O := options report cost act loss X M B
    have child (j : J) (hj : j ∈ M) (hc : cost j ≤ B) (t : D j)
        (ht : t ∈ report j '' X) :
        (∃ a, Works report cost act a (cell report X j t) (M.erase j) (B - cost j)
          (V (cell report X j t) (M.erase j) (B - cost j))) ∧
        V (cell report X j t) (M.erase j) (B - cost j) ≤ U := by
      have hn : (cell report X j t).Nonempty := by
        obtain ⟨s, hs, he⟩ := ht
        exact ⟨s, hs, he⟩
      obtain ⟨ha, hl⟩ := ih _ (Finset.erase_ssubset hj) hn (sub_nonneg.mpr hc)
      exact ⟨ha.1, (hl.2 (Set.mem_insert _ _)).trans (hu _ hn)⟩
    have fin : O.Finite := by
      have hf : {j | j ∈ M ∧ cost j ≤ B}.Finite :=
        M.finite_toSet.subset (fun _ hj ↦ hj.1)
      exact (hf.image Q).insert _
    have hn : fin.toFinset.Nonempty :=
      ⟨loss X, fin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
    let m := fin.toFinset.min' hn
    have hm : IsLeast O m :=
      ⟨fin.mem_toFinset.mp (Finset.min'_mem _ _),
        fun x hx' ↦ Finset.min'_le _ x (fin.mem_toFinset.mpr hx')⟩
    have lower {L : ℝ} (a : Tree D P) (ha : Works report cost act a X M B L) : m ≤ L := by
      cases a with
      | stop p =>
        exact (hm.2 (Set.mem_insert _ _)).trans ((h.1 X hx).2 ⟨p, ha⟩)
      | ask j next =>
        rw [Works] at ha
        obtain ⟨hj, hc, ht⟩ := ha
        refine (hm.2 (Set.mem_insert_of_mem _ ⟨j, ⟨hj, hc⟩, rfl⟩)).trans ?_
        unfold query
        apply add_le_of_le_sub_left
        apply csSup_le ((hx.image (report j)).image _)
        rintro _ ⟨t, he, rfl⟩
        obtain ⟨l, hl, hw⟩ := ht t he
        have hn' : (cell report X j t).Nonempty := by
          obtain ⟨s, hs, he'⟩ := he
          exact ⟨s, hs, he'⟩
        have hi := ih _ (Finset.erase_ssubset hj) hn' (sub_nonneg.mpr hc)
        exact (hi.1.2 ⟨next t, hw⟩).trans (le_sub_iff_add_le'.mpr hl)
    have attain : ∃ a, Works report cost act a X M B m := by
      rcases hm.1 with he | ⟨j, ⟨hj, hc⟩, he⟩
      · obtain ⟨p, hp⟩ := (h.1 X hx).1
        exact ⟨.stop p, by rw [Works, he]; exact hp⟩
      · obtain ⟨p, _⟩ := (h.1 X hx).1
        have : Nonempty (Tree D P) := ⟨.stop p⟩
        choose! next hn' using fun t ht ↦ (child j hj hc t ht).1
        refine ⟨.ask j next, ?_⟩
        rw [Works, ← he]
        refine ⟨hj, hc, fun t ht ↦ ⟨_, ?_, hn' t ht⟩⟩
        unfold query
        apply add_le_add_right
        refine le_csSup ?_ ?_
        swap
        · exact ⟨t, ht, rfl⟩
        refine ⟨U, ?_⟩
        rintro _ ⟨u, hu', rfl⟩
        exact (child j hj hc u hu').2
    have least : IsLeast {L | ∃ a, Works report cost act a X M B L} m :=
      ⟨attain, by rintro L ⟨a, ha⟩; exact lower a ha⟩
    rw [value, least.csInf_eq]
    exact ⟨least, hm⟩

/-- Some tree achieves the infimum, and every certified tree costs at least that much. -/
theorem attainment (h : Terminal act loss) (hx : X.Nonempty) (hb : 0 ≤ B) :
    IsLeast {L | ∃ a, Works report cost act a X M B L} (value report cost act X M B) :=
  (solve h hx hb).1

/-- Bellman recursion in minimum form, including the case of no affordable query. -/
theorem bellman (h : Terminal act loss) (hx : X.Nonempty) (hb : 0 ≤ B) :
    IsLeast (options report cost act loss X M B) (value report cost act X M B) :=
  (solve h hx hb).2

/-- Stop exactly when no affordable first purchase strictly improves on acting now.
Equality allows ties between stopping and continuing. -/
theorem stop_iff (h : Terminal act loss) (hx : X.Nonempty) (hb : 0 ≤ B) :
    value report cost act X M B = loss X ↔
      ∀ j ∈ M, cost j ≤ B → loss X ≤ query report cost act X M B j := by
  have hi := bellman (report := report) (cost := cost) (M := M) h hx hb
  constructor
  · intro he j hj hc
    rw [← he]
    exact hi.2 (Set.mem_insert_of_mem _ ⟨j, ⟨hj, hc⟩, rfl⟩)
  · intro hall
    apply le_antisymm (hi.2 (Set.mem_insert _ _))
    rcases hi.1 with he | ⟨j, ⟨hj, hc⟩, he⟩
    · exact he.ge
    · rw [← he]
      exact hall j hj hc

/-- A tight budget forces immediate action if no remaining fee fits. -/
theorem forced_stop (h : Terminal act loss) (hx : X.Nonempty) (hb : 0 ≤ B)
    (hf : ∀ j ∈ M, B < cost j) : value report cost act X M B = loss X :=
  (stop_iff h hx hb).mpr fun j hj hc ↦ ((hf j hj).not_ge hc).elim

open FactorInformation

variable {T K : Type*} [Fintype K]
variable (μ : ℕ → ℝ) (β : S → ℕ → K → ℝ) (base : S → T)

/-- Terminal premium policy using the baseline within a single history. -/
def price (γ : ℝ) (Y : Set S) (q : T → K → ℝ) (L : ℝ) : Prop :=
  ∀ s ∈ Y, ∀ I, regret μ β base γ q s I ≤ L

/-- A finite baseline radius supplies every terminal problem and a common upper bound.
Thus the tree results apply even if the worst answer is never realized. -/
theorem factor_terminal {γ R : ℝ} (hg : 0 < γ) (ho : Optimal μ β base R) :
    ∃ r : Set S → ℝ, (∀ Y : Set S, Optimal μ (fun s : Y ↦ β s.val)
        (fun s ↦ base s.val) (r Y)) ∧
      Terminal (price μ β base γ) (fun Y ↦ (r Y) ^ 2 / (2 * γ)) := by
  obtain ⟨hr, p, hp⟩ := ho.1
  have ex (Y : Set S) : ∃ x, Optimal μ (fun s : Y ↦ β s.val) (fun s ↦ base s.val) x := by
    apply exists_optimal
    refine ⟨R, hr, p, (meets_iff _ _ _ _ _).mpr ?_⟩
    exact fun s ↦ (meets_iff _ _ _ _ _).mp hp s.val
  choose r h using ex
  refine ⟨r, h, ?_, R ^ 2 / (2 * γ), ?_⟩
  · intro Y hy
    have : Nonempty Y := hy.to_subtype
    have hw := welfare_iff _ _ _ hg (h Y)
    constructor
    · obtain ⟨q, hq⟩ := (hw _).mpr le_rfl
      exact ⟨q, fun s hs I ↦ hq ⟨s, hs⟩ I⟩
    · rintro L ⟨q, hq⟩
      exact (hw L).mp ⟨q, fun s I ↦ hq s.val s.property I⟩
  · intro Y hy
    have : Nonempty Y := hy.to_subtype
    have : Nonempty S := ⟨hy.choose⟩
    obtain ⟨q, hq⟩ := (welfare_iff _ _ _ hg ho _).mpr le_rfl
    exact (welfare_iff _ _ _ hg (h Y) _).mp ⟨q, fun s I ↦ hq s.val I⟩

/-- An optimal research tree exists. Its net gain over the original minimax
benchmark is nonnegative because the investor can always act immediately. -/
theorem optimal_research [Nonempty S] {γ R : ℝ} (hg : 0 < γ) (ho : Optimal μ β base R)
    (hb : 0 ≤ B) (signals : ∀ j, S → D j) (fees : J → ℝ) (menu : Finset J) :
    ∃ a L, Works signals fees (price μ β base γ) a Set.univ menu B L ∧
      L ≤ R ^ 2 / (2 * γ) ∧ ∀ b z,
        Works signals fees (price μ β base γ) b Set.univ menu B z → L ≤ z := by
  obtain ⟨_, _, h⟩ := factor_terminal μ β base hg ho
  have hi := attainment (report := signals) (cost := fees) (M := menu) h Set.univ_nonempty hb
  obtain ⟨a, ha⟩ := hi.1
  obtain ⟨p, hp⟩ := (welfare_iff _ _ _ hg ho _).mpr le_rfl
  exact ⟨a, _, ha, hi.2 ⟨.stop p, by rw [Works]; exact fun s _ I ↦ hp s I⟩,
    fun b _ hz ↦ hi.2 ⟨b, hz⟩⟩

end MathEconLibExamples.ResearchTree
