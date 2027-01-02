/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
module

public import MathEconLib.Probability.FinDist.Expect
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Exactness of the single potential for point shipments

L. V. Kantorovich, О перемещении масс (1942), reprint in Zap. Nauchn. Sem.
POMI 312 (2004), pp. 11–12, gives a one-function certificate for transport.
A. M. Faden, The Abstract Transportation Problem (1969), p. 6 n. 7,
gives a three-site counterexample for nonmetric costs. Compare V. L. Levin,
Sb. Math. 188(4) (1997), theorem 5.5, for the related distinction between
fixed marginal differences and fixed marginals.

Each point-to-point shipment is the only coupling of its two unit masses.
The theorem below characterizes exactness on all such shipments. It makes no
assertion about existence of optimal couplings for general measures.
-/

@[expose] public section

namespace MathEconLib.Examples.Decision.PointShipmentPotential

variable {X : Type*} {c : X → X → ℝ}

/-- An admissible utility change is bounded in both directions by each quoted cost. -/
def Feasible (c : X → X → ℝ) (u : X → ℝ) : Prop :=
  ∀ x y, |u y - u x| ≤ c x y

/-- The potential may depend on the shipment. -/
def ExactOn (c : X → X → ℝ) (x z : X) : Prop :=
  ∃ u : X → ℝ, Feasible c u ∧ u z - u x = c x z

/-- An intermediate site limits the price difference even if no mass is sent there. -/
theorem via {u : X → ℝ} (hu : Feasible c u) (x y z : X) :
    u z - u x ≤ c x y + c y z := by
  linarith [(abs_le.mp (hu x y)).2, (abs_le.mp (hu y z)).2]

/-- Exactness for all ordered pairs forces precisely the pseudometric axioms.
No sign, symmetry or diagonal assumptions are needed in the forward implication. -/
theorem exact_iff (c : X → X → ℝ) :
    (∀ x z, ExactOn c x z) ↔
    (∀ x, c x x = 0) ∧ (∀ x y, c x y = c y x) ∧
    (∀ x y z, c x z ≤ c x y + c y z) := by
  constructor
  · intro h
    have reverse (x y : X) : c x y ≤ c y x := by
      obtain ⟨u, hu, eq⟩ := h x y
      linarith [(abs_le.mp (hu y x)).1]
    refine ⟨fun x => ?_, fun x y => le_antisymm (reverse x y) (reverse y x), fun x y z => ?_⟩
    · obtain ⟨u, _, eq⟩ := h x x
      exact eq.symm.trans (sub_self _)
    · obtain ⟨u, hu, eq⟩ := h x z
      exact eq ▸ via hu x y z
  · rintro ⟨diag, sym, tri⟩ x z
    refine ⟨c x, fun y w => abs_le.mpr ?_, by rw [diag, sub_zero]⟩
    constructor <;> linarith [tri x y w, tri x w y, sym y w]

/-- Lower envelope of the price-adjusted cost columns. No nonemptiness
hypothesis is needed because the column index is itself a site. -/
theorem envelope [Finite X] (c : X → X → ℝ) (a : X → ℝ) :
    ∃ u : X → ℝ, (∀ x y, u y ≤ c x y - a x) ∧ ∀ y, ∃ x, u y = c x y - a x := by
  classical
  let := Fintype.ofFinite X
  have aux (y : X) : ∃ p : ℝ, (∀ x, p ≤ c x y - a x) ∧ ∃ x, p = c x y - a x := by
    obtain ⟨i, _, hm⟩ := Finset.univ.exists_min_image (fun j => c j y - a j)
      ⟨y, Finset.mem_univ _⟩
    exact ⟨c i y - a i, fun x => hm x (Finset.mem_univ _), i, rfl⟩
  choose u hu using aux
  exact ⟨u, fun x y => (hu y).1 x, fun y => (hu y).2⟩

/-- All two-price lower bounds can be dominated by a single potential precisely
when every point shipment can be priced exactly. In particular the same potential
preserves every tight pair simultaneously, whatever the shipment support. -/
theorem prices_iff [Finite X] (c : X → X → ℝ) :
    (∀ x z, ExactOn c x z) ↔
      ∀ a b : X → ℝ, (∀ x y, a x + b y ≤ c x y) →
        ∃ u, Feasible c u ∧ ∀ x y, a x + b y ≤ u y - u x := by
  constructor
  · intro h a b hab
    obtain ⟨diag, sym, tri⟩ := (exact_iff c).mp h
    obtain ⟨u, hu, att⟩ := envelope c a
    have step (x y : X) : u y - u x ≤ c x y := by
      obtain ⟨i, hi⟩ := att x
      linarith [hu i y, tri i x y]
    refine ⟨u, fun x y => abs_le.mpr ⟨?_, step x y⟩, fun x y => ?_⟩
    · linarith [step y x, sym y x]
    · obtain ⟨i, hi⟩ := att y
      linarith [hab i y, hu x x, diag x]
  · intro h x y
    obtain ⟨a, ha, att⟩ := envelope (fun i j => c j i) (c x)
    obtain ⟨u, hu, dom⟩ := h a (c x) (fun i j => (le_sub_iff_add_le.mp (ha j i)))
    obtain ⟨i, hi⟩ := att x
    refine ⟨u, hu, le_antisymm (abs_le.mp (hu x y)).2 ?_⟩
    linarith [dom x y]

open MathEconLib.Probability

/-- With a single source and any finite destination law, direct shipping cost is
the largest feasible expected gain exactly when point shipments admit certificates.
The canonical maximizer for each source works for all destination laws at once. -/
theorem destination_iff [Fintype X] (c : X → X → ℝ) :
    (∀ x z, ExactOn c x z) ↔
    ∀ (x : X) (μ : FinDist X),
      (∀ u, Feasible c u → μ.expect u - u x ≤ μ.expect (c x)) ∧
      ∃ u, Feasible c u ∧ μ.expect u - u x = μ.expect (c x) := by
  classical
  constructor
  · intro h x μ
    obtain ⟨diag, sym, tri⟩ := (exact_iff c).mp h
    constructor
    · intro u hu
      have bound := μ.expect_mono (fun y => u y - u x) (c x)
        (fun y => (abs_le.mp (hu x y)).2)
      rw [μ.expect_sub u (fun _ => u x), μ.expect_const] at bound
      exact bound
    · refine ⟨c x, fun y w => abs_le.mpr ?_, by rw [diag, sub_zero]⟩
      constructor <;> linarith [tri x y w, tri x w y, sym y w]
  · intro h x z
    obtain ⟨u, hu, eq⟩ := (h x (FinDist.pure z)).2
    rw [FinDist.expect_pure, FinDist.expect_pure] at eq
    exact ⟨u, hu, eq⟩

/-- Faden's three direct quotes, completed by symmetry and a zero diagonal. -/
noncomputable def quote3 (x y : Fin 3) : ℝ :=
  if x = y then 0 else if x = 1 ∨ y = 1 then 1 else 3

theorem quote3_basic :
    (∀ x, quote3 x x = 0) ∧ (∀ x y, quote3 x y = quote3 y x) ∧
    (∀ x y, 0 ≤ quote3 x y) := by
  refine ⟨fun x => by simp [quote3], fun x y => ?_, fun x y => ?_⟩
  · unfold quote3
    by_cases h : x = y
    · subst y
      rfl
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), or_comm]
  · unfold quote3
    split_ifs <;> norm_num

/-- The direct quote is three. Two is an upper bound on the certified increase. -/
theorem faden_obstruction : ¬ ExactOn quote3 0 2 := by
  rintro ⟨u, hu, eq⟩
  have bad : quote3 0 2 ≤ quote3 0 1 + quote3 1 2 := eq ▸ via hu 0 1 2
  norm_num [quote3] at bad

/-- The bound two is attainable, so the certificate loses exactly one unit. -/
theorem faden_sharp :
    (∀ u, Feasible quote3 u → u 2 - u 0 ≤ 2) ∧
    ∃ u, Feasible quote3 u ∧ u 2 - u 0 = 2 := by
  constructor
  · intro u hu
    have h := via hu 0 1 2
    norm_num [quote3] at h
    exact sub_le_iff_le_add.mpr h
  · refine ⟨fun i => (i.val : ℝ), fun x y => ?_, by norm_num⟩
    fin_cases x <;> fin_cases y <;> norm_num [quote3, abs_le]

end MathEconLib.Examples.Decision.PointShipmentPotential
