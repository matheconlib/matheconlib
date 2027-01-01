/-
Copyright (c) 2026 Arthur Freitas Ramos, David Barros Hulak,
Ruy Jose Guerra Barretto de Queiroz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arthur Freitas Ramos, David Barros Hulak, Ruy Jose Guerra Barretto de Queiroz
-/
module

public import MathEconLib.ForMathlib.Combinatorics.Quiver.Path.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Potentials on a quiver that is not strongly connected

These clients import only the path-potential module. The quiver below has vertices `a`, `b` and
`c n` for every natural number `n`, with arrows `a ⟶ c n` of weight `-n` and `c n ⟶ b` of
weight zero. Its only closed paths are empty, so it has no negative cycle. It has no potential
either: a potential would need `φ b - φ a ≤ -n` for every `n`. The quiver is not strongly
connected, so the connectivity hypothesis of `Quiver.hasNoNegativeCycle_iff_exists_potential`
cannot be dropped for infinite quivers.

The results with prescribed bounds do not need strong connectivity. They are checked on two vertices
joined by a single arrow, and their general signatures are pinned at the end.
-/

@[expose] public section

namespace MathEconLibTest.ForMathlib.Quiver.Potential

/-- Two vertices `a` and `b`, joined through the vertices `c n`. -/
inductive Fan
  | a
  | b
  | c (n : ℕ)

instance : Quiver Fan where
  Hom
    | .a, .c _ => Unit
    | .c _, .b => Unit
    | _, _ => Empty

/-- The arrow `a ⟶ c n` weighs `-n`, and the arrows into `b` weigh zero. -/
def fanWeight {x y : Fan} (_ : x ⟶ y) : ℝ :=
  match x, y with
  | .a, .c n => -n
  | _, _ => 0

/-- Every arrow increases this rank. -/
def rank : Fan → ℕ
  | .a => 0
  | .c _ => 1
  | .b => 2

theorem rank_lt {x y : Fan} (e : x ⟶ y) : rank x < rank y := by
  cases x <;> cases y <;> first | (simp [rank]; done) | exact Empty.elim e

theorem rank_add_length_le {x y : Fan} (p : Quiver.Path x y) : rank x + p.length ≤ rank y := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have := rank_lt e
    rw [Quiver.Path.length_cons]
    omega

theorem fan_hasNoNegativeCycle : Quiver.HasNoNegativeCycle fanWeight := by
  intro x p
  have := rank_add_length_le p
  rw [Quiver.Path.eq_nil_of_length_zero p (by omega), Quiver.Path.addWeight_nil]

theorem fan_not_exists_potential :
    ¬ ∃ φ : Fan → ℝ, ∀ {s t : Fan} (e : s ⟶ t), φ t - φ s ≤ fanWeight e := by
  rintro ⟨φ, hφ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (φ .a - φ .b)
  have h₁ := hφ (s := .a) (t := .c n) ()
  have h₂ := hφ (s := .c n) (t := .b) ()
  simp only [fanWeight] at h₁ h₂
  linarith

theorem not_isStronglyConnected_fan : ¬ Quiver.IsStronglyConnected Fan := fun h ↦ by
  obtain ⟨p⟩ := h .b .a
  have := rank_add_length_le p
  simp [rank] at this

/-- Without strong connectivity, no negative cycle does not give a potential. -/
example : ¬ (Quiver.HasNoNegativeCycle fanWeight ↔
    ∃ φ : Fan → ℝ, ∀ {s t : Fan} (e : s ⟶ t), φ t - φ s ≤ fanWeight e) :=
  fun h ↦ fan_not_exists_potential (h.1 fan_hasNoNegativeCycle)

/-! ## Prescribed bounds on a quiver that is not strongly connected -/

/-- Two vertices joined by the single arrow `a ⟶ b`. -/
inductive Edge
  | a
  | b

instance : Quiver Edge where
  Hom
    | .a, .b => Unit
    | _, _ => Empty

theorem not_isStronglyConnected_edge : ¬ Quiver.IsStronglyConnected Edge := fun h ↦ by
  obtain ⟨p⟩ := h .b .a
  cases p with
  | cons q e => cases ‹Edge› <;> exact Empty.elim e

/-- The function on the two vertices with values `r` and `s`. -/
def edgeValues (r s : ℝ) : Edge → ℝ
  | .a => r
  | .b => s

theorem edgeValues_sub_le {r s : ℝ} (h : s - r ≤ 1) {x y : Edge} (e : x ⟶ y) :
    edgeValues r s y - edgeValues r s x ≤ 1 := by
  cases x <;> cases y <;> first | exact Empty.elim e | exact h

theorem edge_reachable (t : Edge) : ∃ _ : Unit, Nonempty (Quiver.Path Edge.a t) := by
  cases t
  exacts [⟨(), ⟨.nil⟩⟩, ⟨(), ⟨.cons .nil ()⟩⟩]

theorem edge_coreachable (t : Edge) : ∃ _ : Unit, Nonempty (Quiver.Path t Edge.b) := by
  cases t
  exacts [⟨(), ⟨.cons .nil ()⟩⟩, ⟨(), ⟨.nil⟩⟩]

/-- With weight `1` and only the cap `φ a ≤ 0`, the greatest potential is `0` at `a` and `1` at
`b`. -/
theorem upperPotential_edge :
    Quiver.upperPotential (fun {_ _ : Edge} _ ↦ 1) (fun _ : Unit ↦ .a) (fun _ ↦ 0) =
      edgeValues 0 1 := by
  refine (Quiver.isGreatest_upperPotential edge_reachable fun t ↦
    ⟨edgeValues 0 1 t, Set.forall_mem_range.2 fun q ↦ ?_⟩).unique
    ⟨⟨edgeValues_sub_le (by norm_num), fun _ ↦ le_rfl⟩, fun φ h t ↦ ?_⟩
  · simpa [edgeValues] using
      q.2.sub_le_addWeight (edgeValues_sub_le (r := 0) (s := 1) (by norm_num))
  · have h₁ := h.1 (s := .a) (t := .b) ()
    have h₂ := h.2 ()
    cases t <;> simp only [edgeValues] <;> linarith

/-- With weight `1` and only the floor `0 ≤ φ b`, the least potential is `-1` at `a` and `0` at
`b`. -/
theorem lowerPotential_edge :
    Quiver.lowerPotential (fun {_ _ : Edge} _ ↦ 1) (fun _ : Unit ↦ .b) (fun _ ↦ 0) =
      edgeValues (-1) 0 := by
  refine (Quiver.isLeast_lowerPotential edge_coreachable fun t ↦
    ⟨edgeValues (-1) 0 t, Set.forall_mem_range.2 fun q ↦ ?_⟩).unique
    ⟨⟨edgeValues_sub_le (by norm_num), fun _ ↦ le_rfl⟩, fun φ h t ↦ ?_⟩
  · have := q.2.sub_le_addWeight (edgeValues_sub_le (r := -1) (s := 0) (by norm_num))
    simp only [edgeValues] at this ⊢
    linarith
  · have h₁ := h.1 (s := .a) (t := .b) ()
    have h₂ := h.2 ()
    cases t <;> simp only [edgeValues] <;> linarith

/-- With both bounds, the feasible values are `[-1, 0]` at `a` and `[0, 1]` at `b`. -/
example (t : Edge) :
    (fun φ : Edge → ℝ ↦ φ t) '' {φ | (∀ {x y : Edge} (_ : x ⟶ y), φ y - φ x ≤ 1) ∧
        (∀ _ : Unit, φ .a ≤ 0) ∧ ∀ _ : Unit, 0 ≤ φ .b} =
      Set.Icc (edgeValues (-1) 0 t) (edgeValues 0 1 t) := by
  rw [← upperPotential_edge, ← lowerPotential_edge]
  exact Quiver.image_potential_bounds edge_reachable edge_coreachable
    ((Quiver.exists_potential_bounds_iff edge_reachable edge_coreachable).1
      ⟨edgeValues 0 0, edgeValues_sub_le (by norm_num), fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩) t

/-! ## Signatures of the results with prescribed bounds -/

section Signatures

variable {V ι κ : Type*} [Quiver V] {w : ∀ {i j : V}, (i ⟶ j) → ℝ} {x : ι → V} {u : ι → ℝ}
  {y : κ → V} {l : κ → ℝ}

example (t : V) : Quiver.upperPotential w x u t =
    ⨅ q : Σ i, Quiver.Path (x i) t, u q.1 + q.2.addWeight w := rfl

example (t : V) : Quiver.lowerPotential w y l t =
    ⨆ q : Σ j, Quiver.Path t (y j), l q.1 - q.2.addWeight w := rfl

example (hx : ∀ t, ∃ i, Nonempty (Quiver.Path (x i) t))
    (hb : ∀ t, BddBelow (Set.range fun q : Σ i, Quiver.Path (x i) t ↦ u q.1 + q.2.addWeight w)) :
    IsGreatest {φ : V → ℝ | (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧ ∀ i, φ (x i) ≤ u i}
      (Quiver.upperPotential w x u) :=
  Quiver.isGreatest_upperPotential hx hb

example (hy : ∀ t, ∃ j, Nonempty (Quiver.Path t (y j)))
    (hb : ∀ t, BddAbove (Set.range fun q : Σ j, Quiver.Path t (y j) ↦ l q.1 - q.2.addWeight w)) :
    IsLeast {φ : V → ℝ | (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧ ∀ j, l j ≤ φ (y j)}
      (Quiver.lowerPotential w y l) :=
  Quiver.isLeast_lowerPotential hy hb

example (hx : ∀ t, ∃ i, Nonempty (Quiver.Path (x i) t))
    (hy : ∀ t, ∃ j, Nonempty (Quiver.Path t (y j))) :
    (∃ φ : V → ℝ, (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧
        (∀ i, φ (x i) ≤ u i) ∧ ∀ j, l j ≤ φ (y j)) ↔
      ∀ i j (p : Quiver.Path (x i) (y j)), l j - u i ≤ p.addWeight w :=
  Quiver.exists_potential_bounds_iff hx hy

example (hx : ∀ t, ∃ i, Nonempty (Quiver.Path (x i) t))
    (hy : ∀ t, ∃ j, Nonempty (Quiver.Path t (y j)))
    (h : ∀ i j (p : Quiver.Path (x i) (y j)), l j - u i ≤ p.addWeight w) (t : V) :
    (fun φ : V → ℝ ↦ φ t) '' {φ | (∀ {s t : V} (e : s ⟶ t), φ t - φ s ≤ w e) ∧
        (∀ i, φ (x i) ≤ u i) ∧ ∀ j, l j ≤ φ (y j)} =
      Set.Icc (Quiver.lowerPotential w y l t) (Quiver.upperPotential w x u t) :=
  Quiver.image_potential_bounds hx hy h t

example (a t : V) [Nonempty (Quiver.Path a t)] (h : Quiver.HasNoNegativeCycle w)
    (q : Quiver.Path t a) :
    Quiver.upperPotential w (fun _ : Unit ↦ a) (fun _ ↦ 0) t = Quiver.pathPotential w a t :=
  Quiver.upperPotential_unit a t h q

example [Nonempty ι] (hV : Quiver.IsStronglyConnected V) (h : Quiver.HasNoNegativeCycle w) (t : V)
    (hb : BddBelow (Set.range fun q : Σ i, Quiver.Path (x i) t ↦ u q.1 + q.2.addWeight w)) :
    Quiver.upperPotential w x u t = ⨅ i, u i + Quiver.pathPotential w (x i) t :=
  Quiver.upperPotential_eq hV h x u t hb

example [Nonempty κ] (hV : Quiver.IsStronglyConnected V) (h : Quiver.HasNoNegativeCycle w) (t : V)
    (hb : BddAbove (Set.range fun q : Σ j, Quiver.Path t (y j) ↦ l q.1 - q.2.addWeight w)) :
    Quiver.lowerPotential w y l t = ⨆ j, l j - Quiver.pathPotential w t (y j) :=
  Quiver.lowerPotential_eq hV h y l t hb

example {α : Type*} {c : α → α → ℝ} (h0 : ∀ a, c a a = 0)
    (ht : ∀ a b d, c a d ≤ c a b + c b d) (x : ι → α) (l u : ι → ℝ) :
    (∃ f : α → ℝ, (∀ a b, f b - f a ≤ c a b) ∧ ∀ i, f (x i) ∈ Set.Icc (l i) (u i)) ↔
      ∀ i j, l j - u i ≤ c (x i) (x j) :=
  Quiver.Complete.exists_mem_Icc_iff h0 ht x l u

end Signatures

end MathEconLibTest.ForMathlib.Quiver.Potential

end
