/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Probability.FinDist.Coupling
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

/-!
# A simultaneous maximal coupling for nested finite reports

For a finite laminar family (nested or disjoint cells), a pair of finite
laws admits one joint law that attains the maximal agreement on every
cell. In particular every deterministic report whose fibers belong to
the family attains its ordinary total-variation coupling bound on that
same joint law. Empty cells and null probabilities cause no difficulty.
Nested report levels may have different finite alphabets.

The private finite real-mass transport argument is adapted, with provenance,
from Sven Hardy Benson's `FiniteReporting.laminar_transport` at
`Svyable/mathlib4` commit `2bc65763ddf048337f906e2d14660d86f0274ca9`,
`FiniteReporting.lean`, blob `cd0d1b82d091cef74cc61b5332d7312f85321af6`, lines 136ff.
Only the laminar transport proof is reused. The native FinDist interface,
marginal proofs and report corollaries are supplied here. The companion
was first verified against Bo Cowgill's #1993 exact donor 558dfe5a. The
main-based version uses the merged #1214 Coupling API, with credit to
Tetsuya Kaji and Sven Benson; it does not require #1993. No priority claim is made.
-/

@[expose] public noncomputable section

namespace MathEconLib.Probability.FinDist
open Finset

section RealMass

variable {X : Type*} [Fintype X]

private def Transport (p q : X → ℝ) (w : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧ (∀ x, ∑ y, w x y = p x) ∧ (∀ y, ∑ x, w x y = q y)

private def inside (D : Finset X) (w : X → X → ℝ) := ∑ x ∈ D, ∑ y ∈ D, w x y

private theorem opt_transport (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (H : Finset (Finset X)) :
    ∃ w, Transport p q w ∧ ∀ z, Transport p q z →
      (∑ D ∈ H, inside D z) ≤ ∑ D ∈ H, inside D w := by
  classical
  let K := {w | Transport p q w}
  have cl : IsClosed K := by
    unfold K Transport
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)) ?_
    exact IsClosed.inter (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const)
  have cp : IsCompact K := by
    apply (isCompact_Icc (a := (0 : X → X → ℝ)) (b := fun x _ => p x)).of_isClosed_subset cl
    intro w hw
    refine ⟨hw.1, fun x y => ?_⟩
    change w x y ≤ p x
    rw [← hw.2.1 x]
    exact single_le_sum (fun y _ => hw.1 x y) (mem_univ y)
  have ne : K.Nonempty := by
    refine ⟨fun x y => p x * q y, fun x y => mul_nonneg (hp x) (hq y), ?_, ?_⟩
    · intro x; rw [← mul_sum, hQ, mul_one]
    · intro y; rw [← sum_mul, hP, one_mul]
  have co : Continuous (fun w => ∑ D ∈ H, inside D w) := by unfold inside; fun_prop
  obtain ⟨w, hw, hm⟩ := cp.exists_isMaxOn ne co.continuousOn
  exact ⟨w, hw, fun _ hz => hm hz⟩

open Classical in
private def atom (x y : X) (r : ℝ) (i j : X) :=
  if i = x then if j = y then r else 0 else 0

open Classical in
omit [Fintype X] in
private theorem atom_sum (x y : X) (r : ℝ) (D : Finset X) :
    inside D (atom x y r) = if x ∈ D ∧ y ∈ D then r else 0 := by
  unfold inside atom
  by_cases h : x ∈ D
  · rw [sum_eq_single_of_mem x h]
    · simp [h]
    · intro i _ hi; simp [hi]
  · rw [sum_eq_zero (fun i hi => by
      have e : i ≠ x := fun e => h (e ▸ hi)
      simp [e])]
    simp [h]

private theorem no_exchange (p q : X → ℝ) (H : Finset (Finset X))
    (lam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D)
    (w : X → X → ℝ) (hw : Transport p q w)
    (opt : ∀ z, Transport p q z → (∑ D ∈ H, inside D z) ≤ ∑ D ∈ H, inside D w)
    (C : Finset X) (hC : C ∈ H) (x y u v : X)
    (hx : x ∈ C) (hy : y ∉ C) (hu : u ∉ C) (hv : v ∈ C)
    (hxy : 0 < w x y) (huv : 0 < w u v) : False := by
  classical
  let r := min (w x y) (w u v)
  have hr : 0 < r := lt_min hxy huv
  have hxu : x ≠ u := fun e => hu (e ▸ hx)
  let z := fun i j => w i j - atom x y r i j - atom u v r i j +
    atom x v r i j + atom u y r i j
  have hz : Transport p q z := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have ha (a b : X) : 0 ≤ atom a b r i j := by
        unfold atom; split_ifs <;> first | exact hr.le | exact le_rfl
      apply add_nonneg _ (ha _ _)
      apply add_nonneg _ (ha _ _)
      by_cases h : i = x
      · subst i
        by_cases e : j = y
        · subst j; simp [atom, hxu, r]
        · simpa [atom, hxu, e] using hw.1 x j
      · by_cases a : i = u
        · subst i
          by_cases e : j = v
          · subst j; simp [atom, h, r]
          · simpa [atom, h, e] using hw.1 u j
        · simpa [atom, h, a] using hw.1 i j
    · intro i
      simp only [z, sum_add_distrib, sum_sub_distrib, hw.2.1]
      have ha (a b : X) : ∑ j, atom a b r i j = if i = a then r else 0 := by
        by_cases h : i = a <;> simp [atom, h]
      simp only [ha]
      ring
    · intro j
      simp only [z, sum_add_distrib, sum_sub_distrib, hw.2.2]
      have ha (a b : X) : ∑ i, atom a b r i j = if j = b then r else 0 := by simp [atom]
      simp only [ha]
      ring
  have gain (D : Finset X) : inside D z = inside D w -
      (if x ∈ D ∧ y ∈ D then r else 0) - (if u ∈ D ∧ v ∈ D then r else 0) +
      (if x ∈ D ∧ v ∈ D then r else 0) + (if u ∈ D ∧ y ∈ D then r else 0) := by
    simp only [← atom_sum, inside, z, sum_add_distrib, sum_sub_distrib]
  apply (not_lt_of_ge (opt z hz))
  refine sum_lt_sum ?_ ⟨C, hC, ?_⟩
  · intro D hD
    rw [gain]
    rcases lam C hC D hD with h | h | h
    · simp only [h hx, h hv, true_and, and_true]
      by_cases a : u ∈ D <;> by_cases b : y ∈ D <;> simp [a, b]
      linarith
    · have hy' : y ∉ D := fun e => hy (h e)
      have hu' : u ∉ D := fun e => hu (h e)
      simp [hy', hu']
      split <;> linarith
    · have hx' := Finset.disjoint_left.mp h hx
      have hv' := Finset.disjoint_left.mp h hv
      simp [hx', hv']
      split <;> linarith
  · rw [gain]
    simp [hx, hy, hu, hv, hr]


/-- A common coupling saturates the sharp overlap bound on every laminar cell. -/
private theorem laminar_transport (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (H : Finset (Finset X))
    (lam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D) :
    ∃ w, Transport p q w ∧ ∀ C ∈ H, (∑ x ∈ C, ∑ y ∈ C, w x y) =
      min (∑ x ∈ C, p x) (∑ y ∈ C, q y) := by
  classical
  obtain ⟨w, hw, opt⟩ := opt_transport p q hp hq hP hQ H
  refine ⟨w, hw, fun C hC => ?_⟩
  have leP : inside C w ≤ ∑ x ∈ C, p x := by
    apply sum_le_sum
    intro x _
    rw [← hw.2.1 x]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hw.1 x y)
  have leQ : inside C w ≤ ∑ y ∈ C, q y := by
    unfold inside
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    rw [← hw.2.2 y]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hw.1 x y)
  change inside C w = _
  apply le_antisymm (le_min leP leQ)
  by_contra! hl
  have out : ∃ x ∈ C, ∃ y ∉ C, 0 < w x y := by
    by_contra! h
    apply (not_le_of_gt (lt_min_iff.mp hl).1)
    apply sum_le_sum
    intro x hx
    rw [← hw.2.1 x]
    exact le_of_eq (sum_subset (subset_univ C)
      (fun y _ hy => le_antisymm (h x hx y hy) (hw.1 x y))).symm
  obtain ⟨x,hx,y,hy,hxy⟩ := out
  apply (not_le_of_gt (lt_min_iff.mp hl).2)
  unfold inside
  conv => rhs; rw [sum_comm]
  apply sum_le_sum
  intro v hv
  rw [← hw.2.2 v]
  refine le_of_eq (sum_subset (subset_univ C) ?_).symm
  intro u _ hu
  exact le_antisymm (le_of_not_gt (no_exchange p q H lam w hw opt C hC x y u v hx hy hu hv hxy))
    (hw.1 u v)


end RealMass

section Native

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem probEvent_finset (d : FinDist α) (C : Finset α) :
    d.probEvent {x | x ∈ C} = ∑ x ∈ C, d.pmf x := by
  rw [probEvent_eq_sum_filter]
  have h : univ.filter (fun x : α => x ∈ ({x | x ∈ C} : Set α)) = C := by
    ext x
    simp
  rw [h]
  simp only [pmf_eq_coe]

/-- One native FinDist joint law simultaneously saturates every laminar
cell's overlap, with the original distributions as its two marginals. -/
theorem exists_laminar_coupling (p q : FinDist α) (H : Finset (Finset α))
    (hlam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D) :
    ∃ J : FinDist (α × α), J.map Prod.fst = p ∧ J.map Prod.snd = q ∧
      ∀ C ∈ H, J.probEvent {z | z.1 ∈ C ∧ z.2 ∈ C} =
        min (p.probEvent {x | x ∈ C}) (q.probEvent {x | x ∈ C}) := by
  classical
  obtain ⟨w, hw, hs⟩ := laminar_transport p.pmf q.pmf p.nonneg q.nonneg p.sum_one q.sum_one H hlam
  let J : FinDist (α × α) :=
    ⟨fun z => w z.1 z.2, fun z => hw.1 z.1 z.2, by
      rw [Fintype.sum_prod_type]
      simp only [hw.2.1, p.sum_one]⟩
  have hfst : J.map Prod.fst = p := FinDist.ext _ _ fun a => by
    rw [map_pmf_eq_probEvent, probEvent_eq_sum_ite, Fintype.sum_prod_type_right, ← hw.2.1 a]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [J, ← pmf_eq_coe]
  have hsnd : J.map Prod.snd = q := FinDist.ext _ _ fun b => by
    rw [map_pmf_eq_probEvent, probEvent_eq_sum_ite, Fintype.sum_prod_type, ← hw.2.2 b]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [J, ← pmf_eq_coe]
  refine ⟨J, hfst, hsnd, fun C hC => ?_⟩
  rw [probEvent_finset, probEvent_finset, ← hs C hC, probEvent_eq_sum_ite,
    Fintype.sum_prod_type]
  change (∑ x, ∑ y, if x ∈ C ∧ y ∈ C then w x y else 0) = _
  have hf : univ.filter (fun x : α => x ∈ C) = C := by ext x; simp
  have hrow (x : α) :
      (∑ y, if x ∈ C ∧ y ∈ C then w x y else 0) =
        if x ∈ C then ∑ y ∈ C, w x y else 0 := by
    by_cases hx : x ∈ C
    · simp only [hx, true_and, ite_true]
      rw [← Finset.sum_filter, hf]
    · simp [hx]
  simp_rw [hrow]
  rw [← Finset.sum_filter, hf]

private theorem event_inter_add_diff {Z : Type*} [Fintype Z] (d : FinDist Z)
    (A B : Set Z) [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] :
    d.probEvent {x | x ∈ A ∧ x ∈ B} + d.probEvent {x | x ∈ A ∧ x ∉ B} =
      d.probEvent A := by
  simp only [probEvent_eq_sum_ite, ← Finset.sum_add_distrib, Set.mem_ofPred_eq]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

/-- Saturation of the overlap of each report fiber makes that report coupling
maximal, on the original common probability space. -/
private theorem maximal_report_of_saturation {Z β : Type*} [Fintype Z]
    [Fintype β] [DecidableEq β] (d : FinDist Z) (X Y : Z → β)
    (h : ∀ b, d.probEvent {z | X z = b ∧ Y z = b} =
      min (d.probEvent {z | X z = b}) (d.probEvent {z | Y z = b})) :
    d.probEvent {z | X z ≠ Y z} = (d.map X).tv (d.map Y) := by
  classical
  apply (probEvent_ne_eq_tv_map_iff d X Y).2
  intro b
  let A : Set Z := {z | X z = b}
  let B : Set Z := {z | Y z = b}
  have hAB := event_inter_add_diff d A B
  have hBA := event_inter_add_diff d B A
  have hsat : d.probEvent {z | z ∈ A ∧ z ∈ B} =
      min (d.probEvent A) (d.probEvent B) := h b
  have hswap : d.probEvent {z | z ∈ B ∧ z ∈ A} =
      d.probEvent {z | z ∈ A ∧ z ∈ B} := by
    simp only [probEvent_eq_sum_ite, Set.mem_ofPred_eq, and_comm]
  rw [hswap] at hBA
  rcases le_total (d.probEvent A) (d.probEvent B) with hab | hab
  · left
    apply (probEvent_diff_eq_zero_iff (d := d) (e := A) (e' := B)).1
    rw [min_eq_left hab] at hsat
    linarith
  · right
    apply (probEvent_diff_eq_zero_iff (d := d) (e := B) (e' := A)).1
    rw [min_eq_right hab] at hsat
    linarith

private theorem expect_indicator_eq_pmf {Z : Type*} [Fintype Z] [DecidableEq Z]
    (d : FinDist Z) (b : Z) :
    d.expect (fun z => if z = b then (1 : ℝ) else 0) = d.pmf b := by
  rw [expect_eq_sum]
  simp [smul_eq_mul, mul_ite]

/-- The marginal pushforward identity is needed only locally here. This
proof uses the existing expectation API, avoiding a competing public
`map_map` declaration while #1993 remains under review. -/
private theorem report_map_of_marginal {Z Y W : Type*} [Fintype Z]
    [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (J : FinDist Z) (p : FinDist Y) (g : Z → Y) (f : Y → W) (h : J.map g = p) :
    J.map (f ∘ g) = p.map f := by
  apply FinDist.ext
  intro b
  let test : W → ℝ := fun z => if z = b then 1 else 0
  calc
    _ = (J.map (f ∘ g)).expect test := (expect_indicator_eq_pmf _ b).symm
    _ = J.expect (test ∘ (f ∘ g)) := expect_map J (f ∘ g) test
    _ = J.expect ((test ∘ f) ∘ g) := rfl
    _ = (J.map g).expect (test ∘ f) := (expect_map J g (test ∘ f)).symm
    _ = (p.map f).expect test := by rw [h, expect_map]
    _ = _ := expect_indicator_eq_pmf _ b

/-- All finite deterministic reports with fibers in a common finite laminar
family attain the TV coupling bound on the same joint law. The report index
need not be finite, provided that the family of cells is finite. -/
theorem exists_laminar_maximal_reports {ι : Type*} {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (p q : FinDist α)
    (H : Finset (Finset α))
    (hlam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D)
    (f : ∀ i, α → β i)
    (hFib : ∀ i b, univ.filter (fun x => f i x = b) ∈ H) :
    ∃ J : FinDist (α × α), J.map Prod.fst = p ∧ J.map Prod.snd = q ∧
      ∀ i, J.probEvent {z | f i z.1 ≠ f i z.2} = (p.map (f i)).tv (q.map (f i)) := by
  classical
  obtain ⟨J, hp, hq, hs⟩ := exists_laminar_coupling p q H hlam
  refine ⟨J, hp, hq, fun i => ?_⟩
  let X : α × α → β i := f i ∘ Prod.fst
  let Y : α × α → β i := f i ∘ Prod.snd
  have hX : J.map X = p.map (f i) := report_map_of_marginal J p Prod.fst (f i) hp
  have hY : J.map Y = q.map (f i) := report_map_of_marginal J q Prod.snd (f i) hq
  have h : ∀ b, J.probEvent {z | X z = b ∧ Y z = b} =
      min (J.probEvent {z | X z = b}) (J.probEvent {z | Y z = b}) := by
    intro b
    have hcell := hs (univ.filter (fun x => f i x = b)) (hFib i b)
    rw [← map_pmf_eq_probEvent J X b, ← map_pmf_eq_probEvent J Y b, hX, hY,
      map_pmf_eq_probEvent p (f i) b, map_pmf_eq_probEvent q (f i) b]
    simpa [X, Y] using hcell
  have hm := maximal_report_of_saturation J X Y h
  rw [hX, hY] at hm
  exact hm

/-- For a finite ordered hierarchy, simultaneous maximality follows directly
from refinement: higher-index reports determine every lower-index report.
The output alphabet may vary across levels. -/
theorem exists_nested_maximal_reports {ι : Type*} [Finite ι] [LinearOrder ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (p q : FinDist α) (f : ∀ i, α → β i)
    (hrefine : ∀ i j, i ≤ j → ∀ x y, f j x = f j y → f i x = f i y) :
    ∃ J : FinDist (α × α), J.map Prod.fst = p ∧ J.map Prod.snd = q ∧
      ∀ i, J.probEvent {z | f i z.1 ≠ f i z.2} = (p.map (f i)).tv (q.map (f i)) := by
  classical
  let := Fintype.ofFinite ι
  let cells (i : ι) : Finset (Finset α) :=
    (univ : Finset (β i)).image (fun b => univ.filter (fun x => f i x = b))
  let H := (univ : Finset ι).biUnion cells
  refine exists_laminar_maximal_reports p q H ?_ f ?_
  · intro C hC D hD
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hC
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hD
    obtain ⟨b, _, rfl⟩ := mem_image.mp hi
    obtain ⟨d, _, rfl⟩ := mem_image.mp hj
    by_cases hd : _root_.Disjoint (univ.filter (fun x => f i x = b))
      (univ.filter (fun x => f j x = d))
    · exact Or.inr (Or.inr hd)
    have hex : ∃ x : α, f i x = b ∧ f j x = d := by
      by_contra! hh
      apply hd
      rw [Finset.disjoint_left]
      intro x hx hy
      exact hh x (mem_filter.mp hx).2 (mem_filter.mp hy).2
    obtain ⟨x, hxi, hxj⟩ := hex
    rcases le_total i j with hij | hji
    · apply Or.inr
      apply Or.inl
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (hrefine i j hij y x
        ((mem_filter.mp hy).2.trans hxj.symm)).trans hxi⟩
    · apply Or.inl
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (hrefine j i hji y x
        ((mem_filter.mp hy).2.trans hxi.symm)).trans hxj⟩
  · intro i b
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨b, mem_univ _, rfl⟩⟩

end Native

end MathEconLib.Probability.FinDist
