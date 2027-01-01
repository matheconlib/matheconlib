/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Settling debts with the fewest payments

Each party in a finite network has a net balance, positive if it owes and negative if it is
owed. Only parties joined in the network may pay each other. How few payments settle every
balance, and does using fewer payments mean moving more cash?

* `exists_plan_iff`: the balances can be settled exactly when they sum to zero on each connected
  component of the network.
* `exists_plan_le_iff`: `k` payments suffice exactly when the `n` parties divide into at least
  `n - k` groups, each connected in the network and each with balances summing to zero.
* `IsPlan.exists_le_numPayments_volume_eq`: if any two parties may pay each other, a single plan
  attains both the fewest payments and the least cash. This can fail on a restricted network; see
  `MathEconLibExamples.Optimization.RingSettlement`.

The first two results allow amounts in any commutative group, so one payment may carry several
currencies.

## References

For a complete network with one currency, the relation between transfers and zero-sum groups is
classical. See Tom Verhoeff (2004), *Settling Multiple Debts Efficiently: An Invitation to
Computing Science*, *Informatics in Education* **3**(1), 105–126,
[DOI: 10.15388/infedu.2004.08](https://doi.org/10.15388/infedu.2004.08), which also discusses the
computational hardness of finding the groups. The Harvard thesis *Settling Debts Efficiently:
Zero-Sum Set Packing* ([DASH](http://nrs.harvard.edu/urn-3:HUL.InstRepos:38811480)) studies
payments restricted to the edges of a graph.
-/

@[expose] public section

open Finset

namespace MathEconLib.Settlement

variable {V A : Type*} [Fintype V] [AddCommGroup A]

/-- A payment plan on the network `G` that settles the net balances `b`.

`f u v` is the net amount that `u` pays `v`, so a receipt is a negative payment. Only parties
joined in `G` may pay each other, and `b u` is what `u` owes in total. Amounts live in any
commutative group: take `ι → ℝ` to let one payment carry several currencies. -/
structure IsPlan (G : SimpleGraph V) (b : V → A) (f : V → V → A) : Prop where
  antisymm : ∀ u v, f v u = -f u v
  allowed : ∀ u v, f u v ≠ 0 → G.Adj u v
  settles : ∀ u, ∑ v, f u v = b u

/-- The pairs of parties that exchange a nonzero payment. -/
def paymentGraph (f : V → V → A) : SimpleGraph V := SimpleGraph.fromRel fun u v => f u v ≠ 0

/-- The number of payments in a plan, one for each pair of parties with a nonzero net payment. -/
noncomputable def numPayments (f : V → V → A) : ℕ := (paymentGraph f).edgeSet.ncard

variable {G : SimpleGraph V} {b : V → A} {f : V → V → A}

/-- Two parties exchange a payment exactly when the plan's net payment between them is nonzero. -/
theorem IsPlan.adj_iff (h : IsPlan G b f) {u v : V} :
    (paymentGraph f).Adj u v ↔ f u v ≠ 0 := by
  rw [paymentGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h1 | h1⟩
    · exact h1
    · rw [h.antisymm v u] ; simpa using h1
  · exact fun h1 => ⟨(h.allowed u v h1).ne, Or.inl h1⟩

/-- A plan makes payments only between parties joined in the network. -/
theorem IsPlan.paymentGraph_le (h : IsPlan G b f) : paymentGraph f ≤ G :=
  fun u v huv => h.allowed u v (h.adj_iff.1 huv)

/-- A set of parties that pays no one outside itself has total balance zero. -/
theorem IsPlan.sum_eq_zero_of_closed (h : IsPlan G b f) (s : Finset V)
    (hs : ∀ u ∈ s, ∀ v, f u v ≠ 0 → v ∈ s) : ∑ u ∈ s, b u = 0 := by
  have h1 : ∑ u ∈ s, b u = ∑ p ∈ s ×ˢ s, f p.1 p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← h.settles u]
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by
      by_contra h2; exact hv (hs u hu v h2)).symm
  rw [h1]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _; simp [h.antisymm p.1 p.2]
  · rintro ⟨u, v⟩ _ h2 h3
    simp only [Prod.mk.injEq] at h3
    exact (h.allowed u v h2).ne h3.2
  · intro p hp; simpa [and_comm] using hp
  · intro p _; rfl

/-- The plan in which `x` pays `a` to `y` and nothing else happens. -/
def pulse [DecidableEq V] (x y : V) (a : A) (u v : V) : A :=
  (if u = x ∧ v = y then a else 0) - (if u = y ∧ v = x then a else 0)

/-- Paying nothing settles zero balances. -/
theorem IsPlan.zero : IsPlan G (0 : V → A) 0 := ⟨by simp, by simp, by simp⟩

/-- Carrying out two plans settles the sum of their balances. -/
theorem IsPlan.add {b' : V → A} {f' : V → V → A} (h : IsPlan G b f) (h' : IsPlan G b' f') :
    IsPlan G (b + b') (f + f') where
  antisymm u v := by simp [h.antisymm u v, h'.antisymm u v, add_comm]
  allowed u v huv := by
    by_cases h1 : f u v = 0
    · exact h'.allowed u v (by simpa [h1] using huv)
    · exact h.allowed u v h1
  settles u := by simp [Finset.sum_add_distrib, h.settles, h'.settles]

/-- One payment settles a single debt between neighbours. -/
theorem isPlan_pulse [DecidableEq V] {x y : V} (hxy : G.Adj x y) (a : A) :
    IsPlan G (Pi.single x a - Pi.single y a) (pulse x y a) where
  antisymm u v := by simp only [pulse, neg_sub]; congr 1 <;> simp [and_comm]
  allowed u v h := by
    simp only [pulse] at h
    by_cases h1 : u = x ∧ v = y
    · rw [h1.1, h1.2]; exact hxy
    · by_cases h2 : u = y ∧ v = x
      · rw [h2.1, h2.2]; exact hxy.symm
      · simp [h1, h2] at h
  settles u := by
    simp only [pulse, Finset.sum_sub_distrib, Pi.sub_apply, Pi.single_apply]
    congr 1
    · by_cases h : u = x <;> simp [h]
    · by_cases h : u = y <;> simp [h]

private theorem exists_plan_of_reachable [DecidableEq V] {x y : V} (h : G.Reachable x y) (a : A) :
    ∃ f, IsPlan G (Pi.single x a - Pi.single y a : V → A) f := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨0, by simpa using IsPlan.zero⟩
  | cons h _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨_, by simpa using (isPlan_pulse h a).add hg⟩

private theorem exists_plan_sum {ι : Type*} (s : Finset ι) (c : ι → V → A)
    (h : ∀ i ∈ s, ∃ f, IsPlan G (c i) f) : ∃ f, IsPlan G (∑ i ∈ s, c i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using IsPlan.zero⟩
  | insert i s hi ih =>
    obtain ⟨f, hf⟩ := h i (by simp)
    obtain ⟨g, hg⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨f + g, by rw [Finset.sum_insert hi]; exact hf.add hg⟩

open scoped Classical in
/-- Balances can be settled on a network exactly when they sum to zero on each connected
component. -/
theorem exists_plan_iff : (∃ f, IsPlan G b f) ↔
    ∀ c : G.ConnectedComponent, ∑ v with G.connectedComponentMk v = c, b v = 0 := by
  constructor
  · rintro ⟨f, h⟩ c
    refine h.sum_eq_zero_of_closed _ fun u hu v huv => ?_
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [← hu]
    exact (SimpleGraph.ConnectedComponent.sound (h.allowed u v huv).reachable).symm
  · intro h
    have hr (v : V) : G.Reachable v (G.connectedComponentMk v).out :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq _).symm
    obtain ⟨f, hf⟩ := exists_plan_sum (G := G) univ
      (fun v => (Pi.single v (b v) - Pi.single (G.connectedComponentMk v).out (b v) : V → A))
      fun v _ => exists_plan_of_reachable (hr v) (b v)
    refine ⟨f, ?_⟩
    convert hf using 1
    ext u
    simp only [Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq univ u b, ite_eq_left (mem_univ u), eq_comm, sub_eq_self,
      ← Finset.sum_filter]
    by_cases hu : u = (G.connectedComponentMk u).out
    · rw [← h (G.connectedComponentMk u)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hv; rw [hv]; exact (Quot.out_eq _).symm
      · intro hv; rw [hv]; exact hu
    · refine Finset.sum_eq_zero fun v hv => absurd ?_ hu
      simp only [mem_filter, mem_univ, true_and] at hv
      have : G.connectedComponentMk u = G.connectedComponentMk v := by
        rw [hv]; exact Quot.out_eq _
      rw [this]; exact hv

/-- A division of the parties into groups that can each settle internally: every group is
connected in the network and its balances sum to zero. -/
def IsGrouping [DecidableEq V] (G : SimpleGraph V) (b : V → A)
    (P : Finpartition (univ : Finset V)) : Prop :=
  ∀ s ∈ P.parts, (G.induce (s : Set V)).Connected ∧ ∑ v ∈ s, b v = 0


private theorem card_components_eq_card_parts [DecidableEq V] {H : SimpleGraph V}
    {P : Finpartition (univ : Finset V)}
    (h : ∀ u v, H.Reachable u v ↔ P.part u = P.part v) :
    Nat.card H.ConnectedComponent = #P.parts := by
  have hp (v : V) : P.part v ∈ P.parts := P.part_mem.2 (mem_univ v)
  let φ : H.ConnectedComponent → P.parts := Quot.lift (fun v => ⟨P.part v, hp v⟩)
    fun u v huv => Subtype.ext ((h u v).1 huv)
  refine (Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)).trans (by simp)
  · rintro ⟨u⟩ ⟨v⟩ huv
    exact Quot.sound ((h u v).2 (congrArg Subtype.val huv))
  · rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
    exact ⟨Quot.mk _ v, Subtype.ext (P.part_eq_of_mem hs hv)⟩

private theorem ncard_edgeSet_add_card_components_ge (H : SimpleGraph V) :
    Fintype.card V ≤ H.edgeSet.ncard + Nat.card H.ConnectedComponent := by
  obtain ⟨F, hF, ha, hr⟩ := H.exists_isAcyclic_reachable_eq_le
  rw [← Nat.card_eq_fintype_card, ← ha.ncard_edgeSet_add_card_connectedComponent]
  have h1 : F.edgeSet.ncard ≤ H.edgeSet.ncard :=
    Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hF) (Set.toFinite _)
  have h2 : Nat.card F.ConnectedComponent = Nat.card H.ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent; rw [hr]
  omega

/-- The groups linked by payments in a plan settle internally, which bounds the number of
payments below. -/
theorem IsPlan.exists_grouping [DecidableEq V] (h : IsPlan G b f) :
    ∃ P, IsGrouping G b P ∧ Fintype.card V ≤ numPayments f + #P.parts := by
  classical
  let H := paymentGraph f
  let P := Finpartition.ofSetoid H.reachableSetoid
  have hP (u v : V) : H.Reachable u v ↔ P.part u = P.part v := by
    rw [← P.mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)]
    exact Iff.trans ⟨.symm, .symm⟩
      (Finpartition.mem_part_ofSetoid_iff_rel (s := H.reachableSetoid)).symm
  refine ⟨P, fun s hs => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
    have hmem (u : V) : u ∈ s ↔ H.Reachable u v := by
      rw [hP, P.part_eq_of_mem hs hv]
      exact ⟨fun hu => P.part_eq_of_mem hs hu, fun hu => hu ▸ P.mem_part (mem_univ u)⟩
    constructor
    · have hc := (H.connectedComponentMk v).connected_toSimpleGraph
      have hsupp : (H.connectedComponentMk v).supp = (s : Set V) := by
        ext u; rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
        exact (hmem u).symm
      have hc' : (H.induce (s : Set V)).Connected := hsupp ▸ hc
      exact hc'.mono fun _ _ hh => h.paymentGraph_le hh
    · exact h.sum_eq_zero_of_closed s fun u hu w huw =>
        (hmem w).2 ((h.adj_iff.2 huw).reachable.symm.trans ((hmem u).1 hu))
  · rw [← card_components_eq_card_parts hP]
    exact ncard_edgeSet_add_card_components_ge H

/-- Paying along a spanning tree of each group attains the bound. -/
theorem IsGrouping.exists_plan [DecidableEq V] {P : Finpartition (univ : Finset V)}
    (h : IsGrouping G b P) :
    ∃ f, IsPlan G b f ∧ numPayments f + #P.parts ≤ Fintype.card V := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ P.part u = P.part v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hP (u v : V) : H.Reachable u v ↔ P.part u = P.part v := by
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih => exact h.2.trans ih
    · intro huv
      have hs := P.part_mem.2 (mem_univ v)
      have hu : u ∈ P.part v := huv ▸ P.mem_part (mem_univ u)
      have hr := (h _ hs).1.preconnected ⟨u, hu⟩ ⟨v, P.mem_part (mem_univ v)⟩
      let g : G.induce (P.part v : Set V) →g H :=
        { toFun := Subtype.val
          map_rel' := fun {x y} hxy =>
            ⟨hxy, (P.part_eq_of_mem hs x.2).trans (P.part_eq_of_mem hs y.2).symm⟩ }
      exact hr.map g
  obtain ⟨F, hF, ha, hr⟩ := H.exists_isAcyclic_reachable_eq_le
  have hP' (u v : V) : F.Reachable u v ↔ P.part u = P.part v := by rw [hr]; exact hP u v
  obtain ⟨f, hf⟩ := (exists_plan_iff (G := F) (b := b)).2 fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with | _ v
    rw [← (h _ (P.part_mem.2 (mem_univ v))).2]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.ConnectedComponent.eq, hP']
    exact (P.mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)).symm
  refine ⟨f, ⟨hf.antisymm, fun u v huv => (hF (hf.allowed u v huv)).1, hf.settles⟩, ?_⟩
  rw [← card_components_eq_card_parts hP', ← Nat.card_eq_fintype_card,
    ← ha.ncard_edgeSet_add_card_connectedComponent]
  exact Nat.add_le_add_right
    (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hf.paymentGraph_le) (Set.toFinite _)) _

/-- **Fewest payments on a network.** At most `k` payments suffice exactly when the `n` parties
divide into at least `n - k` connected groups whose balances each sum to zero. -/
theorem exists_plan_le_iff [DecidableEq V] (k : ℕ) :
    (∃ f, IsPlan G b f ∧ numPayments f ≤ k) ↔
      ∃ P, IsGrouping G b P ∧ Fintype.card V ≤ k + #P.parts := by
  constructor
  · rintro ⟨f, hf, hk⟩
    obtain ⟨P, hP, h⟩ := hf.exists_grouping
    exact ⟨P, hP, by omega⟩
  · rintro ⟨P, hP, h⟩
    obtain ⟨f, hf, h'⟩ := hP.exists_plan
    exact ⟨f, hf, by omega⟩


/-- If no proper nonempty group of parties balances, at least `n - 1` payments are needed. -/
theorem IsPlan.card_le_numPayments_add_one (h : IsPlan G b f)
    (hb : ∀ s : Finset V, s.Nonempty → ∑ v ∈ s, b v = 0 → s = univ) :
    Fintype.card V ≤ numPayments f + 1 := by
  classical
  obtain ⟨P, hP, hk⟩ := h.exists_grouping
  have : #P.parts ≤ 1 := Finset.card_le_one.2 fun s hs t ht =>
    (hb s (P.nonempty_of_mem_parts hs) (hP s hs).2).trans
      (hb t (P.nonempty_of_mem_parts ht) (hP t ht).2).symm
  omega

section Volume
variable {A : Type*} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
  {G : SimpleGraph V} {b : V → A} {f g : V → V → A}

/-- The total cash moved by a plan. -/
def volume (f : V → V → A) : A := ∑ u, ∑ v, (f u v)⁺

/-- Every plan moves at least the sum of the positive balances. -/
theorem IsPlan.sum_posPart_le_volume (h : IsPlan G b f) : ∑ u, (b u)⁺ ≤ volume f := by
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← h.settles u]
  exact sup_le (Finset.sum_le_sum fun v _ => le_posPart _)
    (Finset.sum_nonneg fun v _ => posPart_nonneg _)

/-- Combining two plans moves no more cash than making both. -/
theorem volume_add_le (f g : V → V → A) : volume (f + g) ≤ volume f + volume g := by
  simp only [volume, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  exact sup_le (add_le_add (le_posPart _) (le_posPart _))
    (add_nonneg (posPart_nonneg _) (posPart_nonneg _))

omit [Fintype V] in
/-- Combining two plans needs no more payments than making both. -/
theorem numPayments_add_le [Finite V] {B : Type*} [AddCommGroup B] (f g : V → V → B) :
    numPayments (f + g) ≤ numPayments f + numPayments g := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [← SimpleGraph.edgeSet_sup]
  refine SimpleGraph.edgeSet_mono fun u v => ?_
  simp only [paymentGraph, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj, Pi.add_apply]
  rintro ⟨h1, h2⟩
  by_cases a1 : f u v = 0 <;> by_cases a2 : f v u = 0 <;> simp_all

omit [Fintype V] in
/-- A single transfer is at most one payment. -/
theorem numPayments_pulse_le [Finite V] {B : Type*} [AddCommGroup B] [DecidableEq V]
    (x y : V) (a : B) :
    numPayments (pulse x y a) ≤ 1 := by
  rw [← Set.ncard_singleton s(x, y)]
  refine Set.ncard_le_ncard (fun e => ?_) (Set.toFinite _)
  induction e with | _ u v
  simp only [SimpleGraph.mem_edgeSet, paymentGraph, SimpleGraph.fromRel_adj, pulse,
    Set.mem_singleton_iff, Sym2.eq_iff]
  rintro ⟨-, h⟩
  by_contra hc
  rw [not_or] at hc
  have h1 : ¬(v = x ∧ u = y) := fun h => hc.2 h.symm
  have h2 : ¬(v = y ∧ u = x) := fun h => hc.1 h.symm
  simp [hc.1, hc.2, h1, h2] at h

/-- A single transfer of `a` moves at most `a`. -/
theorem volume_pulse_le [DecidableEq V] (x y : V) {a : A} (ha : 0 ≤ a) :
    volume (pulse x y a) ≤ a := by
  calc volume (pulse x y a) ≤ ∑ u, ∑ v, if u = x ∧ v = y then a else 0 := by
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        simp only [pulse]
        refine sup_le ?_ ?_ <;> split_ifs <;> simp [ha]
    _ = a := by
        rw [Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (by simp)]
        simp

private theorem exists_plan_of_sum_zero (n : ℕ) : ∀ (s : Finset V) (b : V → A),
    #s = n → s.Nonempty → (∀ v ∉ s, b v = 0) → ∑ v ∈ s, b v = 0 →
    ∃ f, IsPlan ⊤ b f ∧ numPayments f + 1 ≤ #s ∧ volume f ≤ ∑ v, (b v)⁺ := by
  classical
  induction n with
  | zero => intro s b hs hne; simp_all
  | succ n ih =>
    intro s b hs hne hoff hsum
    by_cases hz : ∃ k ∈ s, b k = 0
    · obtain ⟨k, hk, hbk⟩ := hz
      by_cases hs' : (s.erase k).Nonempty
      · obtain ⟨f, hf, h1, h2⟩ := ih (s.erase k) b (by rw [card_erase_of_mem hk]; omega) hs'
          (fun v hv => by
            by_cases hvk : v = k
            · rw [hvk, hbk]
            · exact hoff v fun h => hv (mem_erase.2 ⟨hvk, h⟩))
          (by rw [← hsum, ← Finset.add_sum_erase s b hk, hbk, zero_add])
        exact ⟨f, hf, h1.trans (card_le_card (erase_subset _ _)), h2⟩
      · have hb : b = 0 := funext fun v => by
          by_cases hvk : v = k
          · rw [hvk, hbk]; rfl
          · exact hoff v fun h => hs' ⟨v, mem_erase.2 ⟨hvk, h⟩⟩
        subst hb
        refine ⟨0, IsPlan.zero, ?_, by simp [volume]⟩
        have : numPayments (0 : V → V → A) = 0 := by
          have : paymentGraph (0 : V → V → A) = ⊥ := by
            ext u v; simp [paymentGraph]
          simp [numPayments, this]
        rw [this]; exact hne.card_pos
    · push Not at hz
      obtain ⟨i, hi, hbi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero b hsum
        (hne.imp fun v hv => ⟨hv, hz v hv⟩)
      obtain ⟨j, hj, hbj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (-b)
        (by simp [hsum]) (hne.imp fun v hv => ⟨hv, by simpa using hz v hv⟩)
      simp only [Pi.neg_apply, Left.neg_pos_iff] at hbj
      have hij : i ≠ j := by rintro rfl; exact lt_asymm hbi hbj
      set m := min (b i) (-b j) with hm
      have hm0 : 0 < m := lt_min hbi (by simpa using hbj)
      let b' : V → A := b - (Pi.single i m - Pi.single j m)
      have hb'i : b' i = b i - m := by simp [b', hij]
      have hb'j : b' j = b j + m := by simp [b', hij.symm]
      have hb'o (v : V) (h1 : v ≠ i) (h2 : v ≠ j) : b' v = b v := by simp [b', h1, h2]
      have hsum' : ∑ v ∈ s, b' v = 0 := by
        simp [b', Finset.sum_sub_distrib, hsum, Finset.sum_pi_single', hi, hj]
      obtain ⟨k, hk, hb'k, hne'⟩ : ∃ k ∈ s, b' k = 0 ∧ (s.erase k).Nonempty := by
        rcases min_choice (b i) (-b j) with h | h
        · exact ⟨i, hi, by rw [hb'i, hm, h, sub_self], j, mem_erase.2 ⟨hij.symm, hj⟩⟩
        · exact ⟨j, hj, by rw [hb'j, hm, h, add_neg_cancel], i, mem_erase.2 ⟨hij, hi⟩⟩
      obtain ⟨f, hf, h1, h2⟩ := ih (s.erase k) b' (by rw [card_erase_of_mem hk]; omega) hne'
        (fun v hv => by
          by_cases hvk : v = k
          · rw [hvk, hb'k]
          · have hvs : v ∉ s := fun h => hv (mem_erase.2 ⟨hvk, h⟩)
            rw [hb'o v (fun h => hvs (h ▸ hi)) (fun h => hvs (h ▸ hj)), hoff v hvs])
        (by rw [← hsum', ← Finset.add_sum_erase s b' hk, hb'k, zero_add])
      refine ⟨f + pulse i j m, ?_, ?_, ?_⟩
      · have := hf.add (isPlan_pulse (G := ⊤) (x := i) (y := j) hij m)
        simpa [b'] using this
      · have := numPayments_add_le f (pulse i j m)
        have := numPayments_pulse_le i j m
        rw [card_erase_of_mem hk] at h1
        omega
      · have hpos : ∑ v, (b v)⁺ = ∑ v, (b' v)⁺ + m := by
          have : m = ∑ v, if v = i then m else 0 := by simp
          conv_rhs => rw [this]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h1 : v = i
          · subst h1
            rw [hb'i, ite_eq_left rfl, posPart_of_nonneg hbi.le,
              posPart_of_nonneg (sub_nonneg.2 (min_le_left _ _)), sub_add_cancel]
          · by_cases h2 : v = j
            · subst h2
              have : b v + m ≤ 0 := by
                have := min_le_right (b i) (-b v)
                rw [← hm] at this
                simpa using add_le_add_right this (b v)
              rw [hb'j, ite_eq_right h1, posPart_eq_zero.2 hbj.le, posPart_eq_zero.2 this, add_zero]
            · rw [hb'o v h1 h2, ite_eq_right h1, add_zero]
        rw [hpos]
        exact (volume_add_le _ _).trans (add_le_add h2 (volume_pulse_le i j hm0.le))

private theorem exists_plan_of_parts [DecidableEq V] {P : Finpartition (univ : Finset V)}
    (hP : ∀ s ∈ P.parts, ∑ v ∈ s, b v = 0) (T : Finset (Finset V)) (hT : T ⊆ P.parts) :
    ∃ f, IsPlan ⊤ (fun v => if P.part v ∈ T then b v else 0) f ∧
      numPayments f + #T ≤ ∑ s ∈ T, #s ∧
      volume f ≤ ∑ v, (if P.part v ∈ T then b v else 0)⁺ := by
  induction T using Finset.induction_on with
  | empty =>
    obtain h := IsPlan.zero (G := (⊤ : SimpleGraph V)) (A := A)
    refine ⟨0, by convert h using 1; ext; simp, ?_, by simp [volume]⟩
    have : paymentGraph (0 : V → V → A) = ⊥ := by ext u v; simp [paymentGraph]
    simp [numPayments, this]
  | insert s T hs ih =>
    obtain ⟨f, hf, h1, h2⟩ := ih fun t ht => hT (mem_insert_of_mem ht)
    have hsP : s ∈ P.parts := hT (mem_insert_self s T)
    have hmem (v : V) : v ∈ s ↔ P.part v = s :=
      ⟨P.part_eq_of_mem hsP, fun h => h ▸ P.mem_part (mem_univ v)⟩
    obtain ⟨g, hg, h3, h4⟩ := exists_plan_of_sum_zero #s s
      (fun v => if P.part v = s then b v else 0) rfl (P.nonempty_of_mem_parts hsP)
      (fun v hv => ite_eq_right fun h => hv ((hmem v).2 h)) (by
        rw [← hP s hsP]
        exact Finset.sum_congr rfl fun v hv => ite_eq_left ((hmem v).1 hv))
    have hsplit (v : V) : (if P.part v ∈ insert s T then b v else 0) =
        (if P.part v ∈ T then b v else 0) + if P.part v = s then b v else 0 := by
      by_cases h : P.part v = s <;> simp [h, hs]
    refine ⟨f + g, ?_, ?_, ?_⟩
    · have := hf.add hg
      convert this using 1
      exact funext hsplit
    · rw [card_insert_of_notMem hs, sum_insert hs]
      have := numPayments_add_le f g
      omega
    · refine (volume_add_le f g).trans ((add_le_add h2 h4).trans_eq ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : P.part v = s <;> simp [h, hs]

/-- **No trade-off on a complete network.** When any two parties may pay each other, every plan
can be replaced by one with no more payments that also moves the least possible cash.
`IsPlan.sum_posPart_le_volume` shows that no plan moves less. -/
theorem IsPlan.exists_le_numPayments_volume_eq (h : IsPlan ⊤ b f) :
    ∃ g, IsPlan ⊤ b g ∧ numPayments g ≤ numPayments f ∧ volume g = ∑ v, (b v)⁺ := by
  classical
  obtain ⟨P, hP, hk⟩ := h.exists_grouping
  obtain ⟨g, hg, h1, h2⟩ := exists_plan_of_parts (fun s hs => (hP s hs).2) P.parts subset_rfl
  have hp (v : V) : P.part v ∈ P.parts := P.part_mem.2 (mem_univ v)
  simp only [hp, ite_true] at hg h2
  rw [P.sum_card_parts, card_univ] at h1
  exact ⟨g, hg, by omega, le_antisymm h2 hg.sum_posPart_le_volume⟩
end Volume

end MathEconLib.Settlement
