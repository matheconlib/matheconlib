/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson (AI-assisted)
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disaster relief with restricted entry

A finite directed network can relay divisible aid without losses. Each bloc
must cover its net demand from incoming capacity. For sufficiency, minimize
the sum of squared imbalances. A positive-deficit bloc at a minimizer would
violate its cut. This gives a direct proof of the transshipment criterion.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.AidEntry

variable {I : Type*} [Fintype I] [DecidableEq I] (L : I → I → ℝ) (d : I → ℝ)

/-- Total capacity of the links entering a bloc. -/
def incoming (S : Finset I) : ℝ := ∑ i ∈ S, ∑ j ∈ Sᶜ, L j i

/-- Unmet net demand after relaying cash. Negative values are surpluses. -/
def residual (f : I → I → ℝ) (i : I) : ℝ := d i + (∑ j, f i j) - ∑ j, f j i

private theorem balance (f : I → I → ℝ) (S : Finset I) :
    ∑ i ∈ S, residual d f i = (∑ i ∈ S, d i) + incoming (fun i j => f j i) S -
      incoming f S := by
  simp only [residual, incoming, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h (u : I → I → ℝ) : ∑ i ∈ S, ∑ j, u i j =
      (∑ i ∈ S, ∑ j ∈ S, u i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, u i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (S.sum_add_sum_compl (u i)).symm
  rw [h f, h (fun i j => f j i), Finset.sum_comm (s := S) (t := S) (f := f)]
  ring

omit [DecidableEq I] in
private theorem step (f : I → I → ℝ) (hf : f ∈ Set.Icc 0 L)
    (opt : ∀ u ∈ Set.Icc 0 L, ∑ i, residual d f i ^ 2 ≤ ∑ i, residual d u i ^ 2)
    (i j : I) (hij : i ≠ j) (a : ℝ) (lo : 0 ≤ f i j + a) (hi : f i j + a ≤ L i j) :
    0 ≤ a * (a + residual d f i - residual d f j) := by
  classical
  let u := fun k l => f k l + if k = i ∧ l = j then a else 0
  have hu : u ∈ Set.Icc 0 L := by
    constructor <;> intro k l
    · change 0 ≤ u k l
      unfold u
      split
      · next h => obtain ⟨rfl, rfl⟩ := h; exact lo
      · rw [add_zero]; exact hf.1 k l
    · unfold u
      split
      · next h => obtain ⟨rfl, rfl⟩ := h; exact hi
      · rw [add_zero]; exact hf.2 k l
  have e (k : I) : residual d u k = residual d f k + (if k = i then a else 0) -
      (if k = j then a else 0) := by
    simp only [residual, u, Finset.sum_add_distrib]
    by_cases h : k = i <;> by_cases h' : k = j <;> simp [h, h', hij, Ne.symm hij] <;> ring
  have eq (k : I) : residual d u k ^ 2 = residual d f k ^ 2 +
      (if k = i then 2 * a * residual d f i + a ^ 2 else 0) +
      (if k = j then a ^ 2 - 2 * a * residual d f j else 0) := by
    rw [e]
    by_cases h : k = i <;> by_cases h' : k = j <;> simp [h, h', hij, Ne.symm hij] <;> ring
  have z := opt u hu
  simp only [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at z
  linarith

/-- A signed net demand vector can be met exactly when no bloc needs
more than the capacity entering it. The grand cut tests total supply. -/
theorem route_iff (hL : ∀ i j, 0 ≤ L i j) :
    (∃ f ∈ Set.Icc 0 L, ∀ i, residual d f i ≤ 0) ↔
      ∀ S : Finset I, ∑ i ∈ S, d i ≤ incoming L S := by
  constructor
  · rintro ⟨f, hf, he⟩ S
    have h := Finset.sum_nonpos (s := S) fun i _ => he i
    rw [balance] at h
    have h1 : 0 ≤ incoming (fun i j => f j i) S :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf.1 i j
    have h2 : incoming f S ≤ incoming L S :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf.2 j i
    linarith
  · intro cuts
    have hc : Continuous (fun f : I → I → ℝ => ∑ i, residual d f i ^ 2) := by
      unfold residual
      fun_prop
    obtain ⟨f, hf, ho⟩ := (isCompact_Icc (a := 0) (b := L)).exists_isMinOn
      ⟨0, le_rfl, hL⟩ hc.continuousOn
    have opt := step L d f hf (fun _ h => ho h)
    let S := Finset.univ.filter fun i => 0 < residual d f i
    have pos (i : I) : i ∈ S ↔ 0 < residual d f i := by simp [S]
    have full (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ Sᶜ) :
        f j i = L j i ∧ f i j = 0 := by
      have ne : i ≠ j := fun e => Finset.mem_compl.mp hj (e ▸ hi)
      have gap : 0 < residual d f i - residual d f j :=
        sub_pos.mpr (lt_of_le_of_lt
          (le_of_not_gt fun h => Finset.mem_compl.mp hj ((pos j).mpr h)) ((pos i).mp hi))
      constructor
      · apply le_antisymm (hf.2 j i)
        by_contra! h
        obtain ⟨a, ha, hb⟩ := exists_between (lt_min (sub_pos.mpr h) gap)
        obtain ⟨h1, h2⟩ := lt_min_iff.mp hb
        exact (not_lt_of_ge (opt j i ne.symm a (add_nonneg (hf.1 j i) ha.le) (by linarith)))
          (mul_neg_of_pos_of_neg ha (by linarith))
      · apply le_antisymm _ (show 0 ≤ f i j from hf.1 i j)
        by_contra! h
        obtain ⟨a, ha, hb⟩ := exists_between (lt_min h gap)
        obtain ⟨h1, h2⟩ := lt_min_iff.mp hb
        exact (not_lt_of_ge (opt i j ne (-a) (by linarith) (by linarith [hf.2 i j])))
          (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (by linarith))
    have h1 : incoming f S = incoming L S := Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun j hj => (full i hi j hj).1
    have h2 : incoming (fun i j => f j i) S = 0 := Finset.sum_eq_zero fun i hi =>
      Finset.sum_eq_zero fun j hj => (full i hi j hj).2
    refine ⟨f, hf, fun i => le_of_not_gt fun hi => ?_⟩
    have h := Finset.sum_pos (fun j hj => (pos j).mp hj) ⟨i, (pos i).mpr hi⟩
    rw [balance, h1, h2] at h
    linarith [cuts S]

variable (port : I → ℝ) (g : ℝ)

/-- External aid may enter at i only up to port i. Zero closes the entry
point. Delivery may continue through arbitrarily many bilateral links. -/
def delivers : Prop :=
  ∃ (z : I → ℝ) (f : I → I → ℝ), z ∈ Set.Icc 0 port ∧ f ∈ Set.Icc 0 L ∧
    (∑ i, z i) ≤ g ∧ ∀ i, residual d f i ≤ z i

private def links : Option I → Option I → ℝ
  | _, none => 0
  | none, some i => port i
  | some j, some i => L j i

private def needs : Option I → ℝ
  | none => -g
  | some i => d i

private theorem port_cut (S : Finset I) :
    incoming (links L port) (S.map Function.Embedding.some) =
      (∑ i ∈ S, port i) + incoming L S := by
  have e : (S.map Function.Embedding.some)ᶜ = Finset.insertNone Sᶜ := by
    ext x
    cases x <;> simp
  unfold incoming
  rw [e, Finset.sum_map, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_insertNone _ _

private theorem budget_cut (S : Finset I) :
    incoming (links L port) (Finset.insertNone S) = incoming L S := by
  have e : (Finset.insertNone S)ᶜ = Sᶜ.map Function.Embedding.some := by
    ext x
    cases x <;> simp
  unfold incoming
  rw [e, Finset.sum_insertNone]
  simp [Finset.sum_map, links]

/-- Eliminate all shipments and aid draws. A bloc can access at most
the smaller of the common reserve and its own combined entry capacity. -/
theorem delivers_iff (hL : ∀ i j, 0 ≤ L i j) (hp : ∀ i, 0 ≤ port i) :
    delivers L d port g ↔ ∀ S : Finset I,
      (∑ i ∈ S, d i) - incoming L S ≤ min g (∑ i ∈ S, port i) := by
  have hl (i j) : 0 ≤ links L port i j := by
    cases i <;> cases j <;> simp [links, hp, hL]
  constructor
  · rintro ⟨z, f, hz, hf, hb, hd⟩ S
    have h := Finset.sum_le_sum (s := S) fun i _ => hd i
    rw [balance] at h
    have h1 : 0 ≤ incoming (fun i j => f j i) S :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hf.1 i j
    have h2 : incoming f S ≤ incoming L S :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf.2 j i
    refine le_trans (b := ∑ i ∈ S, z i) (by linarith) (le_min ?_ ?_)
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => hz.1 i)).trans hb
    · exact Finset.sum_le_sum fun i _ => hz.2 i
  · intro h
    have cut (T : Finset (Option I)) :
        ∑ i ∈ T, needs d g i ≤ incoming (links L port) T := by
      let S := T.eraseNone
      by_cases ht : none ∈ T
      · have e : Finset.insertNone S = T :=
          (Finset.insertNone_eraseNone T).trans (Finset.insert_eq_of_mem ht)
        rw [← e, budget_cut, Finset.sum_insertNone]
        change -g + (∑ i ∈ S, d i) ≤ incoming L S
        linarith [(le_min_iff.mp (h S)).1]
      · have e : S.map Function.Embedding.some = T :=
          (Finset.map_some_eraseNone T).trans (Finset.erase_eq_of_notMem ht)
        rw [← e, port_cut, Finset.sum_map]
        change (∑ i ∈ S, d i) ≤ _
        linarith [(le_min_iff.mp (h S)).2]
    obtain ⟨u, hu, hd⟩ := (route_iff _ _ hl).mpr cut
    have hz (i) : u i none = 0 := le_antisymm (hu.2 i none) (hu.1 i none)
    refine ⟨fun i => u none (some i), fun i j => u (some i) (some j),
      ⟨fun i => hu.1 _ _, fun i => hu.2 _ _⟩,
      ⟨fun i j => hu.1 _ _, fun i j => hu.2 _ _⟩, ?_, ?_⟩
    · have e := hd none
      simp [residual, needs, Fintype.sum_option, hz] at e
      linarith
    · intro i
      have e := hd (some i)
      simp [residual, needs, Fintype.sum_option, hz] at e
      unfold residual
      linarith

/-- Largest cut shortfall. The empty cut includes zero. -/
def price : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun S : Finset I => (∑ i ∈ S, d i) - incoming L S)

theorem price_le : price L d ≤ g ↔
    ∀ S : Finset I, (∑ i ∈ S, d i) - incoming L S ≤ g := by
  simp [price, Finset.sup'_le_iff]

theorem nonneg : 0 ≤ price L d := by
  simpa [incoming] using (price_le L d _).mp le_rfl ∅

/-- Exact alternative for finitely capped entry points. If a single cut
exceeds entry capacity then no amount of funding works. -/
theorem least_or_blocked (hL : ∀ i j, 0 ≤ L i j) (hp : ∀ i, 0 ≤ port i) :
    IsLeast {b | delivers L d port b} (price L d) ∨
      ((∃ S : Finset I, (∑ i ∈ S, port i) + incoming L S < ∑ i ∈ S, d i) ∧
        ∀ b, ¬ delivers L d port b) := by
  by_cases h : ∀ S : Finset I, (∑ i ∈ S, d i) - incoming L S ≤ ∑ i ∈ S, port i
  · left
    exact ⟨(delivers_iff L d port _ hL hp).mpr fun S =>
      le_min ((price_le L d _).mp le_rfl S) (h S), fun b hb =>
        (price_le L d b).mpr fun S => (le_min_iff.mp
          ((delivers_iff L d port b hL hp).mp hb S)).1⟩
  · push Not at h
    obtain ⟨S, hs⟩ := h
    exact Or.inr ⟨⟨S, by linarith⟩, fun b hb => (not_le.mpr hs)
      (le_min_iff.mp ((delivers_iff L d port b hL hp).mp hb S)).2⟩

/-- Only members of E can receive external funds. Each can receive the
whole budget, but their combined draw is bounded by that same budget. -/
def gateway (E : Finset I) : Prop := delivers L d (fun i => if i ∈ E then g else 0) g

/-- Only cuts disjoint from all gateways can block unlimited aid. -/
theorem gateway_iff (E : Finset I) (hL : ∀ i j, 0 ≤ L i j) :
    gateway L d g E ↔ price L d ≤ g ∧
      ∀ S : Finset I, Disjoint S E → ∑ i ∈ S, d i ≤ incoming L S := by
  let u := fun i => if i ∈ E then g else (0 : ℝ)
  have hp (h : 0 ≤ g) (i : I) : 0 ≤ u i := by unfold u; split <;> first | assumption | rfl
  constructor
  · intro h
    have hg : 0 ≤ g := by
      obtain ⟨z, _, hz, _, hb, _⟩ := h
      exact (Finset.sum_nonneg fun i _ => hz.1 i).trans hb
    have hc := (delivers_iff L d u g hL (hp hg)).mp h
    refine ⟨(price_le L d g).mpr fun S => (le_min_iff.mp (hc S)).1, fun S hs => ?_⟩
    have hz : ∑ i ∈ S, u i = 0 := Finset.sum_eq_zero fun i hi =>
      ite_eq_right (Finset.disjoint_left.mp hs hi)
    exact sub_nonpos.mp ((le_min_iff.mp (hc S)).2.trans_eq hz)
  · rintro ⟨hg, h⟩
    have hu := hp ((nonneg L d).trans hg)
    refine (delivers_iff L d u g hL hu).mpr fun S =>
      le_min ((price_le L d g).mp hg S) ?_
    by_cases hs : Disjoint S E
    · exact (sub_nonpos.mpr (h S hs)).trans (Finset.sum_nonneg fun i _ => hu i)
    obtain ⟨i, hi, he⟩ := Finset.not_disjoint_iff.mp hs
    have hl := Finset.single_le_sum (f := u) (fun j _ => hu j) hi
    rw [show u i = g from ite_eq_left he] at hl
    exact ((price_le L d g).mp hg S).trans hl

end MathEconLib.Examples.AidEntry
