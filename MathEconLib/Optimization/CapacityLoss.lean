/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.ResilientCover

/-!
# Surviving the largest facility losses

For a fixed plan, remove the largest contributors or certify the same worst
remaining capacity with one cutoff. Each disaster and district can use a different
cutoff. The plan itself is fixed and each site supplies its rows simultaneously.

This is the integer deviation-budget case of Bertsimas and Sim (2004),
*The Price of Robustness*, Proposition 1 and Theorem 1, with full site losses.
We use finite exchange and sums directly. See MathEconLib #1530.
-/

@[expose] public section

namespace MathEconLib.Optimization.CapacityLoss

section Loss
variable {J R : Type*} [DecidableEq J] [AddCommGroup R] [LinearOrder R]
  [IsOrderedAddMonoid R] (w : J → R) (s : Finset J) (k : ℕ)

/-- A selection of the largest contributors. Equal contributions may straddle the cut. -/
def Largest (l : Finset J) : Prop :=
  l ⊆ s ∧ l.card = min k s.card ∧ ∀ i ∈ l, ∀ j ∈ s \ l, w j ≤ w i

/-- Maximize the removed sum at fixed cardinality. A violating pair could be exchanged. -/
theorem exists_largest : ∃ l, Largest w s k l := by
  obtain ⟨u, hu, he⟩ := Finset.exists_subset_card_eq (min_le_right k s.card)
  obtain ⟨l, hl, hmax⟩ := (s.powersetCard (min k s.card)).exists_max_image
    (fun t ↦ ∑ j ∈ t, w j) ⟨u, Finset.mem_powersetCard.mpr ⟨hu, he⟩⟩
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hl
  refine ⟨l, hsub, hcard, ?_⟩
  intro i hi j hj
  obtain ⟨hjs, hjl⟩ := Finset.mem_sdiff.mp hj
  have hn : j ∉ l.erase i := fun h ↦ hjl (Finset.mem_of_mem_erase h)
  have hm : insert j (l.erase i) ∈ s.powersetCard (min k s.card) := by
    refine Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hjs ((Finset.erase_subset _ _).trans hsub), ?_⟩
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have h := hmax _ hm
  rw [Finset.sum_insert hn, ← Finset.sum_erase_add l w hi, add_comm (w j)] at h
  exact le_of_add_le_add_left h

/-- Count at most `t` per site and reserve `k` copies of the cutoff. -/
def capped (t : R) : R := (∑ j ∈ s, min (w j) t) - k • t

/-- Each nonnegative cutoff gives a valid lower bound, even for failures outside the plan. -/
theorem capped_le (t : R) (ht : 0 ≤ t) (f : Finset J) (hf : f.card ≤ k) :
    capped w s k t ≤ ∑ j ∈ s \ f, w j := by
  unfold capped
  rw [sub_le_iff_le_add, ← Finset.sum_sdiff (f := fun j ↦ min (w j) t)
    (Finset.inter_subset_left : s ∩ f ⊆ s), Finset.sdiff_inter_self_left]
  refine add_le_add (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _) ?_
  exact ((s ∩ f).sum_le_card_nsmul _ t fun _ _ ↦ min_le_right _ _).trans
    (nsmul_le_nsmul_left ht ((Finset.card_le_card Finset.inter_subset_right).trans hf))

omit [IsOrderedAddMonoid R] in
/-- The largest surviving contribution is a tight cutoff. Use zero if none survives. -/
theorem exists_tight_cutoff (hw : ∀ j ∈ s, 0 ≤ w j) {l : Finset J}
    (hl : Largest w s k l) :
    ∃ t, 0 ≤ t ∧ capped w s k t = ∑ j ∈ s \ l, w j := by
  by_cases h : (s \ l).Nonempty
  · obtain ⟨m, hm, hmax⟩ := (s \ l).exists_max_image w h
    have hc : l.card = k := by
      have hp := Finset.card_pos.mpr h
      rw [Finset.card_sdiff_of_subset hl.1] at hp
      have := hl.2.1
      omega
    refine ⟨w m, hw m (Finset.mem_sdiff.mp hm).1, ?_⟩
    unfold capped
    rw [← Finset.sum_sdiff (f := fun j ↦ min (w j) (w m)) hl.1,
      Finset.sum_congr (s₁ := s \ l) rfl (fun j hj ↦ min_eq_left (hmax j hj)),
      Finset.sum_congr (s₁ := l) rfl (fun j hj ↦ min_eq_right (hl.2.2 j hj m hm)),
      Finset.sum_const, hc, add_sub_cancel_right]
  · refine ⟨0, le_rfl, ?_⟩
    have hz : (∑ j ∈ s, min (w j) 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ min_eq_right (hw j hj)
    simp [capped, hz, Finset.not_nonempty_iff_eq_empty.mp h]

/-- Removing any largest selection attains the minimum remaining capacity. -/
theorem worst_remaining (hw : ∀ j ∈ s, 0 ≤ w j) {l : Finset J} (hl : Largest w s k l) :
    IsLeast {r | ∃ f : Finset J, f.card ≤ k ∧ (∑ j ∈ s \ f, w j) = r}
      (∑ j ∈ s \ l, w j) := by
  refine ⟨⟨l, hl.2.1.trans_le (min_le_left _ _), rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨t, ht, he⟩ := exists_tight_cutoff w s k hw hl
  exact he.symm.trans_le (capped_le w s k t ht f hf)

/-- The cutoff bound is sharp, including when the failure budget exceeds plan size. -/
theorem best_cutoff (hw : ∀ j ∈ s, 0 ≤ w j) {l : Finset J} (hl : Largest w s k l) :
    IsGreatest {r | ∃ t, 0 ≤ t ∧ capped w s k t = r} (∑ j ∈ s \ l, w j) := by
  refine ⟨exists_tight_cutoff w s k hw hl, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact capped_le w s k t ht l (hl.2.1.trans_le (min_le_left _ _))

/-- A single largest-loss test replaces the universal outage constraint. -/
theorem survives_iff_largest (hw : ∀ j ∈ s, 0 ≤ w j) {l : Finset J}
    (hl : Largest w s k l) (d : R) :
    (∀ f : Finset J, f.card ≤ k → d ≤ ∑ j ∈ s \ f, w j) ↔ d ≤ ∑ j ∈ s \ l, w j := by
  exact ⟨fun h ↦ h l (hl.2.1.trans_le (min_le_left _ _)),
    fun h f hf ↦ h.trans ((worst_remaining w s k hw hl).2 ⟨f, hf, rfl⟩)⟩

end Loss

section Investment

variable {I J R : Type*} [DecidableEq J] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] (a : I → J → R) (d : I → R) (k : I → ℕ) (s : Finset J)

/-- One fixed plan meets each district-disaster requirement under all allowed failures. -/
def resilient : Prop :=
  ∀ i, ∀ f : Finset J, f.card ≤ k i → d i ≤ ServiceCover.service a (s \ f) i

/-- Binary site contributions recover the count model exactly. -/
theorem resilient_incidence_iff (u : I → Finset J) (n : I → ℕ) :
    resilient (ResilientCover.incidence u : I → J → R) (fun i ↦ ↑(n i)) k s ↔
      ResilientCover.survives u n k s := by
  have h (i : I) (f : Finset J) :
      (s \ f).filter (fun j ↦ j ∈ u i) = (s ∩ u i) \ f := by
    ext
    simp [and_right_comm]
  simp only [resilient, ResilientCover.survives, ServiceCover.service,
    ResilientCover.incidence, Finset.sum_boole, h, Nat.cast_le]

/-- Ordinary coverage with capped contributions and a reserve of `k i • t i`
in each row is equivalent to resilience when the cutoffs may be chosen. -/
theorem resilient_iff_capped (ha : ∀ i, ∀ j ∈ s, 0 ≤ a i j) :
    resilient a d k s ↔ ∃ t : I → R, (∀ i, 0 ≤ t i) ∧
      s ∈ ServiceCover.feasible (fun i j ↦ min (a i j) (t i)) (fun i ↦ d i + k i • t i) := by
  constructor
  · intro hs
    have h (i : I) : ∃ t, 0 ≤ t ∧ d i ≤ capped (a i) s (k i) t := by
      obtain ⟨l, hl⟩ := exists_largest (a i) s (k i)
      obtain ⟨t, ht, he⟩ := exists_tight_cutoff (a i) s (k i) (ha i) hl
      exact ⟨t, ht, (hs i l (hl.2.1.trans_le (min_le_left _ _))).trans_eq he.symm⟩
    choose t ht hd using h
    exact ⟨t, ht, fun i ↦ le_sub_iff_add_le.mp (hd i)⟩
  · rintro ⟨t, ht, hd⟩ i f hf
    exact (le_sub_iff_add_le.mpr (hd i)).trans (capped_le (a i) s (k i) (t i) (ht i) f hf)

/-- The same budget buys a resilient plan exactly when it buys an ordinary
cover for some cutoff profile. The profile and the plan are chosen jointly. -/
theorem affordable_iff (ha : ∀ i j, 0 ≤ a i j) (c : J → R) (b : R) :
    (∃ u, resilient a d k u ∧ ServiceCover.cost c u ≤ b) ↔
      ∃ t : I → R, (∀ i, 0 ≤ t i) ∧ ∃ u ∈ ServiceCover.feasible
        (fun i j ↦ min (a i j) (t i)) (fun i ↦ d i + k i • t i), ServiceCover.cost c u ≤ b := by
  constructor
  · rintro ⟨u, hu, hb⟩
    obtain ⟨t, ht, hf⟩ := (resilient_iff_capped a d k u (fun i j _ ↦ ha i j)).mp hu
    exact ⟨t, ht, u, hf, hb⟩
  · rintro ⟨t, ht, u, hf, hb⟩
    exact ⟨u, (resilient_iff_capped a d k u (fun i j _ ↦ ha i j)).mpr ⟨t, ht, hf⟩, hb⟩

end Investment

end MathEconLib.Optimization.CapacityLoss
