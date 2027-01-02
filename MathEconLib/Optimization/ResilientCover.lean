/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.Optimization.ServiceCover

/-!
# Minimum investment under facility failures

Each row represents a district in a disaster. Its catchment lists sites that can
still serve the district after the disaster. A fixed plan must survive every
allowed further loss of sites. A site can serve all its rows simultaneously.

For positive demand, add the failure allowance to demand. For zero demand no
reserve is needed. This removes the quantifier over outages before optimizing.
The finite minimum exists whenever the full network passes the count test.
The separate price certificate can verify a minimum without searching plans.

See MathEconLib #1484 and the covering relaxation in #1436.
-/

@[expose] public section

namespace MathEconLib.Optimization.ResilientCover

open ServiceCover

variable {I J : Type*} [DecidableEq J]

/-- Sites required before additional failures, including the inactive-row case. -/
def required (d k : ℕ) : ℕ := if d = 0 then 0 else d + k

/-- One plan must serve every row after any allowed removal of sites.
Removing a site outside the plan or the catchment has no effect. -/
def survives (a : I → Finset J) (d k : I → ℕ) (s : Finset J) : Prop :=
  ∀ i, ∀ f : Finset J, f.card ≤ k i → d i ≤ ((s ∩ a i) \ f).card

/-- The smallest remaining count is attained by removing as many active sites
as the failure allowance permits. -/
theorem worst_removal (t : Finset J) (k : ℕ) :
    IsLeast {n | ∃ f : Finset J, f.card ≤ k ∧ (t \ f).card = n} (t.card - k) := by
  obtain ⟨f, hf, he⟩ := Finset.exists_subset_card_eq (min_le_left t.card k)
  refine ⟨⟨f, he.trans_le (min_le_right _ _), ?_⟩, ?_⟩
  · rw [Finset.card_sdiff_of_subset hf, he]
    omega
  · rintro _ ⟨u, hu, rfl⟩
    rw [Finset.card_sdiff]
    exact Nat.sub_le_sub_left ((Finset.card_le_card Finset.inter_subset_left).trans hu) _

variable (a : I → Finset J) (d k : I → ℕ) (s : Finset J)

/-- Exact reduction to one count per district and disaster. -/
theorem survives_iff :
    survives a d k s ↔ ∀ i, required (d i) (k i) ≤ (s ∩ a i).card := by
  constructor
  · intro h i
    obtain ⟨f, hf, he⟩ := (worst_removal (s ∩ a i) (k i)).1
    have hd := (h i f hf).trans_eq he
    unfold required
    split <;> omega
  · intro h i f hf
    have hl := (worst_removal (s ∩ a i) (k i)).2 ⟨f, hf, rfl⟩
    specialize h i
    unfold required at h
    split at h <;> omega

variable {R : Type*} [CommRing R] [LinearOrder R] (c : J → R)

/-- Binary contributions in the deterministic service problem. -/
def incidence (a : I → Finset J) (i : I) (j : J) : R := if j ∈ a i then 1 else 0

/-- A least-cost resilient investment exists exactly when each disaster
catchment has enough sites. This does not require a tight price certificate. -/
theorem exists_minimum_iff [Finite J] :
    (∃ t, survives a d k t ∧ ∀ b : R,
      (∃ u, survives a d k u ∧ cost c u ≤ b) ↔ cost c t ≤ b) ↔
      ∀ i, required (d i) (k i) ≤ (a i).card := by
  constructor
  · rintro ⟨t, ht, _⟩ i
    exact ((survives_iff a d k t).mp ht i).trans (Finset.card_le_card Finset.inter_subset_right)
  · intro h
    classical
    let := Fintype.ofFinite J
    let plans := Finset.univ.filter (survives a d k)
    have hm (u : Finset J) : u ∈ plans ↔ survives a d k u := by simp [plans]
    have hall : survives a d k Finset.univ := by
      simpa [survives_iff] using h
    obtain ⟨t, ht, hmin⟩ := plans.exists_min_image (cost c) ⟨_, (hm _).mpr hall⟩
    refine ⟨t, (hm t).mp ht, fun b ↦ ⟨?_, fun hb ↦ ⟨t, (hm t).mp ht, hb⟩⟩⟩
    rintro ⟨u, hu, hb⟩
    exact (hmin u ((hm u).mpr hu)).trans hb

variable [IsStrictOrderedRing R]

/-- Transfer the failure test to ordinary additive service coverage. -/
theorem survives_iff_feasible :
    survives a d k s ↔ s ∈ feasible (incidence a : I → J → R)
      (fun i ↦ (required (d i) (k i) : R)) := by
  rw [survives_iff]
  change _ ↔ ∀ i, _ ≤ service _ s i
  simp only [service, incidence, Finset.sum_boole, Nat.cast_le]
  have h (i : I) : s.filter (fun j ↦ j ∈ a i) = s ∩ a i := by ext; simp
  simp only [h]

/-- A row with exactly enough available sites forces every one of them into
every resilient plan, including sites shared with other rows. -/
theorem mandatory (hs : survives a d k s) (i : I)
    (hi : (a i).card = required (d i) (k i)) : a i ⊆ s := by
  have h := (survives_iff a d k s).mp hs i
  rw [← hi] at h
  have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_right h
  exact he ▸ (Finset.inter_subset_left : s ∩ a i ⊆ s)

/-- If every site in a working plan has a witness row forcing its purchase,
the sum of their nonnegative costs is the exact budget threshold.
The witness rows need not be disjoint. -/
theorem affordable_iff_of_mandatory (hc : ∀ j, 0 ≤ c j) (hs : survives a d k s)
    (hw : ∀ j ∈ s, ∃ i, j ∈ a i ∧ (a i).card = required (d i) (k i)) (b : R) :
    (∃ t, survives a d k t ∧ cost c t ≤ b) ↔ cost c s ≤ b := by
  refine ⟨?_, fun h ↦ ⟨s, hs, h⟩⟩
  rintro ⟨t, ht, hb⟩
  have hsub : s ⊆ t := by
    intro j hj
    obtain ⟨i, hij, hi⟩ := hw j hj
    exact mandatory a d k t ht i hi hij
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hc j).trans hb

variable [Fintype I] [Fintype J]

/-- If a resilient plan attains the corrected price bound, this number is
the exact threshold for buying one plan before the disaster is known. -/
theorem affordable_iff_of_tight (p : I → R) (hp : ∀ i, 0 ≤ p i)
    (hs : survives a d k s)
    (he : cost c s = bound (incidence a) c (fun i ↦ ↑(required (d i) (k i))) p)
    (b : R) :
    (∃ t, survives a d k t ∧ cost c t ≤ b) ↔
      bound (incidence a) c (fun i ↦ ↑(required (d i) (k i))) p ≤ b := by
  simp_rw [survives_iff_feasible (R := R)]
  exact ServiceCover.affordable_iff_of_tight _ _ _ _ _ hp
    ((survives_iff_feasible (R := R) a d k s).mp hs) he b

end MathEconLib.Optimization.ResilientCover
