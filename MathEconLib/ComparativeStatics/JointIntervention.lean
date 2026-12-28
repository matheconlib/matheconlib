/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLib.ComparativeStatics.MinimumRecruitment
public import MathEconLib.ComparativeStatics.IndustrialResilience

/-!
# Joint recruitment and protection

One contract both commits a firm to adopt before a shock and shields it during
the shock. Adoption and failures follow separate response functions. The
planner wants universal adoption before the shock and essential firms to
survive it. Enumerate safe boundaries, then price only additional recruits.
A cheapest standalone shield need not be the best starting point.
-/

@[expose] public section

namespace MathEconLib.ComparativeStatics.JointIntervention

open Finset ThresholdCascade IndustrialResilience

variable {ι R : Type*} [DecidableEq ι] [Fintype ι]
  (willing exposed : Finset ι → Finset ι) (shock essential : Finset ι)
  [AddCommMonoid R] [LinearOrder R] (price : ι → R)

/-- Least boundary price plus the cost of completing adoption from that boundary. -/
def minimumJoint : R :=
  ((candidates exposed shock essential).image fun b =>
    (∑ i ∈ b, price i) + minimumCost willing price b).min'
      ((candidates_nonempty exposed shock essential).image _)

/-- Exact cost of a single set of contracts meeting both targets. Only exposure
must be monotone. Even signed prices work because the split is disjoint. -/
theorem minimumJoint_isLeast [AddLeftMono R] (hm : Monotone exposed) :
    IsLeast {c : R | ∃ s, Disjoint essential (failures exposed shock s) ∧
      outcome willing s = univ ∧ ∑ i ∈ s, price i = c}
      (minimumJoint willing exposed shock essential price) := by
  constructor
  · have h := min'_mem _ ((candidates_nonempty exposed shock essential).image
      (fun b => (∑ i ∈ b, price i) + minimumCost willing price b))
    obtain ⟨b, hb, he⟩ := mem_image.mp h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
    obtain ⟨s, hs, hc⟩ := minimumCost_attained willing price (boundary exposed shock d)
    obtain ⟨hdj, hu⟩ := (mem_plans willing).mp hs
    refine ⟨_, (safe_iff exposed shock hm essential _).mpr
      ⟨d, subset_compl_iff_disjoint_left.mp (mem_powerset.mp hd), subset_union_left⟩, hu, ?_⟩
    rw [sum_union hdj, hc]
    exact he
  · rintro _ ⟨s, hs, hu, rfl⟩
    obtain ⟨d, hd, hb⟩ := (safe_iff exposed shock hm essential s).mp hs
    let b := boundary exposed shock d
    have hc : b ∈ candidates exposed shock essential :=
      mem_image_of_mem _ (mem_powerset.mpr (subset_compl_iff_disjoint_left.mpr hd))
    have he : b ∪ (s \ b) = s := union_sdiff_of_subset hb
    have hr : s \ b ∈ plans willing b :=
      (mem_plans willing).mpr ⟨disjoint_sdiff_self_right, by rw [he, hu]⟩
    calc
      _ ≤ (∑ i ∈ b, price i) + minimumCost willing price b :=
        min'_le _ _ (mem_image_of_mem _ hc)
      _ ≤ (∑ i ∈ b, price i) + ∑ i ∈ s \ b, price i :=
        add_le_add_right (minimumCost_le willing price hr) _
      _ = _ := by rw [← sum_union (mem_plans willing |>.mp hr).1, he]

/- Firm A is shocked. Its failure exposes essential firm B. Either contract
suffices for safety, but only B triggers universal adoption. Starting with A
costs 1 + 2, while contracting with B alone costs 2. -/
section

private def response (i : Bool) (s : Finset Bool) : Finset Bool :=
  if i ∈ s then Finset.univ else ∅
private def fee (i : Bool) : ℕ := if i then 2 else 1
example : minimumProtection (response false) {false} {true} fee = 1 ∧
    minimumCost (response true) fee {false} = 2 ∧
    minimumJoint (response true) (response false) {false} {true} fee = 2 := by
  decide +kernel

end

end MathEconLib.ComparativeStatics.JointIntervention
