/-
Copyright (c) 2026 Bo Cowgill, Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Ruiz Chen
-/
module

public import MathEconLib.Auction.Affiliation.FiniteCondExp
public import MathEconLib.ForMathlib.Order.StrongSetOrder

/-! # Monotone conditional expectations (finite case)

The theorem `monotoneOn_condExpOn_signalBlockSlice_of_affiliated` is the finite
exact-observation analogue of the block-conditioning consequence of Milgrom and
Weber (1982), §3, Theorem 5. With affiliated weights and a nondecreasing payoff,
the conditional average is nondecreasing in the coordinatewise order on realized
blocks of signals.

We work over a finite support `S : Finset (Fin n → ℝ)` closed under the
pointwise lattice operations (`IsSublattice`), with weights `f` positive
on `S`. The discrete conditional expectation `condExpSlice` is the
`f`-weighted average of `g` over the slice `{x ∈ S | x i = t}`.
When `S` has positive total weight, normalization gives a discrete probability
law; no continuous signal law or continuous conditional-expectation identity is supplied here.

The reusable conditional-expectation comparison is proved in
`FiniteCondExp.lean`.  Its proof uses the **four functions theorem
(Ahlswede–Daykin inequality)** on the distributive lattice `Fin n → ℝ`.
This file verifies the required supremum and infimum conditions for the fibers at
comparable blocks. Conditioning on one signal is the singleton-block case.
`WinnersCurse.lean` uses the same finite comparison for the winner's-curse inequality.
This approach avoids the Holley/FOSD route entirely.

The continuous case (affiliation ⇒ monotone likelihood ratio ⇒ first-order
stochastic dominance ⇒ monotone conditional expectations) and the linkage principle
are future work.

## References

Paul R. Milgrom and Robert J. Weber (1982), *A Theory of Auctions and Competitive Bidding*,
Econometrica 50(5), 1089–1122, §3, Theorem 5, p. 1100.
[Paper](https://web.stanford.edu/~milgrom/publishedarticles/A%20Theory%20of%20Auctions%20and%20Competitive%20Bidding.pdf)
-/

namespace MathEconLib

@[expose] public section

open Finset

namespace Auction.Affiliation

/-- The profiles in `S` whose observed coordinates `I` agree with the block `s`.
The coordinates outside `I` are restricted only by membership in `S`. -/
noncomputable def signalBlockSlice {n : ℕ} (S : Finset (Fin n → ℝ))
    (I : Finset (Fin n)) (s : ↥I → ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact S.filter (fun x ↦ I.restrict x = s)

@[simp] theorem mem_signalBlockSlice {n : ℕ} {S : Finset (Fin n → ℝ)}
    {I : Finset (Fin n)} {s : ↥I → ℝ} {x : Fin n → ℝ} :
    x ∈ signalBlockSlice S I s ↔ x ∈ S ∧ ∀ j : ↥I, x j = s j := by
  simp [signalBlockSlice, funext_iff]

private theorem signalBlockPreimages_strongSetLE {n : ℕ} {S : Finset (Fin n → ℝ)}
    (hsub : IsSublattice (S : Set (Fin n → ℝ))) {I : Finset (Fin n)}
    {A B : Set (↥I → ℝ)} (hAB : StrongSetLE A B) :
    StrongSetLE ((S : Set (Fin n → ℝ)) ∩ (fun x ↦ I.restrict x) ⁻¹' A)
      ((S : Set (Fin n → ℝ)) ∩ (fun x ↦ I.restrict x) ⁻¹' B) := by
  let π : LatticeHom (Fin n → ℝ) (↥I → ℝ) :=
    { toFun := fun x ↦ I.restrict x
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl }
  exact hsub.strongSetLE_self.inter (hAB.preimage_latticeHom π)

/-- On a sublattice, exact fibers of ordered signal blocks are strongly ordered. -/
theorem signalBlockSlice_strongSetLE {n : ℕ} {S : Finset (Fin n → ℝ)}
    (hsub : IsSublattice (S : Set (Fin n → ℝ))) {I : Finset (Fin n)}
    {s t : ↥I → ℝ} (hst : s ≤ t) :
    StrongSetLE (signalBlockSlice S I s : Set (Fin n → ℝ))
      (signalBlockSlice S I t : Set (Fin n → ℝ)) := by
  have hSlice (u : ↥I → ℝ) :
      (signalBlockSlice S I u : Set (Fin n → ℝ)) =
        (S : Set (Fin n → ℝ)) ∩ (fun x ↦ I.restrict x) ⁻¹' {u} := by
    ext x
    simp only [Finset.mem_coe, mem_signalBlockSlice, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact and_congr_right fun _ ↦ funext_iff.symm
  rw [hSlice s, hSlice t]
  exact signalBlockPreimages_strongSetLE hsub (strongSetLE_singleton_iff.mpr hst)

private theorem condExpOn_le_of_affiliated_of_subsets {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S A B : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (h0 : ∀ x ∈ S, 0 ≤ f x) (hg : MonotoneOn g (S : Set (Fin n → ℝ)))
    (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hAB : StrongSetLE (A : Set (Fin n → ℝ)) (B : Set (Fin n → ℝ)))
    (hA : 0 < ∑ x ∈ A, f x) (hB : 0 < ∑ x ∈ B, f x) :
    condExpOn f g A ≤ condExpOn f g B := by
  have hsubset : (A : Set (Fin n → ℝ)) ∪ (B : Set (Fin n → ℝ)) ⊆ S :=
    fun _ hx ↦ hx.elim (fun ha ↦ hAS ha) (fun hb ↦ hBS hb)
  refine condExpOn_le_condExpOn_of_strongSetLE hAB
    (fun x hx ↦ h0 x (hsubset hx)) (hg.mono hsubset) ?_ hA hB
  intro a _ b _
  simpa only [mul_comm (f (a ⊔ b))] using hf a b

/-- Ordered exact blocks with positive total mass have ordered conditional payoffs.
The weights may vanish at individual profiles, and the payoff need only be monotone on `S`. -/
theorem condExpOn_signalBlockSlice_le_of_affiliated {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (h0 : ∀ x ∈ S, 0 ≤ f x)
    (hsub : IsSublattice (S : Set (Fin n → ℝ))) (hg : MonotoneOn g (S : Set (Fin n → ℝ)))
    {I : Finset (Fin n)} {s t : ↥I → ℝ} (hst : s ≤ t)
    (hs : 0 < ∑ x ∈ signalBlockSlice S I s, f x) (ht : 0 < ∑ x ∈ signalBlockSlice S I t, f x) :
    condExpOn f g (signalBlockSlice S I s) ≤ condExpOn f g (signalBlockSlice S I t) := by
  exact condExpOn_le_of_affiliated_of_subsets hf h0 hg
    (fun _ hx ↦ (mem_signalBlockSlice.mp hx).1) (fun _ hx ↦ (mem_signalBlockSlice.mp hx).1)
    (signalBlockSlice_strongSetLE hsub hst) hs ht

/-- Under affiliated weights that are strictly positive on the finite sublattice `S`,
the conditional average of a monotone payoff is nondecreasing in the observed block.
The order on blocks is coordinatewise. Strict positivity on `S` ensures that every
nonempty fiber has the positive total mass needed for conditioning. For a finitely
supported nonnegative affiliated mass function one may take `S` to be its positive
support. Affiliation forces the meet and join of two positive-weight profiles to
have positive weight, and dropping zero-weight profiles preserves the weighted sums. -/
theorem monotoneOn_condExpOn_signalBlockSlice_of_affiliated {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ)))
    (hg : Monotone g) (I : Finset (Fin n)) :
    MonotoneOn (fun s ↦ condExpOn f g (signalBlockSlice S I s))
      {s | (signalBlockSlice S I s).Nonempty} := by
  intro s hs t ht hst
  refine condExpOn_signalBlockSlice_le_of_affiliated hf
    (fun x hx ↦ (hpos x hx).le) hsub (hg.monotoneOn _) hst ?_ ?_
  · exact sum_pos_on_of_pos hpos (fun _ hx ↦ (mem_signalBlockSlice.mp hx).1) hs
  · exact sum_pos_on_of_pos hpos (fun _ hx ↦ (mem_signalBlockSlice.mp hx).1) ht

/-- Observing one coordinate gives the usual scalar signal slice. -/
@[simp] theorem signalBlockSlice_singleton {n : ℕ}
    (S : Finset (Fin n → ℝ)) (i : Fin n) (t : ℝ) :
    signalBlockSlice S {i} (fun _ ↦ t) = S.filter (fun x ↦ x i = t) := by
  ext x
  simp only [mem_signalBlockSlice, mem_filter]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h ⟨i, mem_singleton_self i⟩, fun h j ↦ by
      rwa [mem_singleton.mp j.property]⟩

/-- The profiles in `S` whose observed coordinates `I` lie in the closed box
with lower endpoint `lo` and upper endpoint `hi`. -/
noncomputable def signalBlockBoxSlice {n : ℕ} (S : Finset (Fin n → ℝ))
    (I : Finset (Fin n)) (lo hi : ↥I → ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact S.filter (fun x ↦ lo ≤ I.restrict x ∧ I.restrict x ≤ hi)

@[simp] theorem mem_signalBlockBoxSlice {n : ℕ}
    {S : Finset (Fin n → ℝ)} {I : Finset (Fin n)} {lo hi : ↥I → ℝ} {x : Fin n → ℝ} :
    x ∈ signalBlockBoxSlice S I lo hi ↔
      x ∈ S ∧ (∀ j : ↥I, lo j ≤ x j) ∧ ∀ j : ↥I, x j ≤ hi j := by
  simp only [signalBlockBoxSlice, mem_filter, Pi.le_def, Finset.restrict]

/-- A closed signal box with coincident endpoints is the corresponding exact observation. -/
@[simp] theorem signalBlockBoxSlice_self {n : ℕ} (S : Finset (Fin n → ℝ))
    (I : Finset (Fin n)) (s : ↥I → ℝ) :
    signalBlockBoxSlice S I s s = signalBlockSlice S I s := by
  ext x
  rw [mem_signalBlockBoxSlice, mem_signalBlockSlice]
  exact and_congr_right fun _ ↦
    ⟨fun h j ↦ le_antisymm (h.2 j) (h.1 j), fun h ↦ ⟨fun j ↦ (h j).ge, fun j ↦ (h j).le⟩⟩

/-- On a sublattice, closed signal boxes are strongly ordered when both endpoint blocks rise. -/
theorem signalBlockBoxSlice_strongSetLE {n : ℕ} {S : Finset (Fin n → ℝ)}
    (hsub : IsSublattice (S : Set (Fin n → ℝ))) {I : Finset (Fin n)}
    {lo hi lo' hi' : ↥I → ℝ} (hlo : lo ≤ lo') (hhi : hi ≤ hi') :
    StrongSetLE (signalBlockBoxSlice S I lo hi : Set (Fin n → ℝ))
      (signalBlockBoxSlice S I lo' hi' : Set (Fin n → ℝ)) := by
  have hSlice (l u : ↥I → ℝ) :
      (signalBlockBoxSlice S I l u : Set (Fin n → ℝ)) =
        (S : Set (Fin n → ℝ)) ∩ (fun x ↦ I.restrict x) ⁻¹' Set.Icc l u := by
    classical
    ext x
    simp [signalBlockBoxSlice]
  rw [hSlice lo hi, hSlice lo' hi']
  exact signalBlockPreimages_strongSetLE hsub (strongSetLE_Icc hlo hhi)

/-- Ordered closed signal boxes of positive total mass have ordered conditional payoffs.
Individual weights may be zero, and the payoff need only be monotone on `S`. -/
theorem condExpOn_signalBlockBoxSlice_le_of_affiliated_of_pos_mass {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)} {I : Finset (Fin n)}
    (hf : Affiliated f) (h0 : ∀ x ∈ S, 0 ≤ f x)
    (hsub : IsSublattice (S : Set (Fin n → ℝ))) (hg : MonotoneOn g (S : Set (Fin n → ℝ)))
    {lo hi lo' hi' : ↥I → ℝ} (hlo : lo ≤ lo') (hhi : hi ≤ hi')
    (hA : 0 < ∑ x ∈ signalBlockBoxSlice S I lo hi, f x)
    (hB : 0 < ∑ x ∈ signalBlockBoxSlice S I lo' hi', f x) :
    condExpOn f g (signalBlockBoxSlice S I lo hi) ≤
      condExpOn f g (signalBlockBoxSlice S I lo' hi') := by
  exact condExpOn_le_of_affiliated_of_subsets hf h0 hg
    (fun _ hx ↦ (mem_signalBlockBoxSlice.mp hx).1) (fun _ hx ↦ (mem_signalBlockBoxSlice.mp hx).1)
    (signalBlockBoxSlice_strongSetLE hsub hlo hhi) hA hB

/-- With affiliated weights positive on `S`, the conditional average of a monotone payoff increases
when both endpoints of the observed signal box rise coordinatewise. Both boxes must contain a
profile in `S`, ensuring positive mass. The boxes may overlap. This is the finite box-conditioning
analogue of Milgrom and Weber (1982), §3, Theorem 5. -/
theorem condExpOn_signalBlockBoxSlice_le_of_affiliated {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)} {I : Finset (Fin n)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ))) (hg : Monotone g)
    {lo hi lo' hi' : ↥I → ℝ} (hlo : lo ≤ lo') (hhi : hi ≤ hi')
    (hA : (signalBlockBoxSlice S I lo hi).Nonempty)
    (hB : (signalBlockBoxSlice S I lo' hi').Nonempty) :
    condExpOn f g (signalBlockBoxSlice S I lo hi) ≤
      condExpOn f g (signalBlockBoxSlice S I lo' hi') := by
  refine condExpOn_signalBlockBoxSlice_le_of_affiliated_of_pos_mass hf
    (fun x hx ↦ (hpos x hx).le) hsub (hg.monotoneOn _) hlo hhi ?_ ?_
  · exact sum_pos_on_of_pos hpos (fun _ hx ↦ (mem_signalBlockBoxSlice.mp hx).1) hA
  · exact sum_pos_on_of_pos hpos (fun _ hx ↦ (mem_signalBlockBoxSlice.mp hx).1) hB

/-- The discrete conditional expectation `E[g(X) | Xᵢ = t]` of `g` under the
(possibly unnormalized) weights `f` on `S`: the `f`-weighted average of `g`
over the slice `{x ∈ S | x i = t}`. When the slice is empty (or its `f`-mass
vanishes) the convention `division by zero = 0` applies.
`monotoneOn_condExpSlice_of_affiliated` assumes positive weights and only evaluates
it at heights `t` realized in `S`, where the mass is positive. -/
noncomputable def condExpSlice {n : ℕ} (f g : (Fin n → ℝ) → ℝ)
    (S : Finset (Fin n → ℝ)) (i : Fin n) (t : ℝ) : ℝ :=
  condExpOn f g (S.filter fun x => x i = t)

/-- **Monotone conditional expectations, finite case.** Let the
signal weights `f` be affiliated (`Affiliated`) and positive on the finite
sublattice `S` of signal profiles, and let `g` be nondecreasing.  Then the
discrete conditional expectation `t ↦ E[g(X) | Xᵢ = t]` (`condExpSlice`) is
nondecreasing on the set of realized heights `{x i | x ∈ S}`.

This is `monotoneOn_condExpOn_signalBlockSlice_of_affiliated` for the singleton block `{i}`. -/
theorem monotoneOn_condExpSlice_of_affiliated {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ)))
    (hg : Monotone g) (i : Fin n) :
    MonotoneOn (condExpSlice f g S i) ↑(S.image fun x => x i) := by
  intro t ht t' ht' htt'
  have hrealized {u : ℝ} (hu : u ∈ S.image (fun x ↦ x i)) :
      (signalBlockSlice S {i} (fun _ ↦ u)).Nonempty := by
    simpa only [signalBlockSlice_singleton, filter_nonempty_iff, mem_image] using hu
  simpa only [condExpSlice, signalBlockSlice_singleton] using
    (monotoneOn_condExpOn_signalBlockSlice_of_affiliated hf hpos hsub hg {i})
      (hrealized ht) (hrealized ht') (fun _ ↦ htt')

end Auction.Affiliation

end

end MathEconLib
