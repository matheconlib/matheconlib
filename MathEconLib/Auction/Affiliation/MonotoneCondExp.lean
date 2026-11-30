/-
Copyright (c) 2026 Bo Cowgill, Ruiz Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill, Ruiz Chen
-/
module

public import MathEconLib.Auction.Affiliation.FiniteCondExp

/-! # Monotone conditional expectations (finite case)

This file proves monotonicity of finite conditional expectations: if the signal
weights `f` are affiliated (`Affiliated`) and `g` is a nondecreasing function of the
signal profile, then conditioning on an observed block gives a conditional average
that is nondecreasing in the coordinatewise order on realized blocks.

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
  exact S.filter (fun x ↦ ∀ j : ↥I, x j = s j)

@[simp] theorem mem_signalBlockSlice {n : ℕ} {S : Finset (Fin n → ℝ)}
    {I : Finset (Fin n)} {s : ↥I → ℝ} {x : Fin n → ℝ} :
    x ∈ signalBlockSlice S I s ↔ x ∈ S ∧ ∀ j : ↥I, x j = s j := by
  simp [signalBlockSlice]

/-- Under affiliated weights that are strictly positive on the finite sublattice `S`,
the conditional average of a monotone payoff is nondecreasing in the observed block.
The order on blocks is coordinatewise. The domain consists of realized blocks, whose
fibers have positive mass under the stated weight hypothesis. For a finite nonnegative
affiliated mass function one may take `S` to be its positive-weight support. -/
theorem monotoneOn_condExpBlockSlice_of_affiliated {n : ℕ}
    {f g : (Fin n → ℝ) → ℝ} {S : Finset (Fin n → ℝ)}
    (hf : Affiliated f) (hpos : ∀ x ∈ S, 0 < f x)
    (hsub : IsSublattice (↑S : Set (Fin n → ℝ)))
    (hg : Monotone g) (I : Finset (Fin n)) :
    MonotoneOn (fun s ↦ condExpOn f g (signalBlockSlice S I s))
      {s | (signalBlockSlice S I s).Nonempty} := by
  intro s hs t ht hst
  refine condExpOn_le_condExpOn_of_affiliated hf hpos hsub hg
    (fun _ hx ↦ (mem_signalBlockSlice.mp hx).1)
    (fun _ hx ↦ (mem_signalBlockSlice.mp hx).1) hs ht ?_ ?_
  all_goals intro a ha b hb
  all_goals rw [mem_signalBlockSlice] at ha hb ⊢
  · exact ⟨hsub.supClosed ha.1 hb.1, fun j ↦ by
      rw [Pi.sup_apply, ha.2 j, hb.2 j, sup_eq_right.2 (hst j)]⟩
  · exact ⟨hsub.infClosed ha.1 hb.1, fun j ↦ by
      rw [Pi.inf_apply, ha.2 j, hb.2 j, inf_eq_left.2 (hst j)]⟩

/-- Observing one coordinate gives the usual scalar signal slice. -/
@[simp] theorem signalBlockSlice_singleton {n : ℕ}
    (S : Finset (Fin n → ℝ)) (i : Fin n) (t : ℝ) :
    signalBlockSlice S {i} (fun _ ↦ t) = S.filter (fun x ↦ x i = t) := by
  ext x
  simp only [mem_signalBlockSlice, mem_filter]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h ⟨i, mem_singleton_self i⟩, fun h j ↦ by
      rwa [mem_singleton.mp j.property]⟩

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

For realized heights `t ≤ t'`, let `A` and `B` be the corresponding slices of
`S`.  Both slices are nonempty.  Moreover, the pointwise infimum of a profile
in `A` with a profile in `B` returns to `A`, while their pointwise supremum
returns to `B`.  The result is therefore a direct application of
`condExpOn_le_condExpOn_of_affiliated`. -/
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
    (monotoneOn_condExpBlockSlice_of_affiliated hf hpos hsub hg {i})
      (hrealized ht) (hrealized ht') (fun _ ↦ htt')

end Auction.Affiliation

end

end MathEconLib
