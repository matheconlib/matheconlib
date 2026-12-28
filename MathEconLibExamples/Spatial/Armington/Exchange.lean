/-
Copyright (c) 2026 Feng Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Feng Lin
-/
module

public import MathEconLib.GeneralEquilibrium.PureExchange.Basic
public import MathEconLibExamples.Spatial.Armington.FiniteCESDemand

/-!
# Armington exchange in units shipped

There are finitely many cities. City `j` owns `Q j` units of its own good. Delivering one unit from
`i` to `j` takes `τ i j` units at the origin. Households pay for the units shipped and value the
units delivered, so one price vector serves all cities and destination-specific delivery costs enter
preferences.

Assume at least one city, an elasticity of substitution `σ > 1`, and strictly positive trade
costs, supplies of each city's own good, and producer prices. Then
`isWalrasianEquilibrium_iff_share_and_clearing` reduces a Walrasian equilibrium of `PureExchange` to
the CES spending rule and exact clearing in units shipped.

From origin `i` to destination `j`, shipments are `(q j).val i`, deliveries are
`(q j).val i / τ i j`, and sales are `p i * (q j).val i`.

## References

Paul S. Armington (1969), *A Theory of Demand for Products Distinguished by Place of Production*,
*IMF Staff Papers* **16**(1), 159–178. [DOI: 10.2307/3866403](https://doi.org/10.2307/3866403).
The paper studies demand. This example adds fixed endowments, trade costs, and market clearing.
-/

@[expose] public section

set_option autoImplicit false

open Finset MathEconLib.Preferences MathEconLib.RevealedPreference
open MathEconLib.GeneralEquilibrium.PureExchange
open MathEconLib.Examples.Spatial.Armington.FiniteCES

namespace MathEconLib.Examples.Spatial.Armington

variable {N : ℕ} {σ : ℝ} {τ : Fin N → Fin N → ℝ} {Q : Fin N → ℝ} {p : Bundle N}

/-- City `j` ranks shipped bundles `q` by CES utility of delivered quantities `q i / τ i j`. -/
noncomputable def preferences (σ : ℝ) (τ : Fin N → Fin N → ℝ) (j : Fin N) :
    CompletePreference (Orthant N) :=
  CompletePreference.ofUtility fun q => cesUtility σ fun i => q.val i / τ i j

/-- City `j` owns `Q j` units of its own good and none of the others. -/
def endowment (Q : Fin N → ℝ) (j : Fin N) : Bundle N := Pi.single j (Q j)

/-- For `σ > 1`, positive producer prices, a positive endowment `Q j`, and positive trade costs into
city `j`, including its domestic trade, city `j` demands a bundle exactly when spending on each good
equals its CES share of income. -/
theorem mem_demand_iff_spending_eq_share (hσ : 1 < σ) (j : Fin N) (hτ : ∀ i, 0 < τ i j)
    (hQ : 0 < Q j) (hp : ∀ i, 0 < p i) (q : Orthant N) :
    q ∈ demand (preferences σ τ j) (endowment Q j) p ↔
      ∀ i, p i * q.val i =
        p j * Q j * (τ i j * p i) ^ (1 - σ) / ∑ k, (τ k j * p k) ^ (1 - σ) := by
  have : Nonempty (Fin N) := ⟨j⟩
  have hinc : dot p (endowment Q j) = p j * Q j := by
    simp [endowment, dot]
  have hsp (x : Fin N → ℝ) (i : Fin N) : τ i j * p i * (x i / τ i j) = p i * x i := by
    field_simp [(hτ i).ne']
  have hcost : ∀ x : Fin N → ℝ, ∑ i, τ i j * p i * (x i / τ i j) = dot p x := fun x =>
    sum_congr rfl fun i _ => hsp x i
  have key := optimal_iff_spending_eq_share hσ (mul_pos (hp j) hQ) (fun i => mul_pos (hτ i) (hp i))
    (c := fun i => q.val i / τ i j) (fun i => div_nonneg (q.property i) (hτ i).le)
  simp only [hsp] at key
  rw [← key, mem_demand]
  simp only [budgetSet, Set.mem_ofPred_eq, hinc]
  refine and_congr_right fun _ => ⟨fun h y hy hb => ?_, fun h y hb => ?_⟩
  · have hy' : Nonnegative fun i => τ i j * y i := fun i => mul_nonneg (hτ i).le (hy i)
    have hcancel : (fun i => τ i j * y i / τ i j) = y :=
      funext fun i => mul_div_cancel_left₀ _ (hτ i).ne'
    have := h ⟨_, hy'⟩ (by
      rw [← hcost]; simpa only [mul_div_cancel_left₀ _ (hτ _).ne'] using hb)
    change cesUtility σ (fun i => τ i j * y i / τ i j) ≤ _ at this
    rwa [hcancel] at this
  · exact h _ (fun i => div_nonneg (y.property i) (hτ i).le) (by rwa [hcost])

/-- With at least one city, `σ > 1`, and positive trade costs, supplies, and prices, a
Walrasian equilibrium is the CES spending rule plus exact clearing. -/
theorem isWalrasianEquilibrium_iff_share_and_clearing [Nonempty (Fin N)] (hσ : 1 < σ)
    (hτ : ∀ i j, 0 < τ i j) (hQ : ∀ j, 0 < Q j) (hp : ∀ i, 0 < p i) (q : Fin N → Orthant N) :
    IsWalrasianEquilibrium (endowment Q) (preferences σ τ) p q ↔
      (∀ j i, p i * (q j).val i =
        p j * Q j * (τ i j * p i) ^ (1 - σ) / ∑ k, (τ k j * p k) ^ (1 - σ)) ∧
      ∀ i, ∑ j, (q j).val i = Q i := by
  rw [isWalrasianEquilibrium_iff]
  simp only [fun j => mem_demand_iff_spending_eq_share hσ j (fun i => hτ i j) (hQ j) hp]
  have he : ∀ j, Nonnegative (endowment Q j) := fun j =>
    Pi.single_nonneg.2 (hQ j).le
  have hp0 : p ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty (Fin N)›; simpa [h] using hp i
  have hclear : (∑ j, (q j).val = ∑ j, endowment Q j) ↔
      ∀ i, ∑ j, (q j).val i = Q i := by
    simp only [funext_iff, Finset.sum_apply, endowment, Finset.sum_pi_single, mem_univ,
      ite_true]
  rw [hclear]
  exact ⟨fun h => h.2.2.2, fun h => ⟨he, fun i => (hp i).le, hp0, h⟩⟩

end MathEconLib.Examples.Spatial.Armington
