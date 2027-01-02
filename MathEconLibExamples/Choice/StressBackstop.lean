/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.Choice.StressTransfers
public import MathEconLibExamples.Choice.RegionalBankCapital

/-!
# Systemic payment protection with emergency line outages

Stocks precede the shock. Both injections and transfers can respond to cash
and line availability. The policy test permits unrestricted interregional
debt. The closed price uses the full payment condition of RegionalBankCapital.
-/

@[expose] public noncomputable section

namespace MathEconLib.Examples.Choice.StressBackstop

open InterbankClearing ContagionCapital RobustBankCapital EmergencyTransfers
open RegionalBankCapital StressTransfers

variable {I R S : Type*} [Fintype I] [DecidableEq R] [Fintype R]
    (region : I → R) (share : I → I → ℝ) (face floor : I → ℝ)
    (cash : S → I → ℝ) (k : S → R → ℝ)

/-- One ex ante stock vector must support safe payments after every shock. -/
def protects (B : ℝ) : Prop :=
  ∃ b : R → ℝ, (∀ r, 0 ≤ b r) ∧ (∑ r, b r) ≤ B ∧
    ∀ s, ∃ c, safe share face (cash s) floor c ∧ canFund b (k s) (regional region c)

variable [Fintype S] [Nonempty S] [Nonempty R]

/-- Effective limits depend on the chosen policy when debt crosses regions. -/
theorem policy (hk : ∀ s r, 0 ≤ k s r) (B : ℝ) :
    protects region share face floor cash k B ↔
      ∃ c : S → I → ℝ, (∀ s, safe share face (cash s) floor (c s)) ∧
        let d := fun s => regional region (c s)
        cost d (credit d k) ≤ B := by
  constructor
  · rintro ⟨b, nn, budget, ok⟩
    choose c hc fund using ok
    exact ⟨c, hc, (budget_iff _ k hk B).mpr ⟨b, nn, budget, fund⟩⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨b, nn, budget, fund⟩ :=
      (budget_iff (fun s => regional region (c s)) k hk B).mp h
    exact ⟨b, nn, budget, fun s => ⟨c s, hc s, fund s⟩⟩

/-- Exact attained minimum and gain over immobile stocks when cross-region
debtors already pay in full at the guaranteed clearing vector. -/
theorem value (hk : ∀ s r, 0 ≤ k s r) (hs : ∀ j i, 0 ≤ share j i)
    (outside : ∀ j, ∑ i, share j i < 1) (he : ∀ s i, 0 ≤ cash s i)
    (bounds : ∀ i, 0 ≤ floor i ∧ floor i ≤ face i)
    {p : S → I → ℝ} (hp : ∀ s, clears share face (cash s) floor (p s))
    (cross : ∀ s j i, region j ≠ region i → share j i = 0 ∨ p s j = face j) :
    let d := fun s => regional region (injection share (cash s) floor (p s))
    (∀ B, protects region share face floor cash k B ↔ cost d (credit d k) ≤ B) ∧
      cost d 0 - cost d (credit d k) =
        min ((∑ r, peak d r) - pooled d) (∑ r, min (peak d r) (credit d k r)) := by
  intro d
  have base := transfer_value region share face floor cash hs outside he bounds hp cross
  refine ⟨fun B => ?_, base.2.2 _⟩
  rw [budget_iff d k hk]
  constructor
  · rintro ⟨b, nn, budget, fund⟩
    refine ⟨b, nn, budget, fun s => ?_⟩
    obtain ⟨c, hc, t, balance, limit, cover⟩ := fund s
    have hf (i) := (bounds i).1.trans (bounds i).2
    obtain ⟨q, _, hq, _, _⟩ := extremal share face (cash s + c) 0 hs hf (fun _ => le_rfl)
    have impl : implements share face (cash s) floor c := ⟨hc.1, q, hq, hc.2 q hq⟩
    exact ⟨t, balance, limit, le_trans (regional_lower region share face floor hs
      (fun j => (outside j).le) (he s) (hp s) (cross s) impl) cover⟩
  · rintro ⟨b, nn, budget, fund⟩
    exact ⟨b, nn, budget, fun s =>
      ⟨_, safe_of_cover share face floor hs outside bounds (hp s) le_rfl, fund s⟩⟩

end MathEconLib.Examples.Choice.StressBackstop
