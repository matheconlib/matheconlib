/-
Copyright (c) 2026 Bo Cowgill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Cowgill
-/
module

public import MathEconLib.GameTheory.Strategic.Basic
public import MathEconLib.Identification
public import MathEconLib.Probability.FinDist.SupportedCoupling
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharp identification in a finite entry game

Two firms know the market type and simultaneously choose whether to enter. Staying out pays zero.
Joint entry pays each firm minus one. A sole entrant earns one, except that firm two earns minus
one in the unique-equilibrium market. The analyst observes only the distribution of entry profiles
and allows arbitrary lotteries over each market's pure Nash equilibria.

If one quarter of observed markets have firm two alone and the rest have firm one alone, the share
of markets where either firm can enter alone is sharply identified to the interval `[1/4, 1]`.
A mass of at least one quarter of those markets is necessary to account for firm two's entry.
Every larger share can allocate the remaining mass to firm one.

This is a finite pure-outcome illustration of the selection inequalities in Alfred Galichon and
Marc Henry (2011), *Set Identification in Models with Multiple Equilibria*, Example 1 and
Theorems 1 and 3. [DOI: 10.1093/restud/rdr008](https://doi.org/10.1093/restud/rdr008).
-/

@[expose] public section

namespace MathEconLib.Examples.Econometrics.EntryGame

open MathEconLib.GameTheory MathEconLib.Identification MathEconLib.Probability

/-- The two firms' simultaneous entry decisions, with `true` denoting entry. -/
abbrev Profile := Fin 2 → Bool

/-- Firm one enters alone. -/
def firstOnly : Profile := ![true, false]

/-- Firm two enters alone. -/
def secondOnly : Profile := ![false, true]

/-- The entry game with one pure equilibrium when `either = false` and two when `either = true`. -/
def game (either : Bool) : StrategicGame (Fin 2) (fun _ ↦ Bool) ℤ where
  payoff i a :=
    if a i then
      if a (if i = 0 then 1 else 0) then -1 else if i = 0 ∨ either = true then 1 else -1
    else 0

/-- Firm one alone is always a pure Nash equilibrium. Firm two alone is one in type `true`. -/
theorem isNash_iff_menu (t : Bool) (a : Profile) :
    (game t).IsNash a ↔ a = firstOnly ∨ (t = true ∧ a = secondOnly) := by
  rw [StrategicGame.isNash_iff]
  cases t <;> fin_cases a <;> decide

/-- The law of market types when a share `θ` admits both sole-entry equilibria. -/
noncomputable def typeLaw (θ : unitInterval) : FinDist Bool :=
  FinDist.mixture θ (FinDist.pure true) (FinDist.pure false)

/-- The observed entry-profile law has one quarter firm two alone and three quarters firm one
alone. -/
noncomputable def observedLaw : FinDist Profile :=
  FinDist.mixture ⟨1 / 4, by constructor <;> norm_num⟩
    (FinDist.pure secondOnly) (FinDist.pure firstOnly)

/-- A market-type share and a joint law for the market type and its selected entry profile. -/
abbrev Candidate := unitInterval × FinDist (Bool × Profile)

/-- Admissible models have the stated type marginal and assign positive mass only to pure Nash
outcomes of their type. -/
def admissible : Set Candidate :=
  {m | m.2.map Prod.fst = typeLaw m.1 ∧ ∀ t a, 0 < m.2 (t, a) → (game t).IsNash a}

/-- Shares attainable by an admissible model with the observed entry-profile law. -/
noncomputable def identifiedShares : Set ℝ :=
  identifiedSet admissible (fun m ↦ m.2.map Prod.snd) (fun m ↦ (m.1 : ℝ)) observedLaw

private lemma firstOnly_ne_secondOnly : firstOnly ≠ secondOnly := by
  intro h
  exact Bool.noConfusion (congrFun h (0 : Fin 2))

open scoped Classical in
private lemma demand_mass (B : Finset Profile) :
    ∑ a ∈ B, observedLaw a =
      (if secondOnly ∈ B then (1 / 4 : ℝ) else 0) +
        (if firstOnly ∈ B then (3 / 4 : ℝ) else 0) := by
  simp only [observedLaw, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq]
  split_ifs <;> norm_num

open scoped Classical in
private lemma available_mass (θ : unitInterval) (B : Finset Profile) :
    ∑ t with ∃ a ∈ B, (game t).IsNash a, typeLaw θ t =
      (if firstOnly ∈ B then 1 - (θ : ℝ) else 0) +
        (if firstOnly ∈ B ∨ secondOnly ∈ B then (θ : ℝ) else 0) := by
  have hfalse : (∃ a ∈ B, (game false).IsNash a) ↔ firstOnly ∈ B := by
    simp only [isNash_iff_menu]
    simp [and_comm]
  have htrue : (∃ a ∈ B, (game true).IsNash a) ↔ firstOnly ∈ B ∨ secondOnly ∈ B := by
    simp only [isNash_iff_menu]
    simp [and_comm]
  rw [Finset.sum_filter, Fintype.sum_bool]
  simp only [hfalse, htrue, typeLaw, ← FinDist.pmf_eq_coe, FinDist.mixture_pmf, FinDist.pure_pmf]
  simp [add_comm]

private lemma exists_coupling_iff (θ : unitInterval) :
    (∃ γ : FinDist (Bool × Profile), γ.map Prod.fst = typeLaw θ ∧
      γ.map Prod.snd = observedLaw ∧ ∀ t a, 0 < γ (t, a) → (game t).IsNash a) ↔
      (1 / 4 : ℝ) ≤ (θ : ℝ) := by
  classical
  rw [FinDist.exists_supported_coupling_iff_sum_le]
  constructor
  · intro h
    have hsingleton := h {secondOnly}
    rw [demand_mass, available_mass] at hsingleton
    simpa [firstOnly_ne_secondOnly] using hsingleton
  · intro h B
    rw [demand_mass, available_mass]
    by_cases h₁ : firstOnly ∈ B <;> by_cases h₂ : secondOnly ∈ B <;>
      simp [h₁, h₂] <;> linarith [θ.2.1, θ.2.2]

/-- Exactly the shares from one quarter to one can produce the observed entry frequencies. -/
theorem identifiedShares_eq : identifiedShares = Set.Icc (1 / 4 : ℝ) 1 := by
  ext x
  rw [identifiedShares, mem_identifiedSet]
  constructor
  · rintro ⟨⟨θ, γ⟩, h, hobs, rfl⟩
    exact ⟨(exists_coupling_iff θ).mp ⟨γ, h.1, hobs, h.2⟩, θ.2.2⟩
  · rintro ⟨h₀, h₁⟩
    have hx : 0 ≤ x := by linarith
    let θ : unitInterval := ⟨x, hx, h₁⟩
    obtain ⟨γ, hfst, hsnd, hs⟩ := (exists_coupling_iff θ).mpr h₀
    exact ⟨(θ, γ), ⟨hfst, hs⟩, hsnd, rfl⟩

end MathEconLib.Examples.Econometrics.EntryGame
