/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import MathEconLibExamples.AssetPricing.RobustAPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Value of loading information under a factor mandate

A premium policy sees a signal of the loading scenario. The desk applies the selected
premia to the realized loadings and trades on a finite menu. True means are fixed.
Only the benchmark may trade directly on them. Signed trades incur a separable
quadratic cost. Fees and utility are in the same units.

Welfare is measured by worst-case regret relative to optimal trades on the same
menu. The adversary may select any scenario and any finite subset of a countable
asset family. No distribution on scenarios or attaining worst scenario is required.
-/

@[expose] public section

namespace MathEconLibExamples.FactorInformation

open FactorPremia RobustAPT

variable (μ : ℕ → ℝ) {γ : ℝ}

/-- Net payoff with a common quadratic position cost. -/
noncomputable def utility (γ : ℝ) (I : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, (μ i * x i - γ * x i ^ 2 / 2)

/-- Demand computed from the supplied mean forecast. Only menu entries are traded. -/
noncomputable def demand (γ : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ := f i / γ

/-- Completing the square prices the loss of any position vector. -/
theorem utility_gap (hg : 0 < γ) (I : Finset ℕ) (x : ℕ → ℝ) :
    utility μ γ I (demand γ μ) - utility μ γ I x =
      (∑ i ∈ I, (μ i - γ * x i) ^ 2) / (2 * γ) := by
  rw [utility, utility, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold demand
  field_simp
  ring

/-- Demand based on true means maximizes utility on each finite menu. -/
theorem demand_optimal (hg : 0 < γ) (I : Finset ℕ) (x : ℕ → ℝ) :
    utility μ γ I x ≤ utility μ γ I (demand γ μ) := by
  rw [← sub_nonneg, utility_gap μ hg]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

variable {S T U K : Type*} [Fintype K] (β : S → ℕ → K → ℝ) (signal : S → T)

/-- The premium vector can depend only on the observed signal. -/
noncomputable def forecast (q : T → K → ℝ) (s : S) (i : ℕ) : ℝ :=
  ∑ k, q (signal s) k * β s i k

/-- Opportunity loss of the factor-based trade compared with the benchmark. -/
noncomputable def regret (γ : ℝ) (q : T → K → ℝ) (s : S) (I : Finset ℕ) : ℝ :=
  utility μ γ I (demand γ μ) - utility μ γ I (demand γ (forecast β signal q s))

/-- Factor pricing errors give the exact welfare loss on a finite menu. -/
theorem regret_eq (hg : 0 < γ) (q : T → K → ℝ) (s : S) (I : Finset ℕ) :
    regret μ β signal γ q s I =
      (∑ i ∈ I, error μ (β s) (q (signal s)) i ^ 2) / (2 * γ) := by
  rw [regret, utility_gap μ hg]
  simp only [demand, mul_div_cancel₀ _ hg.ne', forecast, error]

/-- A policy meets the error budget in every signal cell, including empty cells. -/
def Meets (q : T → K → ℝ) (R : ℝ) : Prop :=
  ∀ t, Fits μ (fun s : {s // signal s = t} ↦ β s.val) (q t) R

/-- The smallest feasible uniform error radius. -/
def Optimal (R : ℝ) : Prop :=
  IsLeast {r | 0 ≤ r ∧ ∃ q, Meets μ β signal q r} R

theorem meets_iff (q : T → K → ℝ) (R : ℝ) :
    Meets μ β signal q R ↔ ∀ s,
      Summable (fun i ↦ error μ (β s) (q (signal s)) i ^ 2) ∧
      (∑' i, error μ (β s) (q (signal s)) i ^ 2) ≤ R ^ 2 := by
  constructor
  · exact fun h s ↦ h (signal s) ⟨s, rfl⟩
  · rintro h t ⟨s, rfl⟩
    exact h s

/-- Independent minimax choices on the cells attain the global infimum.
No compactness of the signal alphabet is needed. -/
theorem exists_optimal (hf : ∃ r, 0 ≤ r ∧ ∃ q, Meets μ β signal q r) :
    ∃ R, Optimal μ β signal R := by
  let D := {r | 0 ≤ r ∧ ∃ q, Meets μ β signal q r}
  have hd : D.Nonempty := hf
  have hl : 0 ∈ lowerBounds D := fun _ h ↦ h.1
  have hi := le_csInf hd hl
  have cell (t : T) :
      ∃ v, Fits μ (fun s : {s // signal s = t} ↦ β s.val) v (sInf D) := by
    obtain ⟨b, hb, q, hq⟩ := hf
    obtain ⟨r, hr, ⟨v, hv⟩, hmin, _⟩ :=
      minimax μ (fun s : {s // signal s = t} ↦ β s.val) ⟨b, hb, q t, hq t⟩
    have he : r ≤ sInf D := by
      refine le_csInf hd ?_
      rintro a ⟨ha, u, hu⟩
      exact hmin a ha ⟨u t, hu t⟩
    exact ⟨v, fun s ↦ ⟨(hv s).1, (hv s).2.trans ((sq_le_sq₀ hr hi).mpr he)⟩⟩
  choose q hq using cell
  exact ⟨sInf D, ⟨hi, q, hq⟩, fun _ h ↦ csInf_le ⟨0, hl⟩ h⟩

/-- A finer signal can always imitate an old policy. -/
theorem refinement {R : ℝ} (ho : Optimal μ β signal R)
    (fine : S → U) (forget : U → T) (href : ∀ s, forget (fine s) = signal s) :
    ∃ r, Optimal μ β fine r ∧ r ≤ R := by
  obtain ⟨hR, q, hq⟩ := ho.1
  have hi : Meets μ β fine (q ∘ forget) R := by
    rw [meets_iff] at hq ⊢
    simpa only [Function.comp_apply, href] using hq
  obtain ⟨r, hr⟩ := exists_optimal μ β fine ⟨R, hR, _, hi⟩
  exact ⟨r, hr, hr.2 ⟨hR, _, hi⟩⟩

/-- A pricing guarantee is equivalent to a utility guarantee on every finite menu. -/
theorem meets_iff_regret (hg : 0 < γ) (q : T → K → ℝ) (R : ℝ) :
    Meets μ β signal q R ↔ ∀ s I, regret μ β signal γ q s I ≤ R ^ 2 / (2 * γ) := by
  rw [meets_iff]
  simp only [regret_eq μ β signal hg, div_le_div_iff_of_pos_right (by positivity : 0 < 2 * γ)]
  refine forall_congr' fun s ↦ ⟨fun h I ↦ ?_, fun h ↦ ?_⟩
  · exact (h.1.sum_le_tsum I (fun _ _ ↦ sq_nonneg _)).trans h.2
  · exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) h,
      Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h⟩

variable [Nonempty S]

/-- The exact minimax regret is attained by a policy. The converse includes
negative proposed budgets, which already fail on the empty menu. -/
theorem welfare_iff (hg : 0 < γ) {R : ℝ} (ho : Optimal μ β signal R) (L : ℝ) :
    (∃ q, ∀ s I, regret μ β signal γ q s I ≤ L) ↔ R ^ 2 / (2 * γ) ≤ L := by
  have hpos : 0 < 2 * γ := by positivity
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨s⟩ := ‹Nonempty S›
    have hl : 0 ≤ L := by simpa [regret_eq μ β signal hg] using hq s ∅
    have he : (√(L * (2 * γ))) ^ 2 = L * (2 * γ) :=
      Real.sq_sqrt (mul_nonneg hl hpos.le)
    have hm : Meets μ β signal q (√(L * (2 * γ))) := by
      rw [meets_iff_regret μ β signal hg, he, mul_div_cancel_right₀ _ hpos.ne']
      exact hq
    have hb := ho.2 ⟨Real.sqrt_nonneg _, q, hm⟩
    exact (div_le_iff₀ hpos).mpr (((sq_le_sq₀ ho.1.1 (Real.sqrt_nonneg _)).mpr hb).trans_eq he)
  · intro h
    obtain ⟨q, hq⟩ := ho.1.2
    exact ⟨q, fun s I ↦ ((meets_iff_regret μ β signal hg q R).mp hq s I).trans h⟩

/-- Maximum fixed fee preserving the original worst-case regret guarantee. -/
noncomputable def willingness (γ R r : ℝ) : ℝ := (R ^ 2 - r ^ 2) / (2 * γ)

/-- A guaranteed improvement of at least g after paying fee f is feasible
exactly when fee plus improvement fits within willingness to pay. -/
theorem welfare_gain_iff (hg : 0 < γ) {R r : ℝ} (ho : Optimal μ β signal R)
    (fine : S → U) (hn : Optimal μ β fine r) (f g : ℝ) :
    (∃ q, ∀ L, (∃ p, ∀ s I, regret μ β signal γ p s I ≤ L) →
      ∀ s I, regret μ β fine γ q s I + f + g ≤ L) ↔ f + g ≤ willingness γ R r := by
  have he := welfare_iff μ β fine hg hn (R ^ 2 / (2 * γ) - (f + g))
  rw [willingness, sub_div]
  constructor
  · rintro ⟨q, hq⟩
    have h := hq _ ((welfare_iff μ β signal hg ho _).mpr le_rfl)
    have hb := he.mp ⟨q, fun s I ↦ by linarith [h s I]⟩
    linarith
  · intro h
    obtain ⟨q, hq⟩ := he.mpr (by linarith)
    refine ⟨q, fun L hL s I ↦ ?_⟩
    linarith [hq s I, (welfare_iff μ β signal hg ho L).mp hL]

/-- Above the reservation fee every policy fails on a finite menu in some state. -/
theorem overpriced (hg : 0 < γ) {R r : ℝ} (ho : Optimal μ β signal R)
    (fine : S → U) (hn : Optimal μ β fine r) {f : ℝ} (hf : willingness γ R r < f) :
    ∀ q, ∃ s I, R ^ 2 / (2 * γ) < regret μ β fine γ q s I + f := by
  intro q
  by_contra! h
  have hw := (welfare_gain_iff μ β signal hg ho fine hn f 0).mp
    ⟨q, fun L hL s I ↦ by
      rw [add_zero]
      exact (h s I).trans ((welfare_iff μ β signal hg ho L).mp hL)⟩
  exact hf.not_ge (by simpa using hw)

/-- A refinement has nonnegative value. Some policy guarantees the full gain
net of any fee. Strictly more is impossible even if the adversary has no maximizer. -/
theorem value_of_refinement (hg : 0 < γ) {R : ℝ} (ho : Optimal μ β signal R)
    (fine : S → U) (forget : U → T) (href : ∀ s, forget (fine s) = signal s) :
    ∃ r, Optimal μ β fine r ∧ 0 ≤ willingness γ R r ∧
      ∀ f, IsGreatest {g : ℝ | ∃ q, ∀ L, (∃ p, ∀ s I, regret μ β signal γ p s I ≤ L) →
        ∀ s I, regret μ β fine γ q s I + f + g ≤ L} (willingness γ R r - f) := by
  obtain ⟨r, hn, hle⟩ := refinement μ β signal ho fine forget href
  refine ⟨r, hn, ?_, fun f ↦ ?_⟩
  · exact div_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hn.1.1 ho.1.1).mpr hle)) (by positivity)
  · exact ⟨(welfare_gain_iff μ β signal hg ho fine hn f _).mpr (by linarith),
      fun g h ↦ by linarith [(welfare_gain_iff μ β signal hg ho fine hn f g).mp h]⟩

end MathEconLibExamples.FactorInformation
